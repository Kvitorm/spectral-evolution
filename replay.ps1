#requires -Version 7.4
# Run from a fresh, reviewed environment with preverified dependencies.
[CmdletBinding()]
param([Parameter(Mandatory)][string]$Lean,
      [Parameter(Mandatory)][string]$Packages,
      [Parameter(Mandatory)][string]$Output)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
foreach ($item in @($Lean,$Packages,$Output)) {
  if (![IO.Path]::IsPathFullyQualified($item)) {throw 'Supply absolute paths.'}
}
if (Test-Path -LiteralPath $Output) { throw 'Use a new output directory.' }
$root = $PSScriptRoot
$lock = Get-Content -LiteralPath (Join-Path $root 'dependencies.json') -Raw | ConvertFrom-Json
$dirs = foreach ($pkg in $lock.packages) {
  $path = Join-Path $Packages $pkg.name '.lake/build/lib/lean'
  if (!(Test-Path -LiteralPath $path -PathType Container -ErrorAction Stop)) {
    # A locked Cli checkout may have no .lake entry. Always retain its search path.
    if ($pkg.name -cne 'Cli' -or $pkg.rev -cne '91c18fa62838ad0ab7384c03c9684d99d306e1da' -or
        $pkg.url -cne 'https://github.com/leanprover/lean4-cli') { throw "Missing build for $($pkg.name)" }
    $checkout = Join-Path $Packages 'Cli'
    $itemInfo = Get-Item -LiteralPath $checkout -Force -ErrorAction Stop
    if (!$itemInfo.PSIsContainer -or ($itemInfo.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
      throw 'Expected a plain Cli checkout.'
    }
    $lakeEntries = @([IO.Directory]::GetFileSystemEntries($checkout, '.lake'))
    if ($lakeEntries.Count -ne 0) { throw 'Incomplete or redirected Cli build.' }
  }
  if (Test-Path -LiteralPath (Join-Path $path 'P2A')) {throw 'Unexpected project module path.'}
  $path
}
$order = @(Get-Content -LiteralPath (Join-Path $root 'order.txt'))
if ($order.Count -ne 167 -or $order[-1] -cne 'P2A.FinalAssembly') {throw 'Unexpected build plan.'}
if ($lock.packages.Count -ne 9 -or ($dirs | Sort-Object -Unique | Measure-Object).Count -ne 9) {throw 'Expected nine distinct dependency paths.'}
if (($order | Sort-Object -Unique | Measure-Object).Count -ne 167) {throw 'Duplicate module.'}
foreach ($name in $order) {
  if ($name -cnotmatch '^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$') {throw 'Invalid module name.'}
  $part = $name.Replace('.','/')
  if (![IO.File]::Exists((Join-Path $root "src/$part.lean"))) {throw "Missing source $name"}
}
$journal = Join-Path $Output 'events.jsonl'
$objects = Join-Path $Output 'obj'
[void][IO.Directory]::CreateDirectory((Join-Path $objects 'P2A'))
$oldPath = $env:LEAN_PATH
function Write-RunEvent([hashtable]$Record) {
  $Record['utc'] = [DateTime]::UtcNow.ToString('o')
  $line = ConvertTo-Json -InputObject $Record -Depth 6 -Compress
  [IO.File]::AppendAllText($journal, $line + [char]10, [Text.UTF8Encoding]::new($false))
}
function Wait-ForCapacity([string]$Tag) {
  if (!$IsWindows) { return }
  $clock = [Diagnostics.Stopwatch]::StartNew()
  $holding = $false
  $firstGood = -1.0
  while ($true) {
    $m = Get-CimInstance -ClassName Win32_PerfRawData_PerfOS_Memory -OperationTimeoutSec 15 -ErrorAction Stop
    if ($null -eq $m -or $null -eq $m.AvailableBytes -or $null -eq $m.CommitLimit -or $null -eq $m.CommittedBytes) {
      throw 'Missing Windows memory counters.'
    }
    $ram = [long]$m.AvailableBytes
    $limit = [long]$m.CommitLimit
    $used = [long]$m.CommittedBytes
    if ($ram -lt 0 -or $limit -le 0 -or $used -le 0) { throw 'Invalid Windows memory counters.' }
    $ok = $ram -ge 2147483648 -and ($limit - $used) -ge 5368709120
    $elapsed = $clock.Elapsed.TotalSeconds
    Write-RunEvent @{id=$Tag; event='memory'; available_bytes=$ram; commit_limit=$limit; committed=$used; free_commit=($limit - $used); good=$ok; elapsed=$elapsed}
    if ($elapsed -ge 1800) { throw "Capacity hold expired before $Tag" }
    if ($ok) {
      if (!$holding -or ($firstGood -ge 0 -and ($elapsed - $firstGood) -ge 10)) { return }
      $firstGood = $elapsed
    } else {
      $firstGood = -1.0
      $holding = $true
    }
    if ($elapsed + 30 -ge 1800) { throw "No further sample within hold limit before $Tag" }
    Start-Sleep -Seconds 30
  }
}
function Get-RunHash([string]$File) {
  (Get-FileHash -LiteralPath $File -Algorithm SHA256 -ErrorAction Stop).Hash.ToLowerInvariant()
}
function Invoke-RecordedTool {
  param([string]$Tag, [string]$Program, [string[]]$Argv, [string]$Directory,
        [string]$SourceFile='', [string]$ObjectFile='', [int]$ExpectedExit=0)
  if ($Tag -cnotmatch '^[A-Za-z0-9_.]+$' -or ![IO.Path]::IsPathFullyQualified($Program) -or
      ![IO.Path]::IsPathFullyQualified($Directory) -or ![IO.File]::Exists($Program)) { throw 'Bad tool, directory or identifier.' }
  $outFile = Join-Path $Output "$Tag.out"
  $errFile = Join-Path $Output "$Tag.err"
  foreach ($file in @($outFile,$errFile,$ObjectFile)) {
    if ($file -and (Test-Path -LiteralPath $file)) { throw "Existing target $file" }
  }
  # The fixed argument grammar uses no embedded quotes or trailing backslashes.
  $quoted = foreach ($item in $Argv) {
    if (!$item -or $item -match '["\r\n]' -or $item.EndsWith('\')) { throw 'Unsupported argument.' }
    '"' + $item + '"'
  }
  $call = @{
    FilePath=$Program; WorkingDirectory=$Directory; ArgumentList=($quoted -join ' ')
    Wait=$true; PassThru=$true; RedirectStandardOutput=$outFile; RedirectStandardError=$errFile
  }
  if ($IsWindows) { $call['WindowStyle'] = 'Hidden' }
  $entry = @{id=$Tag; event='start'; executable=$Program; executable_sha256=(Get-RunHash $Program)
    argv=$Argv; cwd=$Directory; lean_path=$env:LEAN_PATH; stdout=$outFile; stderr=$errFile
    source=$SourceFile; object=$ObjectFile; expected_exit=$ExpectedExit}
  if ($SourceFile) { $entry['source_sha256'] = Get-RunHash $SourceFile }
  Wait-ForCapacity $Tag
  Write-RunEvent $entry
  try {
    $proc = Start-Process @call
    if (!$proc.HasExited -or $null -eq $proc.ExitCode) { throw 'Process status unavailable.' }
    $code = $proc.ExitCode
    $end = @{id=$Tag; event='finish'; pid=$proc.Id; exit=$code; stdout_sha256=(Get-RunHash $outFile); stderr_sha256=(Get-RunHash $errFile)}
    if ($ObjectFile -and [IO.File]::Exists($ObjectFile)) { $end['object_sha256'] = Get-RunHash $ObjectFile }
    Write-RunEvent $end
    Add-Content -LiteralPath (Join-Path $Output 'exit.tsv') -Value ($Tag + [char]9 + [string]$code) -Encoding utf8
    if ($code -ne $ExpectedExit) { throw "Unexpected exit $code at $Tag" }
    if ($ObjectFile -and !$end.ContainsKey('object_sha256')) { throw "Missing object at $Tag" }
  } catch {
    Write-RunEvent @{id=$Tag; event='error'; message=$_.Exception.Message}
    throw
  }
}
# Track the actual object selected for every direct import.
$built = @{}
function Confirm-Imports([string]$File) {
  foreach ($line in [IO.File]::ReadLines($File)) {
    $matchLine = [regex]::Match($line, '^import ([A-Za-z0-9_.]+)\s*$')
    if (!$matchLine.Success) { continue }
    $moduleName = $matchLine.Groups[1].Value
    $rel = $moduleName.Replace('.','/') + '.olean'
    $found = @(foreach ($dir in (@($objects) + $dirs)) {
      $candidatePath = Join-Path $dir $rel
      if ([IO.File]::Exists($candidatePath)) { $candidatePath }
    })
    if ($found.Count -ne 1) { throw "Missing or ambiguous import $moduleName" }
    $digest = Get-RunHash $found[0]
    if ($moduleName.StartsWith('P2A.') -or $moduleName -in @('MatrixProbe','PrimaryTrace')) {
      if (!$built.ContainsKey($moduleName) -or $built[$moduleName] -cne $digest) { throw "Unverified project object $moduleName" }
    }
    Write-RunEvent @{event='import'; source=$File; module=$moduleName; path=$found[0]; sha256=$digest}
  }
}
try {
  $env:LEAN_PATH = (@($objects) + $dirs) -join [IO.Path]::PathSeparator
  $src = Join-Path $root 'src'
  Invoke-RecordedTool -Tag 'version' -Program $Lean -Argv @('--version') -Directory $src
  $version = Get-Content -LiteralPath (Join-Path $Output 'version.out') -Raw
  if (!$version.Contains("version $($lock.lean),") -or !$version.Contains($lock.commit)) {
    throw 'Check the Lean version and revision.'
  }
  foreach ($name in $order) {
    $relative = $name.Replace('.', [string][IO.Path]::DirectorySeparatorChar)
    $obj = Join-Path $objects "$relative.olean"
    $file = Join-Path $src "$relative.lean"
    Confirm-Imports $file
    Invoke-RecordedTool -Tag $name -Program $Lean -Argv @('-j1','-o',$obj,"$relative.lean") -Directory $src -SourceFile $file -ObjectFile $obj
    $built[$name] = Get-RunHash $obj
  }
  $client = Join-Path $root 'client'
  Confirm-Imports (Join-Path $client "Client.lean")
  Invoke-RecordedTool -Tag 'client' -Program $Lean -Argv @('-j1','Client.lean') -Directory $client -SourceFile (Join-Path $client 'Client.lean')
  $actual = @(Get-Content -LiteralPath (Join-Path $Output 'client.out') |
    Where-Object {$_ -cmatch "^'[^']+' (depends on axioms: |does not depend on any axioms)"})
  $expected = @(Get-Content -LiteralPath (Join-Path $root 'expected.txt'))
  if ($actual.Count -ne 405 -or ($actual -join [char]10) -cne ($expected -join [char]10)) {
    throw 'Inspect declaration or axiom differences.'
  }
  $example = Join-Path $root 'example.ps1'
  Write-RunEvent @{event='example-start'; source=$example; source_sha256=(Get-RunHash $example)}
  $observed = @(& $example)
  $exampleLog = Join-Path $Output 'example.txt'
  Set-Content -LiteralPath $exampleLog -Value $observed -Encoding utf8
  $wanted = @('24 states, power 3 positive','12 states, power 3 positive','192 states, power 7 positive','48 states, power 4 positive','9 derangements')
  if (($observed -join [char]10) -cne ($wanted -join [char]10)) { throw 'Unexpected example results.' }
  Write-RunEvent @{event='complete'; example_sha256=(Get-RunHash $exampleLog); modules=167; axioms=405}
  Write-Output '167 modules built, 405 axiom responses matched and the example passed. Inspect statements and diagnostics separately.'
} catch {
  Write-RunEvent @{event='stopped'; message=$_.Exception.Message}
  throw
} finally { $env:LEAN_PATH = $oldPath }
