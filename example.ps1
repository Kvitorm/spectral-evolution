#requires -Version 7.4
# Finite positivity witness. Digits of a state are in display order.
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$h = @(0,1,3,2)
function Get-ScanSuccessor([int]$kind,[string]$state,[int]$letter) {
  $next = ''
  $label = $letter
  for ($i=0; $i -lt $state.Length; ++$i) {
    if ($kind -lt 2 -or $i -eq 2) {$label = $letter}
    $label = ($label + $h[([int]([char]$state[$i]) - 48)]) % 4
    $next += [string]$label
  }
  return $next
}
$missing = 0
foreach ($kind in 0..3) {
  $states = @(foreach ($a in 0..3) {foreach ($b in 0..3) {
    if ($kind -eq 1) {if ($a -ne $b) {"$a$b"}; continue}
    foreach ($c in 0..3) {foreach ($d in 0..3) {
      if ($kind -eq 0 -and $a -ne $b -and $a -ne $c -and $a -ne $d -and $b -ne $c -and $b -ne $d -and $c -ne $d) {
        "$a$b$c$d"
        if ($a -ne 0 -and $b -ne 1 -and $c -ne 2 -and $d -ne 3) {++$missing}
      }
      if ($kind -eq 2 -and $a -ne $c) {"$a$b$c$d"}
      if ($kind -eq 3 -and $a -eq $c -and $b -ne $d) {"$a$b$c$d"}
    }}
  }})
  $n = $states.Count
  if ($n -ne @(24,12,192,48)[$kind]) {throw 'State count failed.'}
  $index = @{}
  for ($i=0; $i -lt $n; ++$i) {$index[$states[$i]] = $i}
  $adj = foreach ($state in $states) {
    $row = foreach ($letter in 0..3) {
      $target = Get-ScanSuccessor $kind $state $letter
      if (!$index.ContainsKey($target)) {throw 'Not closed.'}
      $index[$target]
    }
    ,$row
  }
  $seen = [object[]]::new($n)
  for ($i=0; $i -lt $n; ++$i) {
    $seen[$i] = [Collections.Generic.HashSet[int]]::new()
    [void]$seen[$i].Add($i)
  }
  $power = @(3,3,7,4)[$kind]
  for ($j=0; $j -lt $power; ++$j) {
    $updated = [object[]]::new($n)
    for ($i=0; $i -lt $n; ++$i) {
      $updated[$i] = [Collections.Generic.HashSet[int]]::new()
      foreach ($v in $adj[$i]) {$updated[$i].UnionWith($seen[$v])}
    }
    $seen = $updated
  }
  for ($i=0; $i -lt $n; ++$i) {if ($seen[$i].Count -ne $n) {throw 'Support failed.'}}
  Write-Output "$n states, power $power positive"
}
if ($missing -ne 9) {throw 'Derangements failed.'}
Write-Output "$missing derangements"
