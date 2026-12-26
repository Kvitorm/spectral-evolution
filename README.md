# Spectral Evolution in Cellular Automata

**Lean proofs and finite computations · v1.0.0**

How many distinct pasts can lead to the same present on a ring? How many output symbols must an observer read before the past becomes unambiguous? For one-dimensional left-permutive rules, the paper relates both questions to the same family of finite graphs. Its two main results concern the growth of collision counts and missing outputs under iteration, and the probability that inverse scans remain ambiguous.

[Download the versioned supplement](https://github.com/Kvitorm/spectral-evolution/releases/download/v1.0.0/spectral-evolution-v1.0.0.zip) · [Declaration guide](guide.tsv) · [Reuse and attribution](RIGHTS.md)

Eirik Strøm directed the project, designed the research workflow and coordinated the work. OpenAI's ChatGPT and Codex systems developed the mathematical arguments, surveyed prior work, wrote the code and Lean proofs, ran the computational checks and drafted the manuscript. The models used included GPT-6.2 and GPT-6.3.

## Reproduction record

A clean offline run on Windows x86-64 with Lean 4.24.0 and PowerShell 7.7.0 built all 167 modules and checked the client. The printed terms and axiom responses for all 405 declarations matched the reference output. The finite example reproduced the four powers in Section 6 and counted nine derangements. A separate AI assessment compared the formal statements with the mathematics. The checks shared an installed Lean kernel and trusted compiled dependencies. No independent kernel certification or human proof verification is claimed.

## What the files check

Use guide.tsv to look up the mathematical topic, declaration and location. An entry can serve several topics. Article locations refer to the accompanying paper. The table lists proof ingredients as well as conclusions. Always read the assumptions and types. The formal results concern the stated mathematics, without a certified general algorithm to choose presentations. The finite illustration is a separate computation.

### Where to start

For Theorem 1.2, begin with `P2A.JointAssembly.joint` for the simultaneous tests and `P2A.FinalAssembly.jointOrbit` for the count of output shifts. For Theorem 1.3, follow `P2A.NonresetOrder.literal` for the probability bounds, `P2A.ChainRate.chain_rate` for the limiting slope and `P2A.StablePeriodReview.bounded` for the eventual translation under bounded increments. These are entry points into several statements and their hypotheses. The application in `ScanClient.first` tests only depth one.

### Coverage and assumptions

The 167 modules in src constitute the import closure of P2A.FinalAssembly. The client imports it, uses the depth-one conclusion and requests terms and axioms for 405 distinct names. expected.txt contains the expected axiom responses in order. Each dependency list must stay within propext, Classical.choice and Quot.sound. Other logical assumptions can occur as explicit hypotheses. Compare the printed types with the mathematics even if the response lines match.

## Offline reproduction

Use a fresh empty case, a stock direct Lean 4.24.0 binary at the exact commit in dependencies.json and PowerShell 7.4 or later (reference target 7.7.0 on Windows x86-64). Provide all nine independently verified source checkouts at the pinned revisions in dependencies.json. Packages is their parent directory. Eight packages require existing trusted builds at .lake/build/lib/lean. For the pinned Cli checkout only, an absent .lake entry is supported. If that entry exists, require the complete trusted build path. Retain all nine paths in lock order even when the last path is unpopulated. Do not create empty build folders. Verify clean source trees, actual commits, absence of links or shadowing and the provenance of every required compiled dependency independently. The driver checks the reported Lean version and the required build directories. It does not install, fetch or authenticate the packages.

Compare the complete file list and SHA-256 values with MANIFEST.sha256, which excludes itself. EXECUTABLE.sha256 binds the subset consumed by the run. Use a clean shell without inherited Lean overrides, old project objects, duplicate modules, proxies or redirected paths. Review both scripts first. In an already running PowerShell session started with -NoProfile, change to the unpacked supplement directory. Keep the input tree separate from the output. Supply fully qualified paths in the three variables below. Use a fresh, nonexistent output directory.

~~~powershell
& ./replay.ps1 -Lean $leanBinary -Packages $packageDirectory -Output $newOutputDirectory
~~~

The driver sets a process-local LEAN_PATH to the new object tree followed by the nine declared dependency paths. In src it calls the direct Lean binary with -j1 -o and the output and input module paths for each line in order.txt. In client it checks Client.lean with -j1. The driver uses Start-Process with explicit paths, one process at a time. On Windows it requires readable local CIM memory counters. Before each tool invocation it checks for 2 GiB of available RAM and 5 GiB of free commit. On shortage it samples every 30 seconds for up to 30 minutes and requires two consecutive satisfactory readings. A missing counter, timeout or process error stops the run. Keep events.jsonl private because it records local paths. Inspect the recorded version, exit.tsv, every .out and .err, new objects, the client printout and example.txt. Record console errors and the final process status separately. A nonzero status, missing object, unexpected diagnostic, changed statement or unexplained axiom requires investigation. Preserve incomplete outputs. Compare results using fresh directories.

## Four-letter check

example.ps1 also runs independently under pwsh -NoProfile -File ./example.ps1. All data are literal. For alphabet residues modulo four use the permutation (0,1,3,2) in image order. A state digit r becomes y+h(r) modulo four. For a stack the first updated digit becomes the input symbol for its second digit. For the permutation states apply the original symbol to every digit. For pairs of stacks restart the symbol at the third digit. The program enumerates all four state spaces and composes successor sets for exactly the indicated number of steps.

| Set | Size | Power with full support |
|---|---:|---:|
| Permutations | 24 | 3 |
| Distinct one-row pairs | 12 | 3 |
| Stack pairs differing first at row 1 | 192 | 7 |
| Stack pairs differing first at row 2 | 48 | 4 |

Nine of the permutations have no fixed point. Only positivity at these powers is required. The limiting estimates use the argument in the article.
