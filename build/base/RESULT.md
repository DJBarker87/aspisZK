Tool record, nothing proved. Base library environment from public pins: built once, all objects reproduced.

Run: `base.sh` at recipe revision 3a667ba5d3d, 25 November 2026, on the build host in lane OFFLOADS/base-20261125, one scope with MemoryHigh=7G, MemoryMax=8G, MemorySwapMax=0, Mathlib's objects downloaded into a fresh store. Exit 0. Whole run 6:20 wall; the Aeneas library build 4:36 wall, peak RSS 4,430,804 KiB, 0 swaps. Size of the lane 8.2 GiB.

Checks inside the run: the Aeneas library sources equal `AENEAS-SOURCES.sha256` (275 files); the lake manifest's package revisions equal `PINS.tsv`; the patched `Aeneas/Data/Discriminant.lean` has sha256 59d2ad96...ce28; the lake manifest was unchanged by the package fetch.

Objects: `BASE-OBJECTS.sha256`, 9,371 `.olean` files (Aeneas 272; Mathlib 8,685; batteries 197; aesop 132; importGraph 38; proofwidgets 16; Qq 14; plausible 13; LeanSearchClient 4).

Comparison with the library objects that the existing environments on the build host were compiled against (the x3 package objects and the x20 Aeneas objects), file by file by sha256:
- 9,368 of 9,371 equal: every package object, and 269 of the 272 Aeneas objects.
- 3 different, listed in `DIFFERENT-FROM-HOST.tsv`: `Aeneas/Data/Discriminant.olean`, `Aeneas/Data.olean`, `Aeneas.olean`. None absent on either side.
- The difference is the compile method, not the source. The host's three objects were compiled one file at a time with the Lean binary directly (recorded in `evidence/aspis-extraction-20261112/x20-disc/scripts/run.py`), not through lake. Recompiling in the from-pins workspace: `Aeneas/Data.lean` and `Aeneas.lean` with `lake env lean -o` give the host's sha256 (5a3c4a7d5c39..., f53aed24b6dc...); `Aeneas/Data/Discriminant.lean` with the host's recorded command (`lean -j1 -M7000 -DElab.async=false -DmaxErrors=100000 -R <library root> -o`) gives the host's sha256 61dd8f7799526554efca0b5cbce04f343da6a2a7be34241ff6fb64fe3cce35bb. The lake-built files carry the package name in one extension entry; the directly compiled ones do not.

So every library object the existing environments used is reproducible from the public pins and the one committed hunk. The two entries of `evidence/unify-20261125/LIBRARY.tsv` (Aeneas.olean f53aed24..., Discriminant.olean 61dd8f77...) are among the three and are reproduced by the direct compile.

What this does not establish: nothing here compiles a project module. The project environments have not been rebuilt against this root in an empty workspace; that is the next run.

BASE_ROOT for project recipes: `aeneas/backends/lean` of the run's work directory. Search path: BASE_ROOT/.lake/build/lib/lean, then BASE_ROOT/.lake/packages/<name>/.lake/build/lib/lean for each package. The Cli package has no object in this root (nothing in the Aeneas library imports it).

Addition, same day: step 6 of `base.sh` (`direct-three.sh`). It makes a complete Aeneas object directory, `aeneas-direct`: a copy of the lake-built Aeneas objects in which `Aeneas/Data/Discriminant`, `Aeneas/Data` and `Aeneas` are recompiled with the Lean binary directly and the recorded options. A complete directory is needed because Lean resolves a module prefix in the first search-path entry that has it. The step was run on the existing work directory of the run above, not by repeating the whole run: exit 0, 0:04 wall, peak RSS 1,381,132 KiB; the three sha256 values are the host's (61dd8f77..., 5a3c4a7d..., f53aed24...).

`BASE-EFFECTIVE-OBJECTS.sha256` lists the package objects of the lake build together with the 272 objects of `aeneas-direct`. Against the library objects of the existing environments: 9,371 of 9,371 equal, none different, none absent.

Search path for a project build that is to see exactly the recorded library bytes: `<work>/aeneas-direct`, then BASE_ROOT/.lake/packages/<name>/.lake/build/lib/lean for each package. A project build may instead use BASE_ROOT/.lake/build/lib/lean (the lake-built Aeneas objects); the two differ only in the three files above.

Toolchain, added later on 25 November 2026. The run above used the Lean toolchain already installed on the build host. That toolchain was then compared with the official release archive `lean-4.36.0-rc2-linux.tar.zst` (sha256 0a0a3208617e9eab92f1041efa83ad94d405e69d172fb654a62dbfa9fbc5313b, 608,393,640 bytes, in `PINS.tsv`): 18,241 files in each, 18,241 equal by sha256, none different, none missing on either side (`TOOLCHAIN-FILES.sha256`). The installed binary reports "Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)". So the toolchain used was the pinned release, byte for byte.

`base.sh` now has a step 0 that fetches that archive, checks its sha256 and its file list, and uses it as TOOLCHAIN_ROOT for everything after; `direct-three.sh` takes TOOLCHAIN_ROOT instead of a path under the build user's home directory. Step 0 has NOT been run as part of `base.sh`: the comparison above was made separately, and the script change is untested until the next run of the recipe. A project build takes its Lean from TOOLCHAIN_ROOT/bin by parameter, not from PATH.

End-to-end run with step 0, 26 November 2026. `base.sh` at 4fecc030f0b was run once more into an empty work directory with a new download store, in one scope (MemoryHigh 7G, MemoryMax 8G, no swap): exit 0, 4 min 07 s wall, peak RSS 4,457,392 KiB, 0 swaps. Step 0 fetched the release archive, its sha256 and its 18,241-file list matched the pins, and every later step used that toolchain (the script checks that `lean` and `lake` resolve inside TOOLCHAIN_ROOT). Result: `BASE-OBJECTS.sha256` byte-identical to the recorded list (9,371 objects); the 272 objects of `aeneas-direct` all have the hashes recorded in `BASE-EFFECTIVE-OBJECTS.sha256`. So the library layer and the toolchain are now reproduced from public pins by the committed recipe alone. Not covered: any project module; a machine other than the build host.
