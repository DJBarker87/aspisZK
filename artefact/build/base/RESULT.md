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
