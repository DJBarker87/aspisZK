Tool record, nothing proved. Base library environment from public pins.

Every project build on this branch needs one input that is not in the repository: compiled objects of the Lean toolchain's libraries, Mathlib with its dependencies, and the Aeneas Lean library. Until this recipe, those objects were taken by reference from the build host. This directory states how to produce them from public pins alone.

- `PINS.tsv`: the toolchain, the Aeneas revision, and the revision of each package in the Aeneas library's lake manifest.
- `AENEAS-SOURCES.sha256`: sha256 of each file of the Aeneas Lean library (backends/lean: Aeneas, AeneasMeta, the two root files, lakefile, lake manifest, toolchain file) at the pinned revision, 275 files.
- `aeneas-discriminant.diff`: the one change made to that library, a single hunk in `Aeneas/Data/Discriminant.lean` that names each derived Discriminant instance under its declaration name. It is byte-identical to `evidence/aspis-extraction-20261112/x20-disc/host-record/one-hunk.diff`. The patched file's sha256 is 59d2ad965bd685feb177bfd52f241e1f85b45fc423d2c3a1b3c7d907e05fce28.
- `base.sh <empty directory>`: fetches Aeneas at the pin, checks the sources and the manifest against the two files above, applies the hunk, fetches the packages at their pins with Mathlib's objects from its public cache, builds the Aeneas library from source, and writes the sha256 of every object. The resulting `aeneas/backends/lean` tree is BASE_ROOT for the project recipes.

Checked on 25 November 2026 without any build:
- The Aeneas library sources that the build host's environments have used are byte-identical, file by file (275 of 275), to the public repository at the pinned revision.
- Applying `aeneas-discriminant.diff` to the public `Aeneas/Data/Discriminant.lean` gives the sha256 above, which is the patched library file the environments have used.
- The package revisions in the library's lake manifest are those in `PINS.tsv`.

Run on 25 November 2026: see `RESULT.md`, `BASE-OBJECTS.sha256` and `DIFFERENT-FROM-HOST.tsv`. All 9,371 library objects that the existing environments used are reproduced from the pins; at that date the project environments had not yet been rebuilt against this root in an empty workspace. They have been since, and that build and its later additions are recorded in `artefact/build/unified/RESULT.md`.
