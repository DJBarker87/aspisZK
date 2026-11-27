Tool record, nothing proved. The Pool program's Lean emission of record (AspisX2 Funs and Types) as the X21 fund environment compiles it.

These two files are the emission named in ASPIS-PIN-RECORD.md for the pin that changed the Pool ("The on-chain emission of record CHANGES for the Pool", lane run pool-r3a/x7/runs/4d5140e0925):
- AspisX2/Funs.lean sha256 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc
- AspisX2/Types.lean sha256 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8

Until 26 November 2026 they existed only on the build host. The copies of AspisX2 Funs and Types in this repository were the earlier emission (Funs af38ecb89e35..., Types dee7b939cd6e..., "Pool at d634ff96a62" in the pin record), and the x21-fund resolution manifest named those copies as the canonical source while flagging the rows `sha-mismatch`. The X21 objects were built from the files here. The first build of the fund lanes from repository sources alone (the unified build of 26 November 2026) therefore failed at AspisPoolFixedIds, the first module that unfolds one of the two function bodies the Pool change altered.

Provenance check made when committing: the two files were copied from the build host's X21 joint source directory; the lane run's raw emission directory holds byte-identical files; both hashes equal the pin record's. FunsExternal and TypesExternal are unchanged and are the copies already selected (evidence/aspis-extraction-20261112/x19-pkg/packaged/src/AspisX2/).

Not established here: that these files are what the pinned extraction toolchain emits from the pinned Pool source today (the extraction was not rerun for this commit).
