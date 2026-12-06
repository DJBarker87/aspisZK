Tool record, nothing proved. Deployable verifier build: succeeded

- Source: `c88da9f6fbdf13b28290757f36ef3b03494e268d`; control: `25693841f3e5e57814811a6a05ccb14d4147b957`.
- Archive paths: `.cargo Cargo.toml Cargo.lock audit crates docs/research/v8-r0-zk-20261009 programs tools xtask`.
- Source archive SHA-256: `d535a6c24236e96b386435447ff2490559396175cccf24760caef909618d694e`; control archive: `b792ded994574cf51dc6d8f5c204ce0d37d2fcf83ee2bfa147b6a1695a7f0305`. Host hashes matched.
- Script: `OFFLOADS/node-tag-20261123/deploybuild/fv_frz_build.sh`, copied from `OFFLOADS/future-version-20261111/fv_frz_build.sh` with the working/output directory relocated; slot script similarly relocated receipts, retaining shared slot locks and CPU mapping.
- Command: `fv_slot.sh node-tag-deploy 2400 fv_frz_build.sh deploy new aspis 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q` (script paths under `OFFLOADS/node-tag-20261123/deploybuild/`). Control uses `node-tag-control 2400` and `control control`, with the same remaining arguments.
- Recipe: `cargo-build-sbf` 3.1.13, platform-tools v1.52, rustc 1.89.0; offline, locked, four jobs, release SBF; `--features aspis`; linker threads 4.
- Control: exit 0, 39.88 s, cgroup peak 1,547,018,240 bytes, swap disabled. SHA-256 `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9`, 956,048 bytes; `cmp` against the recorded ELF exit 0.
- New deployable: exit 0, 45.75 s, cgroup peak 1,224,839,168 bytes, swap disabled; SHA-256 `97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678`; 956,536 bytes.
- ELF: `OFFLOADS/node-tag-20261123/deploybuild/out/deploy/artifacts/aspis_r1_cost_probe_program.so`.
- Measurement comparison: the pin record's measurement IDs (`37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt`, same registry) with the same script at the new source produced `0cca3b4f1422046cfc23e52bd5c7c1ab3a844ad44f25b32c9b0ba4839f2b2b41`, 956,536 bytes, exit 0 in 53.63 s; this differs from `ea243067b5c49bf5935c8b8b4b1771e3032f8b39053ef1eb02a039daf11a8cb9` in `REPORT.md`. The earlier report does not identify its full measurement recipe, so equivalence of the two recipes is unconfirmed.
- Each build used the shared slot admission procedure: `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`; no memory or OOM events. Receipts are under `OFFLOADS/node-tag-20261123/deploybuild/receipts/`.
- No deployment or transaction was performed.
