# Client candidate check (c): re-emission of both on-chain programs from the privacy lead's candidate

Status: target not yet established. A tool record of the acceptance test agreed with the privacy lead on 15 November.
A candidate that lands on aspis-next must meet three conditions:
- (a) no line moves in any file the on-chain programs compile;
- (b) all four ELFs are identical;
- (c) a fresh emission of both programs is byte-identical to the pin's gate run on 677d4b17d78.
Client-scope functions in shared files may be rewritten in place under (a) to (c). A changed function that reaches an
on-chain emission shows up in (c) and goes back to the 677d4b17d78 text.

Run of 15 November on candidate 000fa242a93797f5d3155952a3e51af467e9f99c (a descendant of 677d4b17d78; transport.rs still in
its ROW_SHIFT form):
- Tree: `W/lead/src-000fa242a93`, made by `fv_frz_tree.sh` from `git archive 000fa242a93 crates programs tools
  Cargo.toml Cargo.lock`. Archive sha256 ef2b0b01fcf9e5d7a5d11eeb18cbd2c66d0eb9ae778dcc6ae334ec73bdf26c01, files sha256
  3c0cf67fc5d9ca811685c5f76f5675fedbb2f2e533aeb83c5f102f5bbf1146ed.
- Job: `FV_CAP_G=6 fv_slot.sh LEAD-cand-000fa242a93-emit 10800 env KEEP_TARGET=0 PHASE=all fv_emit_job.sh`. The driver is
  the lead's copy of R2F's (`W/lead/x7/bin`, output paths under `W/lead/x7`). Exit 0, wall 39:00, peak RSS 3,478,580 kB,
  no memory events. Steps are in `steps-000fa242a93.tsv`. The only non-zero step is the obsolete text form of gate (v)
  for the Pool, which is written for the record only; Y3's sequence form is the gate.
- Result: byte-identical to the pin's gate run (Y1, 677d4b17d78) and to F3's 80a44547ef4 run, for both programs:

| | Funs.lean | Types.lean | FunsExternal.lean | TypesExternal.lean | externals.tsv |
|---|---|---|---|---|---|
| verifier | 69cebbeb698b24f3 | 01a16c0a7554791d | 1a828d5d18cb7775 | 851dc2149efd26f4 | e4c64b37d9ecb19f |
| Pool | 0d92e6ef3b002547 | 74214e0475c449d5 | 8f60e8a1841a1270 | cc468c968a4196ad | ababce9f044466af |

  None of the candidate's client rewrites in shared files reaches either on-chain emission. `Variant::row` is not
  emitted; the verifier emits only Variant's `tag`, `folds`, `final_len` and `PartialEq::eq`.
- ELFs: these are the privacy lead's gate (b). At 000fa242a93 its verifier was a23accfd… (.rodata placement of the
  appended ROW_SHIFT constant), and the final candidate restores round 2's line. The four hashes are to be recorded
  with the final candidate.
