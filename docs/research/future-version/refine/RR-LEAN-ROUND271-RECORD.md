Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

# Round 271

No new theorem or compile is claimed. Round 270's `trailing_read_not_in_ks_campaign` supplies the recorded counterexample to whole-log equality for unrestricted zero-submission campaigns. The correction requires identifying the log through the last submission and treating the remaining tail separately; equality of submissions and the prefix remains to be proved. No restriction on adversary submissions or queries is introduced.

The campaign interface must distinguish the total read count Q, used for collision-type terms, from the adversary's own read count Z, used in Z * capMax. RR-KS round 16's `camp_hit_mass_expect` charges all reads made by its campaign adversary at capMax; an adapter that runs honest calls inside that adversary cannot instantiate Z with the original adversary's read count without additional origin-sensitive accounting. The exact Lean interface, the adapter and its correspondence have not been established here.

The pointwise sum of FreshKS scores, the shared-campaign bad-event inclusion, the route-dependent mass and `RR_end_NK` remain open. Round 266's `selected_block_table_bank` is pointwise and does not provide the adaptive probability law. The terminal-arm transport, stored-arm routing, other END attachments, and obligations 1–8, 10–12 and 14–15 remain open. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
