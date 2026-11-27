# Round 5 executed axioms audit

The successful exact-source receipt BFIX5-rollback-02 is retained in COMPILES.json.
`amount5` uses propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey.
`failed_rollback_counterexample5` and `layer2_statement_false5` each use exactly:

- propext, Classical.choice, Quot.sound;
- solana_pubkey.Pubkey: emitted TYPE, SdkTypeModels, AspisShared/TypesExternal.lean:27;
- alloc.rc.Rc: emitted TYPE, S2TrustedSdkBorrow, AspisX2/TypesExternal.lean:64;
- core.cell.RefCell: emitted TYPE, S2TrustedSdkBorrow, AspisX2/TypesExternal.lean:29.

No emitted opaque FUNCTION, new axiom, sorryAx, ofReduceBool or native_decide
appears. Rc/RefCell arise through Execution21's AccountInfo carrier only.
This audits a counterexample and a refutation, not a solvency proof.
