# Lead review of gm-e2ef16b (fe0d706e313), 9 December 2026

Verdict: ACCEPTED AS CLAIMED (APPEND=RETIED, NONVACUOUS=RELATIVE, SOURCE=DISCHARGED). Nothing on main; not adopted into any selection.

Checked:
- `TerminalRootAppendSound` (proofs/end-to-end/E2ELeafTreeCore.lean): every universally quantified record (clock, rent, inputs, layout, marker, plans, verified, result) is now fixed by an equation on the root's own `infos` and `ix.data` (load_terminal_inputs_v1, prepareTrace, verifyTrace, the authenticated value). The functions are deterministic, so the quantifiers range over one value each. The free `accounts`/`data`/`layout` quantifier of pass 1 is gone.
- Pass 1's contradictory `hInitCopy` is replaced by `preAllocZeroState`; `InitializeCreatedCopyFaithful` is proved there.
- `PoolRootSourceF16` is discharged from the ported `process_instruction_dispatch_faithful` (gm-dsinv6).
- New Lean in the commit: no sorry, admit, native_decide or axiom (the only matches are in comments).

Still open (not closed by this pass):
1. For each terminal root, `TerminalAppendVerified` (the verifier's afterstate is the correct lane append) remains a hypothesis. It is satisfiable (`terminalAppendVerified_satisfiable_concrete`), but it is a verifier-to-Pool bridge that should become a theorem from verifier soundness. Next M-F1-6 deliverable.
2. The headlines carry `RuntimeFaithfulPool32` (frozen syscall environment), not the adopted per-invocation `RuntimeFaithfulPool33` (codex/ds-inv-20261208 PoolInvocationEnv7.lean:441). The two agree by rfl at `frozenSyscalls7`. Restate through Pool33 so that no premise relies on the 0-argument stack-height/Clock/Rent constants.
3. Non-vacuity is relative to the adopted SDK rows and to per-root success of the opaque Pool run (`process_instruction ... = .ok`, handler traces, `WriteLogInBounds32`, `EntryOwner8`/`EntryData`/`EntryLamports`). These cannot be evaluated through opaque SDK functions; the report says so.
