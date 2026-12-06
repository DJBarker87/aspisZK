# Round 24 premises and source boundaries

The exact full statements, including every binder, are in STATEMENTS.md. WithdrawAntecedent18 is unchanged, at `lean/refine/AspisWithdrawLayer1Statement18.lean:141`. Its conjunction consists of:

- Fixed10: the previously named SDK, std, address, byte and iterator contracts.
- Entry instruction data equality and byte-5 Withdrawal tag; distinct Pool and Token programs; verifier key distinct from both; seventeen distinct account keys.
- Pool ownership of lane, page and marker; SamePageEntry10, including positive counter, no u64 increment wrap and same page quotient; zeroed 208-byte marker; initialized non-native legacy vault domain.
- Carried data borrows, entry data/lamports/owner linkage, AccountInfo clone semantics and entry metadata.
- AtSuccessfulSites18: the once-only guarded source/runtime identification, verifier read-only occurrence, signed Token METAS-form unpassed/copy/amount occurrences, and the four write occurrences. The SourceSites18 guards are derived from the actual successful handler; no source-site success is separately assumed by the top clauses.
- The legacy Token program id, reached entry invocation, accepted stack-height observation and top-level constant, all successful calls, and actual emitted terminal-handler success.

These are the branch/domain and named adopted boundary inputs from the brief and accepted Statement22 antecedent. No RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4 or write-bound conclusion is added to it.

## New std premise

`AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24` is a **candidate universal std return equation**, class CoreOptionResultCombinators (HM-C), precondition none:

```lean
∀ (b : Bool) (value : Usize),
  core.bool.Bool.then_some b value = .ok (if b then some value else none)
```

The map of record lists `core::bool::{bool}::then_some` in HM-C, called by `plan_pair_forest_spend_layout_v1`. The additional universal return equation is not claimed adopted by the existing owner decisions. Pinned Rust source: nightly-2026-09-17, `library/core/src/bool.rs:36-37`, SHA256 `271348257cd1d54b53d0d675ecf165583604f735627e240ac8ba1c9fb2e18118`. The body is `if self { Some(t) } else { None }`. The premise concerns values only. The joint witness's finite true/16 observation agrees with it by then_some_observation24.

## Candidate caller configuration

`LegacyRegistryMode24 pool a data` says that every successful load of these same entry arguments has `inputs.master.verifier_policy.flags = 0#u8`. This is an explicit **candidate case restriction**, not an adopted runtime row. It is used only for the V1-entry decode and its registered verifier bytes, hence for the full Statement24 conclusion. It does not assert an entry decode, selected key, instruction, outcome, return program or returned bytes.

The source authentication helper dispatches to V2 when the immutable-deployment bit is set; Statement22's conclusion specifically requires a V1 entry decode. The V1 conclusion is established here under the named legacy-mode restriction. The unrestricted V1-only claim is left open, rather than classified false without a complete antecedent counterexample. The physical clauses, signed settlement, return observation and Layer 2 debit plug need no legacy-mode restriction.

The round-22 joint witness loads MasterValue12 with flags zero. legacy_mode_of_loaded24 proves the configuration predicate by deterministic load equality; it is a conclusion of the new relative joint witness, not another assumed observation.

## Adopted physical row, instantiated at both CPI sites

The adopted RuntimeCpi added clause at R:131 says: "a CPI changes no account it is not passed as writable (read-only and unpassed accounts are untouched)". The existing verifier readonlyAccountsAt18 quantifies over matching instruction metas. Since all seven metas are read-only, it preserves every physical account, including keys with no matching meta. readonly_unpassed24 derives the explicit METAS-form unpassed projection from this same row. The signed Token occurrence already carries unpassedAccountsAt18. transfer_metas24 and seventeen-key injectivity prove that lane 2, page 3 and marker 4 have no matching Token meta.

The carried entry reads give their physical lengths. The two CPI frames preserve them up to the first write. Exact write semantics preserve other accounts; the in-range root overwrite preserves page length before the filled-count overwrite. This yields all four WritePhysicalAdmission24 guards. WritePhysicalAdmission16 for the deposit remains the accepted round-18/23 result, reused unchanged.

## Relative joint boundary

relative_whole_and_consistent24 retains round 22's full domains and thirteen Closed22c computation targets, plus its finite primitive observations. Fixed10, address-to-bytes totality (owner item 12), and Option-U64 equality (the inherited candidateC binder, adopted owner item 14) retain their accepted meanings. Distinct keys, guard/handle injectivity, raw token/program/loader roles, nonzero byte bindings, next-page hint zero, and the common supplied cell/lamport/borrow carriers remain explicit tuple domains. No new codec or continuation computation target is assumed.

ObsConsistent21 and allocation consistency are proved before Obs22 is assumed, by reuse of relative_whole_and_consistent22c. Completed24 contains Completed22, the derived legacy mode, and the entire proved Layer1Conclusion24 for the same root. It includes actual handler success and the whole antecedent, four writes, verifier observation, signed Token settlement, and the complete physical conclusion. This remains a relative source/runtime witness, not proof that a particular deployed execution supplies the observations, and not a source-to-ELF proof.
