# RR-SALT round 126: installed submission invariance

Proved a fixed-submission view invariance for changing one installed salt coordinate. The full campaign-view invariant, the adaptive salt-guess and window masses, the distinct-seed charge, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15 toward obligation 13; neither is closed. It is not a source refinement or a probability bound.

`AspisRR.RoundSalt126.installed_submission_invariant` (AspisRRSalt126View.lean:19):

```lean
theorem installed_submission_invariant {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values values' : Fin (Fintype.card (DerivIndex n)) → State)
    (i : Fin (Fintype.card (DerivIndex n)))
    (same : ∀ j, j ≠ i → values j = values' j)
    (H : Bytes → State) (Pr : Program Bytes State Input)
    (unread : derivAddress D seeds i ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst) :
    submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr =
      submissionView (complete (Round102.install (derivAddress D seeds) values' emptyTable) H) Pr ∧
    (eval (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).2 =
      (eval (complete (Round102.install (derivAddress D seeds) values' emptyTable) H) Pr).2
```

The `distinct` hypothesis makes the derivation addresses injective. `same` specifies that only coordinate `i` changes. `unread` is a branch condition on the fixed program's actual query view, not a restriction on the adversary: the complementary read branch still requires a mass bound. All other parameters are arbitrary. In the one-call campaign, round 120 defines this fixed submission view and round 106 supplies distinct seeds; the theorem applies whenever the unread branch occurs. This does not establish that an adaptive campaign continuation, including its honest replies, remains unchanged, nor that the selected salt is independent of the entire view. Same-instance label non-visibility alone does not establish either claim.

Pinned prover check at c88da9f6fbd: `state_only_entropy.rs:730-747` derives the spend salt; the other seed-reading derivations are profile 21 (`:683-700`), profile 22 (`:706-724`), and Pool V1 (`:791-807`). `v6_onefold_prover.rs:950-960` selects the Pool derivation for the Pool fingerprint and the spend derivation otherwise; `state_only_spend.rs:480` uses the spend derivation. This search does not itself prove the campaign-view transport.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 remain open. No quantitative table is justified. The prior round 107 kernel-memory failure was not rerun.

Stopped at the gap between fixed-program invariance and the full adaptive campaign view. Next prove the structural transport of honest outputs under coordinate resampling, retaining the queried branch as an event, then establish the salt-guess and conditional window bounds and the birthday charge. The focused X20 compile and axioms audit are in RR-SALT-ROUND126-RECEIPTS.json; existing objects were reused. Landing check exits 0.

Status: target not yet established.
