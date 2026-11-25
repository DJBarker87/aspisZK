# RR-SALT round 127: fixed-submission swap coupling

Proved a fixed-submission coupling for changing one installed coordinate and swapping two oracle inputs. Full adaptive campaign-view invariance, honest-output transport, salt-guess mass, the terminal bound, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15 toward obligation 13. It is neither a source refinement nor a probability bound.

`AspisRR.RoundSalt127.installed_swap_submission` (AspisRRSalt127Coupling.lean:18):

```lean
theorem installed_swap_submission {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values values' : Fin (Fintype.card (DerivIndex n)) → State)
    (i : Fin (Fintype.card (DerivIndex n)))
    (same : ∀ j, j ≠ i → values j = values' j)
    (H : Bytes → State) (Pr : Program Bytes State Input) (a b : Bytes)
    (unread : derivAddress D seeds i ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst)
    (unreadA : a ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst)
    (unreadB : b ∉
      (submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).map Prod.fst) :
    submissionView (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr =
      submissionView (complete (Round102.install (derivAddress D seeds) values' emptyTable)
        (H ∘ Equiv.swap a b)) Pr ∧
    (eval (complete (Round102.install (derivAddress D seeds) values emptyTable) H) Pr).2 =
      (eval (complete (Round102.install (derivAddress D seeds) values' emptyTable)
        (H ∘ Equiv.swap a b)) Pr).2
```

The parameters are arbitrary. `distinct` ensures unique installed derivation addresses; `same` changes at most the named coordinate. The three unread hypotheses select a branch of the actual submission view; they are not premises imposed on the adversary. The two other addresses are arbitrary in this theorem, rather than proved to be the leaf inputs for the two salt values. The result does not include honest outputs or show that this branch has the claimed distribution. Round 108's one-call game permits arbitrary submissions and supplies distinct seeds, but the unread branch is not asserted to hold universally.

The intended coupling has the following content: for an unshown coordinate c with salt s and replacement s', swap H's values at leaf(s) and leaf(s'). If the adversary reads none of derivAddress c, leaf(s), or leaf(s'), then the submission view and honest outputs under changed values and H composed with that swap equal those under the original values and H. The swapped oracle has the same lazy-oracle law. This would make the view law independent of s on that branch; reads at those inputs belong to the queried branch. The present theorem establishes only the fixed-submission component, conditional on the three unread events. It does not establish that honest outputs are preserved or the lazy-law transport.

Pinned source classification at c88da9f6fbd: `state_only_entropy.rs:683-701`, `:706-725`, `:730-748`, and `:775-807` derive profile 21, profile 22, spend, and Pool V1 salts using the domain, attempt binding, nonce, tree tag, index and seed as hash inputs. `v6_onefold_prover.rs:949-961` selects Pool V1 or spend by fingerprint. These additional readers are salt derivations, not exposures under the lead ruling. Different bindings provide different oracle addresses; coincident salt outputs are covered by the oracle-collision charge. The complete seed-reference search was recorded in round 126. The remaining production references are secret storage, sampling and reservation; test references are not output paths.

Round 2 already proves `nz_attempt_seeds_not_injective` (AspisRRSalt2Fixture.lean:231): the collision mass is at most `4*n*(8*n-1)/(2^256-1)` for `8*n` independent nonzero seeds. Its `card_NZ` calculation gives `2^256-1`. This existing bound has not been attached to the terminal theorem; no new birthday-charge theorem is claimed here.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 remain open. Round 107's kernel-memory failure was not rerun. The next step is to prove the honest-output and adaptive-campaign transport for the stated swap, with the queried branch retained as an event, and connect its law to the END experiment. Then bound the queried and invariant branches, attach the seed-collision charge and assemble the endpoint. No size table is justified yet.

The focused X20 compile and axiom audit are in RR-SALT-ROUND127-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
