Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

# Round 269

No new theorem or compile is claimed. The ordered work stops at item 1: `prodNK` and its shared-oracle log and submission equalities are not constructed. Round 266's selected-prefix replay depends on the observed oracle and does not supply this adaptive correspondence.

The exact premises of RR-KS round 16 `camp_hit_mass_expect`, for decision `d`, decoder `D`, campaign adversary `A`, submission count `k`, read budget `Q`, and pass weight `P`, are:

```lean
hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
  expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
    (AspisR33.HitMass.verifier D d input) T ≤ P
hadv : ∀ H : Bytes → State, advReads D d A H k [] [] ≤ Q
```

Under those premises the theorem bounds the shared campaign classifier-hit mass by `(Q : ℚ) * capMax + (k : ℚ) * P`. This is a hit bound, not the requested complete `genNK` campaign bound. In an adapter that executes honest calls within `A`, `hadv` counts those reads too; equating `Q` with the external adversary's query budget requires an additional accounting proof. No such equality or counterexample to it is claimed here. RR-KS round 16's `nodeC_hit_mass` discharges the pass-weight premise for its separated decision, while round 17 supplies a collision bound under a separate bound on the whole campaign log. Neither establishes the missing adapter or the extraction event transport. The RR-KS branch is not an ancestor of this revision.

`Round252.repeated_hit_sum_exceeds_address_charge` is an existing abstract counting example: repeated submission-indexed hits cannot in general be bounded by one address charge without further justification. It is not a counterexample to the requested concrete FreshKS statement. Item 2 remains open at same-block composition, the answer-dependent hit inclusion, and the proposed sum over submissions; no new structural premise has been imposed. Item 3 remains open at campaign mass composition, `RR_end_NK`, and the requested unit comparisons. No premise or earlier theorem was changed.

The remaining terminal-arm transport, stored-arm routing, END attachments, and obligations 1–8, 10–12 and 14–15 remain open. The real program and any bit figure are out of scope. Landing check exits 0.

Status: target not yet established.
