Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 256 establishes three pointwise model lemmas in `lean/refine/AspisRR256PaidReader.lean`; it does not establish a real-program refinement or the campaign win bound. Their complete statements follow.

`classified_reader_paid_entry` (line 17) identifies a least indexed prefix reader with the first whole-log entry. The prefix equality, read, aligned origin and least-index premises describe a particular witness; none constrains adversarial submissions or queries. Its origin need not be paid despite the theorem's name.

```lean
theorem classified_reader_paid_entry {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before rest : List (Bytes × State))
    (hp : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) :
    ∃ first later, (run H (genNK tape C D)).1.zip
        (run H (genNK tape C D)).2.2.1 = first ++ ((a,u),o) :: later ∧
      a ∉ first.map entAddr
```

`classified_reader_hit_union` (line 46) bounds a hit at any such reader with adversary or verifier origin by the distinct paid-address union. Its existential is the event being bounded, not a campaign assumption.

```lean
theorem classified_reader_hit_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → Prop) :
    indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a) ≤
    ∑ a ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit a)
```

`classified_answer_hit_union` (line 70) replaces the hit on an address by a hit on its logged answer and uses consistency with the shared oracle.

```lean
theorem classified_answer_hit_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → State → Prop) :
    indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a u) ≤
    ∑ a ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit a (H a))
```

Item 1 remains partial: no theorem yet derives the classified forged-start answer hit from the FreshKS score or a campaign win. The exact next step is to port `freshKS_pointwise_G` to a selected `genNK` submission prefix, connecting the round 219 forged-start data and accepted checks to round 251's selected row and classified reader, and account for the extractor bank-abort term. The present union does not itself supply this inclusion. Item 2 is open: no adaptive first-hit mass law, verifier-pass aggregation or excluded-event mass bound is proved. Item 3 is open because the bound is unavailable. No figure is asserted. The real program and any bit figure are out of scope.

`MissingTarget` and `AverageMissingTarget` concern the END experiment's `MissingLabelSHA2`, including both its stored-window and terminal-preimage arms. The round 153 stored arm retains its issued-input routing premise; round 160's fixed-address salt pre-sampling law alone does not supply the general adaptive label transport or all-session inventory. Those attachments remain open.

The only theorem hypotheses are those displayed above: the first theorem's prefix and first-reader witness, and the two union events' existential witnesses. They do not restrict a campaign. Focused X20 attempts and axiom output are recorded in `RR-LEAN-ROUND256-RECEIPTS.json`, with the ordered search path in `RR-LEAN-ROUND256-LEAN-PATH.txt`. Prior compiled dependencies were reused. Landing check exits 0.

Status: target not yet established.
