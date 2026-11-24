# RR-KS round 16: campaign classifier-hit transport, partial

Proved: the campaign trace and expected decoder-weight accounting are generic in the decision; the nodeC verifier supplies the pass weight; and the shared campaign's classifier-hit mass is bounded in the attacker's own query count. Open: the single-pass soundness transport, collision and read-budget transport, D4 campaign theorem and requested numerical figures, and the client merged-level body. This advances the D4 campaign theorem contract obligation; it does not establish it.

The reference is the client union emission of extraction 6e52deafce8 from source c88da9f6fbd. The lexical call-graph record c00a8de6d66 is not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain owed. Measured public lengths are 1520 and 1524. The real program and any bit figure are out of scope.

All statements below are model theorems, not source refinements. The nodeC is 0x12 || left || 0xFF || right; its separation is proved in round 15 and used through nodeC_expected. In the generic weight and hit bounds, hP is the expected verifier weight at every input and table; nodeC_expected discharges it at nodeC. The only premise on the adversary in nodeC_hit_mass is hadv, a bound on its own query count. The quantified decoder, adversary, inputs and oracle are unrestricted. The generic results do not establish a soundness event inclusion.

`AspisRRKS16Weight.lean:17`:

```lean
theorem campP_eval (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      eval H (campP D d A n L h) =
        ((eval H (camp D d A n L h)).1,
          ((eval H (camp D d A n L h)).2,
            advReads D d A H n L h))
```

`AspisRRKS16Weight.lean:38`:

```lean
theorem campP_expected (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (P : ℚ)
    (hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
        (AspisR33.HitMass.verifier D d input) T ≤ P) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (T : Table Bytes State),
      expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
        (campP D d A n L h) T ≤ (n : ℚ) * P
```

`AspisRRKS16Weight.lean:126`:

```lean
theorem nodeC_expected (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
      (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) input) T ≤
      AspisRowStarts40.verifierCharge40
```

`AspisRRKS16Hit.lean:82`:

```lean
theorem nodeC_hit_mass (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * AspisRowStarts40.verifierCharge40
```

`AspisRRKS16Hit.lean:17`:

```lean
theorem camp_hit_mass_expect (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P : ℚ)
    (hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
        (AspisR33.HitMass.verifier D d input) T ≤ P)
    (hadv : ∀ H : Bytes → State, advReads D d A H k [] [] ≤ Q) :
    lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * P
```

The focused X20 compiles and axiom audits are in `RR-KS-ROUND16-RECEIPTS.json`; unchanged earlier objects were reused. The old single-pass proof invokes the old decision in `Round190.single_failure_le` and its extraction and collision arguments; replacing that decision requires those arguments for the changed node inputs. Round 160's salt pre-sampling establishes a law for salt addresses, but does not by itself transport both arms of MissingLabelSHA2 or establish the stored-arm issued-input routing. No such transport is claimed here. The next step is the parameterised single-pass extraction and collision proof, followed by the pass read budget and campaign composition. The client loop was not reached. Landing check exits 0.

Status: target not yet established.
