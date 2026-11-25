# RR-KSC round 2: nodeC campaign transport

Proved: d0, the nodeC verifier read bound and its campaign budget consequences. Open: d1 pointwise transport, d2 counting bound, d3 D4 and its figure, and d4 ask/honest split. Obligation advanced: the D4 campaign theorem. These are model theorems, not implementation refinement or a contract figure.

Recovery after restart: the retained Level, Budget, Reads and CampaignBudget sources match the build host sources and have clean exit-0 receipts. No surviving lane job was found. Their unchanged compiles were reused. Statement attempt `rr-ksc-statement-1` exited 1 during name resolution and is unfinished; it is not counted as compiled. Earlier elaboration attempts were replaced by the successful sources listed in the receipts.

The generic level conservation and merged-slot bounds hold for every node function: changing node bytes does not change the read count. `verifier_reads_nodeC` proves a trace-length bound of 1111, which also bounds first reads. `budget_of_adv_nodeC` bounds the complete campaign log by `Q + k*1111`; `pre_budget_nodeC` bounds each recorded prefix by the same quantity. The only budget premise is a bound on adversary reads, universally in the oracle. There is no restriction on submissions or query contents.

The full statements of the d0 endpoints follow. All names below are in `AspisRR.RoundKSC2`.

`lean/refine/AspisRRKSC2Reads.lean:48`:

```lean
theorem verifier_reads_nodeC (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    (eval H (HitMass.verifier D (decision separatedNode) input)).1.length ≤ 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:12`:

```lean
theorem original_length_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D (decision separatedNode) P)).1.length ≤
      (eval H P).1.length + 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:18`:

```lean
theorem camp_length_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D (decision separatedNode) A n L h)).1.length ≤
        advReads D (decision separatedNode) A H n L h + n * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:34`:

```lean
theorem budget_of_adv_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    ∀ H : Bytes → State,
      (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ Q + k * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:43`:

```lean
theorem pre_budget_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q i : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q)
    (hi : i < k) : ∀ H : Bytes → State,
      (eval H (pre D (decision separatedNode) A i [] [])).1.length ≤ Q + k * 1111
```

The supporting declarations are `level_conservation_node`, `level_node`, `levels_node` in `AspisRRKSC2Level.lean`, `inPlace_bound_node`, `tail_bound_node`, `merged_bound_node` in `AspisRRKSC2Budget.lean`, and `merged_node_budget`, `mergedAll_node_budget`, `decision_node_budget` in `AspisRRKSC2Reads.lean`. They have no additional hypotheses beyond the explicit positive-capacity, nonempty-live-list, and valid-kind premises in those statements. Each new theorem's axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

For d1 the old `campMass` uses the old recorded extractor. The authorised definition change is to introduce a separate nodeC campaign win mass using `RoundKS83.failureObservable` on `RoundKS79.wordsFromRun RoundKS23.node`. No equality to old `campMass` is claimed. The forthcoming campaign bound is CONDITIONAL on the exact `SinglePassNodeC` target discharged by lane (c). Its body agrees with lane (c)'s fetched `AspisRRKSP2Statement.lean`.

Relative to the old `0.03 Q + 0.152 k + 0.1` model bound, the separate nodeC targeted-collision term `6 N^2/2^256` is additional. The later ask/honest form also needs an origin correspondence and honest-read route mass. Those are not discharged by the round 1 arbitrary-tag accounting theorem.

The item-29 emission is `6e52deafce8`, based on code `c88da9f6fbd`, with lexical call-graph check `c00a8de6d66`. The binary-node layout is `0x12 || left || 0xFF || right`. Measured public lengths are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment remain owed; this is not a pin of record. The call-graph observation is not a Lean proof. The real program and any bit figure are out of scope.

Focused evidence is in `RR-KSC-ROUND2-RECEIPTS.json`; dependency objects and the X20 environment are reused. Status: target not yet established.
