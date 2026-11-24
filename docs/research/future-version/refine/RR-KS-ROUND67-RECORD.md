# RR-KS round 67

Proved: the nodeC path, reversed from root toward leaf, is linked; its top hashes to the path root when the path is nonempty; an accepted run supplies such a chain and terminal-log reads. Open: show the top read lies in the actual commitment cut, recover the cut and committed values, transport the failure-or-collision theorem, and prove the campaign bound. These are model results, not source refinement. The real program and any bit figure are out of scope.

Obligation: advances the D4 campaign theorem by constructing the linked accepted path needed for nodeC cut recovery. The deployed-verifier refinement remains paused. No submission or query restriction is added.

The nodeC layout corresponds to the client emission recorded at 6e52deafce8, from c88da9f6fbd. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. The measured public lengths are 1520 and 1524. Fixtures and devnet deployment remain outstanding; this emission is not a pin of record.

## Statements

`AspisRRKS67Chain.lean:11`:

```lean
theorem path_chain_aux (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (a : Bytes) (suffix : List Bytes)
    (hs : AspisRR.RoundKS63.linked H (a :: suffix)) :
    AspisRR.RoundKS63.linked H
      ((AspisRR.RoundKS23.trace path (H a) H).reverse ++ (a :: suffix))
```

`AspisRRKS67Chain.lean:27`:

```lean
theorem path_chain (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (a : Bytes) :
    AspisRR.RoundKS63.linked H
      ((a :: AspisRR.RoundKS23.trace path (H a) H).reverse)
```

`AspisRRKS67Chain.lean:33`:

```lean
theorem path_top (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (v : State) (hne : slots ≠ []) :
    ∃ top rest, (AspisRR.RoundKS23.trace path v H).reverse = top :: rest ∧
      H top = AspisRR.RoundKS23.fold path v H
```

`AspisRRKS67Accepted.lean:18`:

```lean
theorem accepted_path_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          AspisRR.RoundKS63.linked H
            ((leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse) ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse,
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a
```

The only theorem hypothesis on an execution is acceptance, as required by the target; `hne` states the nonempty path needed to identify a top node. The auxiliary suffix hypothesis expresses an already linked suffix for induction and does not constrain any adversary. The remaining inputs are universally quantified. `path_top` and the path lemmas are mathematical helpers; `accepted_path_chain` is an accepted-run model theorem. None proves that the top is before the commitment frame or supplies a comparison cut.

Validation: the two final source versions were compiled separately; their exact source hashes, revision, attempt identifiers, resource measurements, search paths, and axiom audits are in RR-KS-ROUND67-RECEIPTS.json. Earlier dependency objects were reused. The first chain compile preceded the source change adding `path_top` and is not cited as validation of the final source. No unchanged compile was rerun.

Next: identify the actual commitment frame and derive that its committed root places the accepted chain's top read in its prefix, outside the nodeC collision event. Then propagate down the chain, build the cut comparison path, compose terminal authentication, and proceed to the terminal arm of failure-or-collision transport and the split-read campaign theorem. The campaign and numerical comparison remain unproved.

Landing check exits 0.

Status: target not yet established.
