# Round 132 exact statements

All names below are in `AspisRR.Round132`; all files use `set_option autoImplicit false` and `noncomputable section`. These are model results, not source refinements. The complete source files are authoritative for imports and definition expansion.

## AspisRR132WindowBudget.lean

SHA256 `6fe0788e82e65ff69fca9040df27d224232b367d8fab2ab6029722ad5f104c3a`.

`AspisRR132WindowBudget.lean:14`

```lean
def compressionCalls (n : Nat) : Nat := (n + 72) / 64
```

`AspisRR132WindowBudget.lean:16`

```lean
def W_H (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => Round80.NonHonest r.1)).map
    (fun r => r.2.length - 31)).sum
```

`AspisRR132WindowBudget.lean:21`

```lean
def C_H (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => Round80.NonHonest r.1)).map
    (fun r => compressionCalls r.2.length)).sum
```

`AspisRR132WindowBudget.lean:25`

```lean
theorem windows_le_compressions (n : Nat) :
    n - 31 ≤ 64 * compressionCalls n
```

`AspisRR132WindowBudget.lean:30`

```lean
theorem read_le_compressions (n : Nat) : 1 ≤ compressionCalls n
```

`AspisRR132WindowBudget.lean:36`

```lean
theorem W_H_le_64_C_H (reads : List (VisitTrace.Origin × Bytes)) :
    W_H reads ≤ 64 * C_H reads
```

`AspisRR132WindowBudget.lean:48`

```lean
def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  (reads.filter (fun r => Round80.NonHonest r.1)).flatMap
    (fun r => Round125.windows r.2)
```

`AspisRR132WindowBudget.lean:52`

```lean
theorem queryWindows_length (reads : List (VisitTrace.Origin × Bytes)) :
    (queryWindows reads).length = W_H reads
```

`AspisRR132WindowBudget.lean:63`

```lean
theorem fixed_windows (B : Nat) (reads : List (VisitTrace.Origin × Bytes)) :
    mean (fun labels : Fin B → State =>
      if ∃ i input origin, (origin,input) ∈ reads ∧ Round80.NonHonest origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) ≤
      (W_H reads : ℚ)*B/(2:ℚ)^256
```

## AspisRR132HonestDescent.lean

SHA256 `3f30c7e4f5dac50a8ac5497719f237fe3c129da8b3548a69384f00c459b59831`.

`AspisRR132HonestDescent.lean:19`

```lean
theorem honest_build_descent {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (v w : Invocation SRun)
    (lv : (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist view.1)
    (lw : (Round49.sharedLog w.publicInput w.history w.call.privateRun).Sublist view.1)
    (id jd : CommitmentId) (t u : Tree) (root other : State) {n : Nat}
    (a b : TreeBuild n) (i j : Nat)
    (va : a.valid v.publicInput v.history v.call.privateRun id t root i)
    (vb : b.valid w.publicInput w.history w.call.privateRun jd u other j)
    (different : id ≠ jd ∨ t ≠ u ∨ i ≠ j) (same : a.root = b.root) :
    (∃ k l h m, (k,l) ∈ a.leaves ∧ (h,m) ∈ b.leaves ∧
      Round49.Saved v.call.privateRun t l ∧ Round49.Saved w.call.privateRun u m ∧
      Round67.coordinate t l ≠ Round67.coordinate u m ∧ l.address = m.address) ∨
    BinCombinedMerkleCollision.Coll iv Q view
```

`AspisRR132HonestDescent.lean:90`

```lean
theorem honest_cached_parent_routing (iv : State) (Q : Nat)
    (H : Bytes → State) (z : Round56.Observation)
    (consistent : ∀ q ∈ z.1, q.2 = H q.1)
    (budget : firstReads emptyTable z.1 ≤ Q)
    (v w : Invocation SRun) (mv : v ∈ z.2.2.2) (mw : w ∈ z.2.2.2)
    (lv : (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist z.1)
    (lw : (Round49.sharedLog w.publicInput w.history w.call.privateRun).Sublist z.1)
    (id jd : CommitmentId) (t u : Tree) (root other : State) {n : Nat}
    (a b : TreeBuild (n+1)) (i j : Nat)
    (va : a.valid v.publicInput v.history v.call.privateRun id t root i)
    (vb : b.valid w.publicInput w.history w.call.privateRun jd u other j)
    (different : id ≠ jd ∨ t ≠ u ∨ i ≠ j)
    (cached : Round80.buildAddress a = Round80.buildAddress b) :
    Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z
```

## AspisRR132PreimageWindow.lean

SHA256 `81764343688807b0976d532538e356b528deffde84b507ddb49e701bf295ce70`.

`AspisRR132PreimageWindow.lean:20`

```lean
def shownFor (calls : List (Invocation SRun)) (id : CommitmentId) : List State :=
  (Finset.univ.toList : List State).filter (Round59.KnownLabel calls id)
```

`AspisRR132PreimageWindow.lean:23`

```lean
theorem mem_shownFor (calls : List (Invocation SRun)) (id : CommitmentId) (l : State) :
    l ∈ shownFor calls id ↔ Round59.KnownLabel calls id l
```

`AspisRR132PreimageWindow.lean:28`

```lean
theorem parent_contains (children : Children) (slot : Fin 2) :
    Round56.SuppliedLabel (nodeInput children) (children slot)
```

`AspisRR132PreimageWindow.lean:43`

```lean
theorem path_parent_window (H : Bytes → State) (log : List (Bytes × State))
    (a : Bytes) (label : State) {ss : List (Fin 2)} (path : Path ss)
    (nonempty : ss ≠ []) (answer : H a = label)
    (recorded : RecordedInputs H log (BinMerkle32Leaf.fullTrace H path a)) :
    ∃ input value, (input,value) ∈ log ∧ Round56.SuppliedLabel input label
```

`AspisRR132PreimageWindow.lean:60`

```lean
theorem preimage_terminal_window (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (candidate : Round56.Candidate D z p q kind k v)
    (preimage : Round64.PreimageAt D z p kind v id t) :
    ∃ event l input value, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      (input,value) ∈ (Round64.terminal D z).1 ∧
      Round56.SuppliedLabel input l.label ∧ l.label ∉ shownFor z.2.2.2 id
```

`AspisRR132PreimageWindow.lean:89`

```lean
theorem verifier_only_no_hidden (log : List (Bytes × State))
    (honest shown : Nat → List State) :
    ¬ Round131.HiddenLabelQuery (log.map (fun av => (.verifier,av.1))) honest shown
```

## AspisRR132StoppedTransport.lean

SHA256 `088e1f43aea4bccbdc088e6e3ad973966ce08eaff5b88779bcf7239be34aecf5`.

`AspisRR132StoppedTransport.lean:15`

```lean
variable {I A O : Type}
```

`AspisRR132StoppedTransport.lean:20`

```lean
inductive StoppedCoverage [DecidableEq I] (D : I → I → (A ≃ A) → Prop) :
    Program I A (Option O) → Program I A (Option O) → Table I A → Table I A → Prop where
  | discard (q : Program I A (Option O)) (t u : Table I A) :
      StoppedCoverage D (.done none) q t u
  | covered (p q : Program I A (Option O)) (t u : Table I A)
      (h : FreshCoverage D p q t u) : StoppedCoverage D p q t u
  | retained (i : I) (a : A) (p q : A → Program I A (Option O)) (t u : Table I A)
      (input : D i i (Equiv.refl A)) (left : t i = some a) (right : u i = some a)
      (next : StoppedCoverage D (p a) (q a) t u) :
      StoppedCoverage D (.ask i p) (.ask i q) t u
  | fresh (i j : I) (e : A ≃ A) (p q : A → Program I A (Option O)) (t u : Table I A)
      (input : D i j e) (left : t i = none) (right : u j = none)
      (next : ∀ a, StoppedCoverage D (p a) (q (e a)) (put t i a) (put u j (e a))) :
      StoppedCoverage D (.ask i p) (.ask j q) t u
```

`AspisRR132StoppedTransport.lean:37`

```lean
theorem stopped_coupling [Fintype A] [Nonempty A] [DecidableEq I]
    (D : I → I → (A ≃ A) → Prop) (p q : Program I A (Option O)) (t u : Table I A)
    (coverage : StoppedCoverage D p q t u) (f : O → ℚ) (nonneg : ∀ o, 0 ≤ f o) :
    lazyMean p t (fun r => r.2.elim 0 f) ≤ lazyMean q u (fun r => r.2.elim 0 f)
```

`AspisRR132StoppedTransport.lean:67`

```lean
theorem stopped_window_kernel (B W : Nat)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
    (coverage : ∀ labels, StoppedCoverage D (p labels) q (t labels) u)
    (budget : ∀ H, ∀ reads, (eval (complete u H) q).2 = some reads → W_H reads ≤ W) :
    mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
      r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
        Round80.NonHonest origin ∧ Round56.SuppliedLabel input (labels i)
        then (1:ℚ) else 0))) ≤ (W:ℚ)*B/(2:ℚ)^256
```
