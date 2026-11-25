# RR-SALT round 153 statements

All theorems below are model execution, provenance or law results. OrderedTerminalConsumer is an unproved interface definition. No source-to-model refinement or composed redirect-resistance result is claimed.

`lean/refine/AspisRRSalt153Common.lean:29`

```lean
theorem common_marginal {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    selected (eval H (commonEnd D s m post dec)).2 k =
      ((eval H (observationProgram D s m k post)).2,eval H (localEnd D s m post dec))
```

`lean/refine/AspisRRSalt153Common.lean:40`

```lean
theorem common_retained_run {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (commonEnd D s m post dec)).2.2 = eval H (localEnd D s m post dec)
```

`lean/refine/AspisRRSalt153Executed.lean:16`

```lean
theorem executed_attempt (a : Nat → Program Bytes State AttemptTrace)
    (H : Bytes → State) (r k j : Nat) (t : AttemptTrace)
    (mem : (j,t) ∈ (eval H (loop a k r)).2.attempts) :
    t = (eval H (a j)).2
```

`lean/refine/AspisRRSalt153Executed.lean:44`

```lean
theorem completed_attempt {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) (b : Built)
    (completed : (eval H (attempt D m s k)).2.built = some b) :
    b = (eval H (forcedBuild D m s k)).2
```

`lean/refine/AspisRRSalt153Executed.lean:60`

```lean
theorem executed_completed_diagnostic {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State)
    (t : AttemptTrace) (b : Built)
    (entered : (k,t) ∈ (eval H (enrichedCall D m s)).2.attempts)
    (completed : t.built = some b) :
    b = (eval H (forcedBuild D m s k)).2
```

`lean/refine/AspisRRSalt153Indexed.lean:33`

```lean
theorem indexed_leaf_fields (m k : Nat) (f : Fin 3) (H : Bytes → State)
    (b : Built) (i : Nat) :
    (indexedLeaf m k f H b i).instanceId = ⟨8*m+k,f⟩ ∧
    (indexedLeaf m k f H b i).position = i ∧
    (indexedLeaf m k f H b i).label = H (indexedLeaf m k f H b i).address
```

`lean/refine/AspisRRSalt153Indexed.lean:42`

```lean
theorem executed_indexed_exclusion {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (f : Fin 3) (H : Bytes → State)
    (t : AttemptTrace) (b : Built) (calls : List (Invocation SRun))
    (event : Nat) (l : Leaf)
    (entered : (k.val,t) ∈ (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts)
    (completed : t.built = some b)
    (witness : (event,l) ∈ (indexedStage m.val k.val f H b).leaves ∧
      ¬ Round325.Semantics.KnownLabel nodeC calls l.instanceId l.label) :
    (event,l) ∈ (indexedStage m.val k.val f H
      (eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).2).leaves ∧
      ¬ Round325.Semantics.KnownLabel nodeC calls l.instanceId l.label
```

`lean/refine/AspisRRSalt153Join.lean:17`

```lean
theorem collect_at {A : Type} (r : Nat) (p : Fin r → Program Bytes State A)
    (H : Bytes → State) :
    (eval H (collect p)).2 = fun j => (eval H (p j)).2
```

`lean/refine/AspisRRSalt153Join.lean:32`

```lean
theorem joined_at {A B : Type} {r : Nat} (head : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (H : Bytes → State) :
    (eval H (joined head diagnostics)).2 =
      ((fun k => (eval H (diagnostics k)).2),(eval H head).2)
```

`lean/refine/AspisRRSalt153Join.lean:38`

```lean
theorem selected_core {A B : Type} {r : Nat} (head : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (k : Fin r) (H : Bytes → State) :
    ((eval H (joined head diagnostics)).2.1 k,
      (eval H (joined head diagnostics)).2.2) =
    ((eval H (diagnostics k)).2,(eval H head).2)
```

`lean/refine/AspisRRSalt153Join.lean:45`

```lean
theorem joined_log {A B : Type} {r : Nat} (head : Program Bytes State B)
    (diagnostics : Fin r → Program Bytes State A) (H : Bytes → State) :
    (eval H (joined head diagnostics)).1 =
      (eval H head).1 ++ (eval H (collect diagnostics)).1
```

`lean/refine/AspisRRSalt153LabelInstall.lean:20`

```lean
theorem labels_fresh_after_salts {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (i : Fin 262144) :
    Round102.install (derivAddress (inventoryData D) s) v emptyTable
      (famAddr f.val pay (familySalt salts) i.val) = none
```

`lean/refine/AspisRRSalt153LabelInstall.lean:35`

```lean
theorem ordered_label_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (pay : Values n → Nat → Bytes)
    (score : Run → ℚ) :
    lazyMean (orderedEnd D s C dec) emptyTable score = mean (fun v : Values n =>
      if Function.Injective (saltsAt v m k f) then
        mean (fun labels : Fin 262144 → State =>
          lazyMean (orderedEnd D s C dec)
            (Round102.install
              (fun i : Fin 262144 => famAddr f.val (pay v) (familySalt (saltsAt v m k f)) i.val)
              labels (Round102.install (derivAddress (inventoryData D) s) v emptyTable)) score)
      else lazyMean (orderedEnd D s C dec)
        (Round102.install (derivAddress (inventoryData D) s) v emptyTable) score)
```

`lean/refine/AspisRRSalt153Labels.lean:18`

```lean
theorem salted_label_addresses (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (distinct : Function.Injective salts) :
    Function.Injective (fun i : Fin 262144 => famAddr f.val pay (familySalt salts) i.val)
```

`lean/refine/AspisRRSalt153Labels.lean:30`

```lean
theorem salted_label_law {O : Type} (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (distinct : Function.Injective salts)
    (p : Program Bytes State O) (t : Table Bytes State)
    (fresh : ∀ i : Fin 262144, t (famAddr f.val pay (familySalt salts) i.val) = none)
    (score : View Bytes State O → ℚ) :
    lazyMean p t score = mean (fun labels : Fin 262144 → State =>
      lazyMean p (Round102.install
        (fun i : Fin 262144 => famAddr f.val pay (familySalt salts) i.val) labels t) score)
```

`lean/refine/AspisRRSalt153Labels.lean:43`

```lean
theorem reference_stored_labels (B W : Nat) (q : Program Bytes State Bytes)
    (t : Table Bytes State)
    (budget : ∀ H, ((eval (complete t H) q).2.length - 31) ≤ W) :
    mean (fun labels : Fin B → State => lazyMean q t (fun z =>
      if ∃ i, Round56.SuppliedLabel z.2 (labels i) then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256
```

INTERFACE ONLY: `lean/refine/AspisRRSalt153Interface.lean:25`

```lean
def OrderedTerminalConsumer {Private : Type} {n : Nat} (D : OrderedData Private)
    (seeds : Fin (8*n) → NZ) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (T : Trace SRun (Outcome × Bool)) (iv : State) (Q Q_H Q_S : Nat)
    (coins : HonestIdeal.Coins) : Prop :=
  (∀ H, eval H (erase T) = eval H (orderedEnd D seeds C dec)) ∧
  (Round154.mass T (Round325.acceptedResidual nodeC dec (RoundSalt68.terminal nodeC)
      iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)) ∧
  (∀ eps_terminal eps_collision eps_duplicate eps_outside : ℚ,
    Round325.TerminalMissingTarget nodeC T dec (RoundSalt68.terminal nodeC) eps_terminal →
    Round154.mass T (Round325.Semantics.Collision iv Q) ≤ eps_collision →
    Round154.mass T Round67.DuplicateHonestLeaf ≤ eps_duplicate →
    Round154.mass T (Round325.Semantics.Outside2 nodeC dec) ≤ eps_outside →
    Round325.weakMass nodeC (orderedEnd D seeds C dec) ≤
      lazyMean (orderedEnd D seeds C dec) emptyTable
        (fun r => mean (fun c : HonestIdeal.Coins =>
          if Round325.FreshKS nodeC (Round321.own nodeC T) r c then (1:ℚ) else 0)) +
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + eps_collision + eps_duplicate + eps_outside)

```
