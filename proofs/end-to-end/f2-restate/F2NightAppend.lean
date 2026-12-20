import F2NightHonest

/-! Counted construction of the append root and checked carry entry using
only output commitments, the append index and the snapshot frontier. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open R0P AspisR1 AspisR1.SpendRelation
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind qs_bind)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

structure AppendInputs where
  index : Nat
  frontier : Fin 20 → Key

structure AppendFields where
  root : Key
  carry : Option Key

def appendInputs (pub : Public M31Exact) : AppendInputs :=
  ⟨pub.nextPairIndex, pub.snapshotFrontier⟩

def appendStep (a : AppendInputs) (level : Fin 20) (cur : Key) : PermQ M31Exact Key :=
  if ((a.index >>> level.val) &&& 1) = 0 then
    nodeCompressQ cur (AppendNode.frozenEmpty level.castSucc)
  else nodeCompressQ (a.frontier level) cur

def appendPrefix (a : AppendInputs) (leaf : Key) : Nat → PermQ M31Exact Key
  | 0 => .ret leaf
  | n+1 => if h : n < 20 then (appendPrefix a leaf n).bind (appendStep a ⟨n, h⟩)
    else appendPrefix a leaf n

def pairQuery (change : Key) (recipient : Option Key) : PermQ M31Exact Key :=
  match recipient with
  | none => nodeCompressQ change (fun _ => 0)
  | some r => nodeCompressQ r change

def buildAppend (a : AppendInputs) (change : Key) (recipient : Option Key) :
    PermQ M31Exact AppendFields :=
  (pairQuery change recipient).bind fun pair =>
  (appendPrefix a pair 20).bind fun root =>
    if digestCarry a.index < 20 then
      (appendPrefix a pair (digestCarry a.index)).bind fun carry => .ret ⟨root, some carry⟩
    else .ret ⟨root, none⟩

def buildWithAppend (pk nf : Key) (f : FieldInputs) (a : AppendInputs) :
    PermQ M31Exact (HonestFields × AppendFields) :=
  (buildFields pk nf f).bind fun fields =>
  (buildAppend a fields.change fields.recipient).bind fun appended =>
  .ret (fields, appended)

theorem appendPrefix_eq (pub : Public M31Exact) (leaf : Key) (n : Nat) :
    appendPrefix (appendInputs pub) leaf n = pathPrefixQ pub leaf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · simp only [appendPrefix, pathPrefixQ, dite_eq_left h, ih]
      rfl
    · simp only [appendPrefix, pathPrefixQ, dite_eq_right h, ih]

private theorem appendPrefix_run (pub : Public M31Exact) (leaf : Key) (n : Nat) :
    run poseidonPermutation (appendPrefix (appendInputs pub) leaf n) =
      AppendPath.pathPrefix pub leaf n := by
  rw [appendPrefix_eq]
  exact (congrArg Prod.fst (eval_pathPrefix poseidonPermutation pub leaf n)).trans
    (pathPrefixP_fst pub leaf n)

private theorem appendStep_count (F : PState → PState) (a : AppendInputs) (level : Fin 20)
    (cur : Key) : (evalCount F (appendStep a level cur)).2 = 1 := by
  unfold appendStep
  split <;> rw [eval_nodeCompress, nodeCompressP_snd]

theorem appendPrefix_count (F : PState → PState) (a : AppendInputs) (leaf : Key) (n : Nat) :
    (evalCount F (appendPrefix a leaf n)).2 = min n 20 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · simp only [appendPrefix, dite_eq_left h, F2CountExt.eval_bind, ih, appendStep_count]
      omega
    · simp only [appendPrefix, dite_eq_right h, ih]
      omega

private theorem pairQuery_count (F : PState → PState) (change : Key) (recipient : Option Key) :
    (evalCount F (pairQuery change recipient)).2 = 1 := by
  cases recipient <;> simp only [pairQuery, eval_nodeCompress, nodeCompressP_snd]

/-- Once the pair is built, charge the full traversal and a separate carry traversal. -/
theorem buildAppend_count (F : PState → PState) (a : AppendInputs) (change : Key)
    (recipient : Option Key) :
    (qs F (buildAppend a change recipient)).length =
      21 + (if digestCarry a.index < 20 then digestCarry a.index else 0) := by
  change (evalCount F (buildAppend a change recipient)).2 = _
  by_cases hc : digestCarry a.index < 20
  · simp only [buildAppend, ite_eq_left hc, F2CountExt.eval_bind, eval_ret, pairQuery_count,
      appendPrefix_count, Nat.min_self, Nat.min_eq_left (Nat.le_of_lt hc), Nat.add_zero, ← Nat.add_assoc]
  · simp only [buildAppend, ite_eq_right hc, F2CountExt.eval_bind, eval_ret, pairQuery_count,
      appendPrefix_count, Nat.min_self, Nat.add_zero]

theorem buildWithAppend_count (F : PState → PState) (pk nf : Key) (f : FieldInputs)
    (a : AppendInputs) :
    (qs F (buildWithAppend pk nf f a)).length =
      (30 + (if f.recipient.isSome then 3 else 0)) +
        (21 + (if digestCarry a.index < 20 then digestCarry a.index else 0)) := by
  simp only [buildWithAppend, qs_bind, List.length_append, buildFields_count, buildAppend_count]
  rfl

private theorem run_node (left right : Key) :
    run poseidonPermutation (nodeCompressQ left right) = nodeCompress left right :=
  (congrArg Prod.fst (eval_nodeCompress poseidonPermutation left right)).trans
    (nodeCompressP_fst left right)

private theorem pairQuery_run (pub : Public M31Exact) (h : PublicOptionShape.canonical pub) :
    some (run poseidonPermutation (pairQuery pub.change pub.recipient)) = outputPair pub := by
  cases hv : pub.variant with
  | privateTransfer =>
    simp only [PublicOptionShape.canonical, hv] at h
    cases hr : pub.recipient with
    | none => simp [hr] at h
    | some r => simp only [outputPair, hv, hr, Option.map_some, pairQuery, run_node]
  | withdrawal =>
    simp only [PublicOptionShape.canonical, hv] at h
    have hr : pub.recipient = none := Option.isNone_iff_eq_none.mp h.1
    simp only [outputPair, hv, hr, pairQuery, run_node]

theorem buildAppend_binding (pub : Public M31Exact) (hshape : PublicOptionShape.canonical pub)
    (h : AppendBinding pub) :
    run poseidonPermutation (buildAppend (appendInputs pub) pub.change pub.recipient) =
      ⟨pub.nextRoot, if hc : digestCarry pub.nextPairIndex < 20 then
        some (pub.nextFrontier ⟨digestCarry pub.nextPairIndex, hc⟩) else none⟩ := by
  obtain ⟨pair, hp, hr, hf⟩ := h
  have he : run poseidonPermutation (pairQuery pub.change pub.recipient) = pair :=
    Option.some.inj ((pairQuery_run pub hshape).trans hp)
  rw [buildAppend, run_bind, run_bind, he, appendPrefix_run, ← hr]
  have hi : (appendInputs pub).index = pub.nextPairIndex := rfl
  rw [hi]
  by_cases hc : digestCarry pub.nextPairIndex < 20
  · simp only [ite_eq_left hc, dite_eq_left hc, run_bind, appendPrefix_run, ← hf hc]
    rfl
  · simp only [ite_eq_right hc, dite_eq_right hc]
    rfl

theorem buildWithAppend_spend (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w) :
    run poseidonPermutation (buildWithAppend (ownerKey w.sk) (nullifierHash w.sk w.salt)
      (fromSpend pub w) (appendInputs pub)) =
      (⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩,
        ⟨pub.nextRoot, if hc : digestCarry pub.nextPairIndex < 20 then
          some (pub.nextFrontier ⟨digestCarry pub.nextPairIndex, hc⟩) else none⟩) := by
  rw [buildWithAppend, run_bind, buildFields_spend pub w h, run_bind]
  change ((⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩ : HonestFields),
    run poseidonPermutation (buildAppend (appendInputs pub) pub.change pub.recipient)) = _
  rw [buildAppend_binding pub h.1 h.2.2.2.2.2]

#print axioms appendPrefix_eq
#print axioms appendPrefix_count
#print axioms buildAppend_count
#print axioms buildWithAppend_count
#print axioms buildAppend_binding
#print axioms buildWithAppend_spend

end AspisE2E.F2Night
