import F2NightPerm

/-! Honest semantic field construction from the challenged owner's public key
and challenged nullifier. The builder's input contains no input-note secret key. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open R0P AspisR1 AspisR1.SpendRelation
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_map qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

structure OutputOpening where
  owner : Key
  value : M31Exact
  salt : Key

structure FieldInputs where
  asset : M31Exact
  inputValue : M31Exact
  inputSalt : Key
  path : Fin 24 → Bool × Key
  change : OutputOpening
  recipient : Option OutputOpening

structure HonestFields where
  nullifier : Key
  anchor : Key
  change : Key
  recipient : Option Key

def outputCommitment (asset : M31Exact) (o : OutputOpening) : PermQ M31Exact Key :=
  noteCommitmentQ o.owner o.value asset o.salt

def buildFields (pk nf : Key) (a : FieldInputs) : PermQ M31Exact HonestFields :=
  (noteCommitmentQ pk a.inputValue a.asset a.inputSalt).bind fun leaf =>
  (merkleRootAuxQ leaf a.path 24).bind fun anchor =>
  (outputCommitment a.asset a.change).bind fun change =>
    match a.recipient with
    | none => .ret ⟨nf, anchor, change, none⟩
    | some o => (outputCommitment a.asset o).map fun recipient => ⟨nf, anchor, change, some recipient⟩

private theorem merkle_count (F : PState → PState) (leaf : Key)
    (path : Fin 24 → Bool × Key) (n : Nat) :
    (merkleRootAuxP F leaf path n).2 = min n 24 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 24
    · rw [merkleRootAuxP, dite_eq_left h]
      simp only [ih, merkleStepP_snd]
      omega
    · rw [merkleRootAuxP, dite_eq_right h, ih]
      omega

private theorem eval_map {A B : Type} (F : PState → PState) (f : A → B) (p : PermQ M31Exact A) :
    evalCount F (p.map f) = (f (run F p), (evalCount F p).2) := by
  simp only [evalCount, run_map, qs_map]

theorem buildFields_count (F : PState → PState) (pk nf : Key) (a : FieldInputs) :
    (qs F (buildFields pk nf a)).length = 30 + (if a.recipient.isSome then 3 else 0) := by
  change (evalCount F (buildFields pk nf a)).2 = _
  cases hr : a.recipient <;>
    simp only [buildFields, outputCommitment, F2CountExt.eval_bind, eval_noteCommitment,
      eval_merkleRootAux, merkle_count, noteCommitmentP_snd, hr, eval_ret, eval_map] <;> rfl

/-- Model of the fields of a validated spend. The challenged owner key and
the challenged nullifier replace the two computations that need the input secret. -/
def fromSpend (pub : Public M31Exact) (w : Wspend) : FieldInputs where
  asset := pub.assetId
  inputValue := (w.inputValue.val : M31Exact)
  inputSalt := w.salt
  path := w.path
  change := ⟨w.changeOwner, (w.changeValue.val : M31Exact), w.changeSalt⟩
  recipient := match pub.variant with
    | .privateTransfer => some ⟨w.recipientOwner, (w.outputValue.val : M31Exact), w.recipientSalt⟩
    | .withdrawal => none

private theorem commitment_run (pk : Key) (v asset : M31Exact) (salt : Key) :
    run poseidonPermutation (noteCommitmentQ pk v asset salt) = noteCommitment pk v asset salt := by
  exact (congrArg Prod.fst (eval_noteCommitment poseidonPermutation pk v asset salt)).trans
    (noteCommitmentP_fst pk v asset salt)

private theorem rootAux_run (leaf : Key) (path : Fin 24 → Bool × Key) (n : Nat) :
    run poseidonPermutation (merkleRootAuxQ leaf path n) = merkleRootAux leaf path n := by
  have h : run poseidonPermutation (merkleRootAuxQ leaf path n) =
      (merkleRootAuxP poseidonPermutation leaf path n).1 :=
    congrArg Prod.fst (eval_merkleRootAux poseidonPermutation leaf path n)
  exact h.trans (merkleRootAuxP_fst leaf path n)

private theorem root_run (leaf : Key) (path : Fin 24 → Bool × Key) :
    run poseidonPermutation (merkleRootAuxQ leaf path 24) = merkleRoot leaf path :=
  rootAux_run leaf path 24

theorem buildFields_spend (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w) :
    run poseidonPermutation (buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) (fromSpend pub w)) =
      ⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩ := by
  have hi := h.2.1
  have hc := h.2.2.2.1
  change pub.change = noteCommitment w.changeOwner (w.changeValue.val : M31Exact) pub.assetId w.changeSalt at hc
  have hv := h.2.2.2.2.1
  have hn := hi.nullifier
  have ha := hi.membership
  rw [buildFields, F2WitnessIdeal.run_bind, F2WitnessIdeal.run_bind, F2WitnessIdeal.run_bind]
  simp only [fromSpend, outputCommitment, commitment_run, root_run, ← ha, ← hc, ← hn]
  cases hvariant : pub.variant with
  | privateTransfer =>
    simp only [variantOutput, hvariant] at hv
    change pub.recipient = some (noteCommitment w.recipientOwner (w.outputValue.val : M31Exact)
      pub.assetId w.recipientSalt) at hv
    simp only [run_map, commitment_run, ← hv]
  | withdrawal =>
    have hs := h.1
    simp only [PublicOptionShape.canonical, hvariant] at hs
    have hr : pub.recipient = none := Option.isNone_iff_eq_none.mp hs.1
    rw [hr]
    rfl

#print axioms buildFields_count
#print axioms buildFields_spend

end AspisE2E.F2Night
