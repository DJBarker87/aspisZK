import F2NightMembership
import E2EPoolPoseidonBridge

/-! Pool input leaf and depth-20 membership from the challenged owner key.
The extracted leaf bridge retains its existing slice-iterator projection. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisE2E.PoseidonBridge AspisE2E.PoolPoseidonBridge
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)

def inputMembership20 (pk : Key) (value asset : M31Exact) (salt : Key)
    (index : U32) (siblings : Fin 20 → Key) : PermQ M31Exact (Option (Key × Key)) :=
  if index.val < 2 ^ 20 then
    (noteCommitmentQ pk value asset salt).bind fun leaf =>
      (membershipQuery index siblings leaf).map (Option.map (fun root => (leaf, root)))
  else .ret none

theorem inputMembership20_count (F : Perm M31Exact) (pk : Key) (value asset : M31Exact)
    (salt : Key) (index : U32) (siblings : Fin 20 → Key) :
    (qs F (inputMembership20 pk value asset salt index siblings)).length =
      if index.val < 2 ^ 20 then 23 else 0 := by
  unfold inputMembership20
  split
  · rw [qs_bind, List.length_append, qs_map, membershipQuery_count, ite_eq_left ‹_›]
    have hn := congrArg Prod.snd (eval_noteCommitment F pk value asset salt)
    change (qs F (noteCommitmentQ pk value asset salt)).length = _ at hn
    rw [hn, noteCommitmentP_snd]
  · rfl

theorem inputMembership20_out_of_range (F : Perm M31Exact) (pk : Key)
    (value asset : M31Exact) (salt : Key) (index : U32) (siblings : Fin 20 → Key)
    (hi : 2 ^ 20 ≤ index.val) :
    run F (inputMembership20 pk value asset salt index siblings) = none ∧
    qs F (inputMembership20 pk value asset salt index siblings) = [] := by
  rw [inputMembership20, ite_eq_right (Nat.not_lt.mpr hi)]
  exact ⟨rfl, rfl⟩

/-- Starting with the same owner-key words used by the common relation, the
typed candidate computes the extracted leaf and the membership-mirror anchor.
The membership suffix retains one state per parent call in source order. -/
theorem inputMembership20_refines (view : FieldView2) (proj : FieldProjection2 view)
    (owner salt leaf : Digest12) (value asset index : U32) (siblings : Fin 20 → Digest12)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt)
    (hv : Canon value) (ha : Canon asset) (hi : index.val < 2 ^ 20)
    (hpath : ∀ i, CanonicalWords11 (siblings i))
    (hleaf : AspisX2.aspis_statement.pool_v1.format.pool_v1_note_commitment
      owner value asset salt = .ok leaf) :
    let leafQ := noteCommitmentQ (absDigest owner) (absM31 value) (absM31 asset) (absDigest salt)
    let p := inputMembership20 (absDigest owner) (absM31 value) (absM31 asset) (absDigest salt)
      index (absDigest ∘ siblings)
    ∃ root trace, membershipSource index siblings leaf = .ok (.root root trace) ∧
      CanonicalWords11 root ∧ run poseidonPermutation p = some (absDigest leaf, absDigest root) ∧
      qs poseidonPermutation p = qs poseidonPermutation leafQ ++ trace.map absState16 := by
  dsimp only
  obtain ⟨hcanon, habs⟩ :=
    pool_v1_note_commitment_toM31 view proj owner salt leaf value asset ho hs hv ha hleaf
  have hrun : run poseidonPermutation
      (noteCommitmentQ (absDigest owner) (absM31 value) (absM31 asset) (absDigest salt)) =
      absDigest leaf := by
    have he := congrArg Prod.fst (eval_noteCommitment poseidonPermutation
      (absDigest owner) (absM31 value) (absM31 asset) (absDigest salt))
    change run poseidonPermutation _ = _ at he
    rw [he, noteCommitmentP_fst]
    exact habs.symm
  obtain ⟨root, trace, hsrc, hc, _, hroot, htrace⟩ :=
    membership_in_range index siblings leaf hi hcanon hpath
  refine ⟨root, trace, hsrc, hc, ?_, ?_⟩
  · rw [inputMembership20, ite_eq_left hi, run_bind, hrun, run_map, hroot]
    rfl
  · rw [inputMembership20, ite_eq_left hi, qs_bind, hrun, qs_map, htrace]

#print axioms inputMembership20_count
#print axioms inputMembership20_out_of_range
#print axioms inputMembership20_refines

end AspisE2E.F2Night
