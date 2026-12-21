import model.Bridge.Blocks

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000



theorem block0_ownerKey {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) :
    rowDigest a 11 0 = modelPoseidon24Ops.ownerKey (rowDigest a 12 0) := by
  funext k
  let init : StateM := fun i => if i = 14 then 0x41530001 else if i = 15 then 10 else 0
  let msg : StateM := fun i => if hi : i < 10 then rowDigest a 12 0 ⟨i,hi⟩ else 0
  unfold rowDigest
  rw [Nat.zero_add]
  refine readBlock D a h 0 (by decide) init msg ?_ ?_ k.val (by omega)
  · intro i hi
    have hz := initial_zero_eq D a h 0 (by decide) i hi
    simp [initial,node,cell_ordered_eq_lift] at hz
    apply liftM24_injective
    rw [Nat.mul_zero, sub_eq_zero.mp hz]
    unfold init liftM24
    split_ifs <;> first | exact (map_ofNat liftM24Hom _).symm | exact (map_zero liftM24Hom).symm
  · intro i hi
    by_cases lt : i < 10
    · simp [msg,lt,rowDigest]
    · rw [show msg i = 0 by simp [msg,lt]]
      exact chunk_zero_tail D a h 0 (by decide) i (by simp [chunk,fixed]; omega) (by omega)

theorem note_pair_spec {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hbNote : note s b)
    (hChain : rowState a (16 * (b + 1)) = rowState a (16 * b + 11)) :
    let owner : Digest24 := rowDigest a (16 * b + 12) 0
    let salt : Digest24 := fun i =>
      if i.val < 4 then cellM a (16 * b + 12) (10 + i.val)
      else cellM a (16 * (b + 1) + 12) (i.val - 4)
    let valM : M24 := cellM a (16 * (b + 1) + 12) 6
    let assetM : M24 := cellM a (16 * (b + 1) + 12) 7
    rowDigest a (16 * (b + 1) + 11) 0 =
      modelPoseidon24Ops.noteCommitment owner valM assetM salt := by
  intro owner salt valM assetM
  have hbCases : b = 1 ∨ b = 30 ∨ (s.transfer = true ∧ b = 27) := hbNote
  have hbLt : b < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  have hb1Lt : b + 1 < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  let init : StateM := fun i =>
      if i = 14 then (0x41530003 : M) else if i = 15 then (22 : M) else 0
  let b1 : StateM := fun i =>
      if hi : i < 10 then owner ⟨i, hi⟩
      else if hi2 : i < 14 then salt ⟨i - 10, by omega⟩
      else 0
  let mid := blockState init b1 11
  let b2 : StateM := fun i =>
      if hi : i < 6 then salt ⟨i + 4, by omega⟩
      else if i = 6 then valM
      else if i = 7 then assetM
      else 0

  have h1 : ∀ i < 24, cellM a (16*b+11) i = mid i := by
    refine readBlock D a h b hbLt init b1 ?_ ?_
    · intro i hi
      have hInit := initial_zero_eq D a h b hbLt i hi
      unfold initial at hInit
      have hNotNode : ¬ node b := by unfold node; rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      have hNotFixed : ¬ fixed s b := by
        unfold fixed
        rcases hbCases with rfl | rfl | ⟨ht, rfl⟩
        · simp
        · simp
        · simp [ht]
      have hNe0 : b ≠ 0 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      have hNe25 : b ≠ 25 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      simp only [hNotNode, hNotFixed, hbNote, hNe0, hNe25, ↓reduceIte, or_true, true_or, false_or] at hInit
      rw [cell_ordered_eq_lift] at hInit

      apply liftM24_injective
      rw [sub_eq_zero.mp hInit]
      unfold init liftM24
      split_ifs <;> first | exact (map_ofNat liftM24Hom _).symm | exact (map_zero liftM24Hom).symm
    · intro i hi
      by_cases lt : i < 10
      · simp [b1,lt,owner,rowDigest]
      · simp [b1,lt,hi,salt,show i-10 < 4 by omega,show 10+(i-10) = i by omega]
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  refine readBlock D a h (b+1) hb1Lt mid b2 ?_ ?_ k.val (by omega)
  · intro i hi
    exact (congrFun hChain ⟨i,hi⟩).trans (h1 i hi)
  · intro i hi
    by_cases lt : i < 6
    · simp [b2,lt,salt]
    · by_cases h6 : i = 6
      · subst i; rfl
      by_cases h7 : i = 7
      · subst i; rfl
      simp only [b2,lt,h6,h7,↓reduceIte,↓reduceDIte]
      exact chunk_zero_tail D a h (b+1) hb1Lt i (by
        rcases hbCases with rfl | rfl | ⟨ht,rfl⟩ <;> simp [chunk,fixed, *] <;> omega) (by omega)

#print axioms note_pair_spec
#print axioms block0_ownerKey
end V2Model.Bridge
