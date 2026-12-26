import model.Bridge.Cells

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


attribute [local irreducible] externalM fullM quadNext pairNext
theorem readBlock {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : ℕ) (hb : b < 57) (init msg : StateM)
    (hi : ∀ i < 24, cellM a (16*b) i = init i)
    (ha : ∀ i < 14, cellM a (16*b+12) i = msg i) :
    ∀ i < 24, cellM a (16*b+11) i = blockState init msg 11 i := by
  intro i hi'
  apply liftM24_injective
  rw [← cell_ordered_eq_lift D]
  exact V2.Redirect.block h b hb init msg
    (fun c hc => by rw [cell_ordered_eq_lift, hi c hc]; rfl)
    (fun c hc => by rw [xor12_mul16, cell_ordered_eq_lift, ha c hc]; rfl)
    11 le_rfl i hi'

theorem absorbed (x y z : StateM)
    (e : (fun i => if i < 14 then x i + y i else x i) = z) :
    blockState x y 11 = blockState z (fun _ => 0) 11 := by
  simp only [blockState, e, add_zero, ite_self]

theorem node_block_spec {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (hNode : node b) :
    rowDigest a (16 * b + 11) 0 =
      modelPoseidon24Ops.nodeCompress (rowDigest a (16 * b + 12) 0) (rowDigest a (16 * b) 10) := by

  let x : StateM := fun i => if i < 24 then cellM a (16*b) i else 0
  let y := cellM a (16*b+12)
  let z : StateM := fun i =>
    if hi : i < 10 then rowDigest a (16*b+12) 0 ⟨i,hi⟩
    else if hj : i < 20 then rowDigest a (16*b) 10 ⟨i-10,by omega⟩
    else if i = 23 then 0x41531005 else 0
  funext k
  change cellM a (16*b+11) (0+k.val) = blockState z (fun _ => 0) 11 k.val
  rw [Nat.zero_add, readBlock D a h b hb x y (fun _ hi => ite_eq_left hi |>.symm) (fun _ _ => rfl) _ (by omega)]
  suffices blockState x y 11 = blockState z (fun _ => 0) 11 by rw [this]
  apply absorbed
  funext i
  by_cases hi : i < 24
  · simp only [x,y,z,rowDigest,hi,↓reduceIte,Nat.zero_add]
    have hInit := initial_zero_eq D a h b hb i hi
    simp only [initial,hNode,↓reduceIte] at hInit
    have hNotFixed : ¬ fixed s b := by unfold node fixed at *; omega
    have hChunk : chunk s b = 10 := by
      unfold chunk
      simp only [hNotFixed, show ¬ (b = 26) by unfold node at hNode; omega,
        show ¬ (b = 2 ∨ b = 31 ∨ b = 28) by unfold node at hNode; omega,
        show b = 0 ∨ node b from Or.inr hNode, ↓reduceIte]
    by_cases h10 : i < 10
    · simp only [show ¬ (10 ≤ i ∧ i < 20) by omega, show ¬ (i = 23) by omega,
        ↓reduceIte, sub_zero] at hInit
      rw [cell_ordered_eq_lift] at hInit
      have h0 : cellM a (16 * b) i = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0]
      exact zero_add _
    · by_cases h20 : i < 20
      · by_cases h14 : i < 14
        · have hT := chunk_zero_tail D a h b hb i (by rw [hChunk]; omega) hi
          simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte, hT]
          rw [show 10+(i-10) = i by omega]
          exact add_zero _
        · simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
      · simp only [show ¬ (10 ≤ i ∧ i < 20) by omega, ↓reduceIte] at hInit
        rw [cell_ordered_eq_lift] at hInit
        simp only [show ¬ (i < 14) by omega, h10, h20, ↓reduceIte, ↓reduceDIte]
        by_cases h23 : i = 23
        · simp only [h23, ↓reduceIte] at hInit ⊢
          exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
        · simp only [h23, ↓reduceIte, sub_zero] at hInit ⊢
          exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)

  · simp only [x,z,hi,show ¬i < 14 by omega,show ¬i < 10 by omega,show ¬i < 20 by omega,show i ≠ 23 by omega,↓reduceIte,↓reduceDIte]

#print axioms node_block_spec
end V2Model.Bridge
