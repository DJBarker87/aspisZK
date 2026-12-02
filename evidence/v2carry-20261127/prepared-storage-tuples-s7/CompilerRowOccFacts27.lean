import CompilerRowOccTwo27
import CompilerRowOccLanes27
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The compiler's occupancy rows 1017 (input) and 1018 (output) satisfy the pair-leaf checks, as Nat residues. -/
def OccBank27 (c : I1.Compilation) (tr : Bool) : Prop :=
  OccRow27 (fun j => (I2.bankWord9 c j 1017).val) ∧
  ((I2.bankWord9 c 10 1017).val = 0 ∨ (I2.bankWord9 c 0 1017).val = 1) ∧
  OccRow27 (fun j => (I2.bankWord9 c j 1018).val) ∧
  (I2.bankWord9 c 0 1018).val = (if tr then 1 else 0)

open aspis_statement.pool_v1 in
theorem occ_bank27 (platform : I1.PlatformWord64) (c : I1.Compilation) (w : pair_forest_copy_builder.RW)
    (p : pair_forest_copy_builder.RP) (tr : Bool)
    (hs : I2.NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (leaf : pair_tree_profile.PoolV1PairLeafWitnessV1)
    (hv : pair_tree_profile.PoolV1PairLeafWitnessV1.validate leaf = ok (core.result.Result.Ok ()))
    (hocc : w.pair_occupied = leaf.second_occupied) (hinv : w.pair_inverse = leaf.second_occupancy_inverse)
    (hsec : w.pair_second = leaf.second_commitment)
    (hsel : (w.bits[0]!).val = 0 ∨ leaf.second_occupied.val = 1) (htr : tr = p.transfer)
    (htwo : p.transfer = true → ∃ ch, pair_forest_copy_builder.change_dr w p = ok ch ∧
      (∀ k, k < 8 → (ch[k]!).val < 2147483647) ∧ (ch[7]!).val ≠ 0) :
    OccBank27 c tr := by
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨output, ho, i0, i1, i2, i10, o0, o1, o2⟩ := I2.occ_bank_words27 platform c w p pt hs hpt
  obtain ⟨lo, li, lc, lb, lm, l1, l2, l3⟩ := I2.validate_facts27 platform leaf hv
  have ci0 : (I2.bankWord9 c 0 1017).val = leaf.second_occupied.val := by rw [i0, hocc]
  have ci1 : (I2.bankWord9 c 1 1017).val = leaf.second_occupancy_inverse.val := by rw [i1, hinv]
  have ci2 : ∀ k, k < 8 → (I2.bankWord9 c (2 + k) 1017).val = (leaf.second_commitment[k]!).val := by
    intro k hk; rw [i2 k hk, hsec]
  have c7 : (I2.bankWord9 c 9 1017).val = (leaf.second_commitment[7]!).val := ci2 7 (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
    · show (I2.bankWord9 c 0 1017).val < _; rw [ci0]; exact lo
    · show (I2.bankWord9 c 1 1017).val < _; rw [ci1]; exact li
    · show (I2.bankWord9 c j 1017).val < _
      have := ci2 (j - 2) (by omega)
      rw [show 2 + (j - 2) = j by omega] at this
      rw [this]; exact lc _ (by omega)
  · show (I2.bankWord9 c 0 1017).val = 0 ∨ (I2.bankWord9 c 0 1017).val = 1
    rw [ci0]; exact lb
  · show (I2.bankWord9 c 9 1017).val * (I2.bankWord9 c 1 1017).val % 2147483647 = (I2.bankWord9 c 0 1017).val
    rw [c7, ci1, ci0]; exact lm
  · intro h0
    show (I2.bankWord9 c 1 1017).val = 0
    rw [ci1]; exact l1 (by rw [← ci0]; exact h0)
  · intro h0 k hk
    show (I2.bankWord9 c (2 + k) 1017).val = 0
    rw [ci2 k hk]; exact l2 (by rw [← ci0]; exact h0) k hk
  · show (I2.bankWord9 c 10 1017).val = 0 ∨ (I2.bankWord9 c 0 1017).val = 1
    rw [i10, ci0]; exact hsel
  · obtain ⟨hot, hof⟩ := I2.out_rec_facts27 w p output ho
    cases hp : p.transfer
    · obtain ⟨e0, e1, e2⟩ := hof hp
      have b0 : (I2.bankWord9 c 0 1018).val = 0 := by rw [o0, e0]; rfl
      have b1 : (I2.bankWord9 c 1 1018).val = 0 := by rw [o1, e1]; rfl
      have b2 : ∀ k, k < 8 → (I2.bankWord9 c (2 + k) 1018).val = 0 := by
        intro k hk; rw [o2 k hk, e2 k hk]; rfl
      refine ⟨⟨?_, Or.inl b0, ?_, fun _ => b1, fun _ k hk => b2 k hk⟩, ?_⟩
      · intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
        · show (I2.bankWord9 c 0 1018).val < _; rw [b0]; omega
        · show (I2.bankWord9 c 1 1018).val < _; rw [b1]; omega
        · show (I2.bankWord9 c j 1018).val < _
          have := b2 (j - 2) (by omega)
          rw [show 2 + (j - 2) = j by omega] at this
          rw [this]; omega
      · show (I2.bankWord9 c 9 1018).val * (I2.bankWord9 c 1 1018).val % 2147483647 = (I2.bankWord9 c 0 1018).val
        rw [b1, b0]; simp
      · rw [htr, hp]; simpa using b0
    · obtain ⟨ch, hch, e0, ec, hinvr⟩ := hot hp
      obtain ⟨ch', hch', hcan, hnz⟩ := htwo hp
      have echch : ch' = ch := Result.ok_injective (hch'.symm.trans hch)
      subst echch
      have invs := I2.invr_spec27 (ch'[7]!) output.inverse (hcan 7 (by omega)) hnz hinvr
      have b0 : (I2.bankWord9 c 0 1018).val = 1 := by rw [o0, e0]; rfl
      have b1 : (I2.bankWord9 c 1 1018).val = output.inverse.val := by rw [o1]
      have b2 : ∀ k, k < 8 → (I2.bankWord9 c (2 + k) 1018).val = (ch'[k]!).val := by
        intro k hk; rw [o2 k hk, ec]
      refine ⟨⟨?_, Or.inr b0, ?_, fun h => absurd (b0.symm.trans h) (by decide), fun h => absurd (b0.symm.trans h) (by decide)⟩, ?_⟩
      · intro j hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
        · show (I2.bankWord9 c 0 1018).val < _; rw [b0]; omega
        · show (I2.bankWord9 c 1 1018).val < _; rw [b1]; exact invs.1
        · show (I2.bankWord9 c j 1018).val < _
          have := b2 (j - 2) (by omega)
          rw [show 2 + (j - 2) = j by omega] at this
          rw [this]; exact hcan _ (by omega)
      · show (I2.bankWord9 c 9 1018).val * (I2.bankWord9 c 1 1018).val % 2147483647 = (I2.bankWord9 c 0 1018).val
        rw [b1, b0, show (I2.bankWord9 c 9 1018).val = (ch'[7]!).val from b2 7 (by omega)]
        exact invs.2
      · rw [htr, hp]; simpa using b0

#print axioms occ_bank27
end I3
