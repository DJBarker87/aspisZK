import CompilerRowWalkFrontierCell28
import I3EmptyRootMap
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem table_canon28 (m k : Nat) (hm : m < 21) (hk : k < 8) : CanonM31 ((I3.publicEmptyTable[m]!)[k]!) := by
  have h1 := I3.list_get_preserves (fun r : Array aspis_core.field.M31 8#usize => ∀ q ∈ r.val, CanonM31 q)
    I3.publicEmptyTable.val I3.public_empty_words_canonical m
    (by rw [I3.publicEmptyTable.property]; simpa using hm)
  have h2 := I3.list_get_preserves CanonM31 _ h1 k
    (by rw [(I3.publicEmptyTable.val[m]!).property]; simpa using hk)
  simpa only [Array.getElem!_Nat_eq] using h2

theorem tweak_const28 : aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = 1095962629#u32 := by
  simp [aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]

/-- The empty-side walk cell at one level: with the append bit clear, the sibling is the `empty` word and the ordered
pair puts it on the right.  The compile's cells at row 16(34+m), lanes 8..15, are that right child with the node tweak
added to the last lane.  `hE` is the table identification (the source-refinement item of the empty roots). -/
theorem walk_empty_cell28 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1) (hpt : parts w p = ok pt)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (hN : p.next_pair_index = snapshot.next_pair_index)
    (hE : ∀ j, j < 20 → p.empty[j]! = I3.publicEmptyTable[j]!) (m : Nat) (hm : m < 20)
    (hclr : U64.wrapping_shr snapshot.next_pair_index (I3.digestShiftWord m) &&& 1#u64 = 0#u64) :
    I3.BankDigest27 c ((34 + m) * 16) 8 (I3.publicEmptyTable[m]!) true := by
  obtain ⟨cur, sib, bit, left, right, hcur, hsib, hbit, hord, _, hr, t, ht, h15⟩ :=
    append_node_read28 std platform c w p pt hs hpt m hm
  have lv : (I3.digestShiftWord m).val = m := I3.digest_shift_word m (by omega)
  have hb : app_bit_r p (I3.digestShiftWord m) = ok false := by
    unfold app_bit_r
    simp only [lift, bind_ok]
    rw [hN, hclr]
    rfl
  have bf : bit = false := Result.ok_injective (hbit.symm.trans hb)
  subst bf
  unfold app_sib_r at hsib
  rw [hb] at hsib
  simp only [bind_ok, lift, Bool.false_eq_true, ite_false] at hsib
  have cv := append_cast_val12 platform (I3.digestShiftWord m) (by omega)
  have e := index_read _ _ _ hsib
  unfold ordered_r at hord
  simp only [Bool.false_eq_true, ite_false] at hord
  have pair := Result.ok_injective hord
  have er : right = sib := (congrArg Prod.snd pair).symm
  have hright : right = I3.publicEmptyTable[m]! := by rw [er, e, cv, lv, hE m hm]
  intro k hk
  unfold I3.digestExpectedField
  by_cases h7 : k = 7
  · subst h7
    have hc : CanonM31 (right[7]!) := by rw [hright]; exact table_canon28 m 7 (by omega) (by omega)
    have hcT : CanonM31 (1095962629#u32) := by unfold CanonM31; decide
    obtain ⟨z, hz, _, ez⟩ := m31_add_refines _ _ hc hcT
    have hadd : aspis_core.field.M31.add right[7]! 1095962629#u32 = ok t := by
      simpa only [aspis_r0_block_writer_copies.m31_add, aspis_r0_block_writer_copies.TWEAK, aspis_r0_block_writer_copies.P,
        aspis_core.field.M31.add, aspis_core.field.P, lift, bind_ok] using ht
    have et : z = t := Result.ok_injective (hz.symm.trans hadd)
    subst et
    have e15 : bankWord9 c (8 + 7) ((34 + m) * 16) = z := h15
    rw [e15, ez, tweak_const28, hright]
    simp
  · have hk7 : k < 7 := by omega
    have : ¬ (k + 1 = 8) := by omega
    simp only [this, and_false, ite_false]
    rw [hr k hk7, hright]

#print axioms table_canon28
#print axioms walk_empty_cell28
end I2
