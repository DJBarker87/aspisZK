import CompilerRowPathBank26
import CompilerRowScheduleRows26
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem note_c2r_lane1_26 value asset salt out (h : note_c2r value asset salt = ok out) : out[1]! = asset := by
  unfold note_c2r at h
  have key := from_fn_indexed 8#usize note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => j = 1 → x = asset) (fun c => c = (value, asset, salt)) (value, asset, salt) out rfl ?_ h 1 (by decide)
  · exact key rfl
  · intro c i x c' hc hi hh
    subst hc
    simp only [note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
    split at hh
    · rename_i h0
      cases Result.ok_injective hh
      refine ⟨fun h1 => ?_, rfl⟩
      have : i.val = 0 := by rw [h0]; rfl
      omega
    · split at hh
      · rename_i h0 h1
        cases Result.ok_injective hh
        exact ⟨fun _ => rfl, rfl⟩
      · rename_i h0 h1'
        obtain ⟨y, hy, hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨z, hz, hh⟩ := I1.bind_returns _ _ _ hh
        have e := Result.ok_injective hh
        have e2 := (Prod.mk.inj e).2
        exact ⟨fun h1 => (h1' (UScalar.eq_of_val_eq (by rw [h1]; rfl))).elim, e2.symm⟩


theorem schunk_asset26 w p (h : Usize) (hh : h = 2#usize ∨ h = 28#usize ∨ h = 31#usize) chunk
    (hc : schunk w p h = ok chunk) : chunk[1]! = p.asset := by
  rcases hh with rfl | rfl | rfl
  all_goals
    unfold schunk at hc
    simp (config := {decide := true}) at hc
    exact note_c2r_lane1_26 _ _ _ _ hc

/-- Lane 1 of the absorb row of the note blocks 2, 28 (transfer) and 31 is the compile's asset. -/
theorem asset_abs26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) w p (h : Usize) block
    (hval : h.val = 2 ∨ h.val = 31 ∨ (h.val = 28 ∧ p.transfer = true))
    (hw : rust_writer_chain w p h = ok block) : block[193]! = p.asset := by
  have hk : node_kind h = ok false := carry_node_false12 std h (by omega)
  have hz : zero_kind p h = ok false := zero_kind_false26 std p h (fun hh => by
    rcases hval with hv | hv | hv
    · omega
    · omega
    · exact hv.2)
  unfold rust_writer_chain at hw
  simp only [hk, hz, bind_ok, Bool.false_eq_true, ↓reduceIte] at hw
  obtain ⟨pre, hpre, hw⟩ := I1.bind_returns _ _ _ hw
  obtain ⟨chunk, hchunk, hw⟩ := I1.bind_returns _ _ _ hw
  obtain ⟨len, hlen, hw⟩ := I1.bind_returns _ _ _ hw
  obtain ⟨ab, hab, hw⟩ := I1.bind_returns _ _ _ hw
  obtain ⟨rounds, hperm, hw⟩ := I1.bind_returns _ _ _ hw
  have reads := block_ends_read platform pre ab rounds block hw
  have hlen8 := sclen_eight26 h (by omega) (by omega) (by omega)
  rw [hlen] at hlen8
  have e : len = 8#usize := Result.ok_injective hlen8
  subst e
  have hs := schunk_asset26 w p h (by
    rcases hval with hv | hv | hv
    · exact Or.inl (UScalar.eq_of_val_eq (by rw [hv]; rfl))
    · exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [hv]; rfl)))
    · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [hv.1]; rfl)))) chunk hchunk
  have := (reads 1 (by omega)).2
  rw [show 192 + 1 = 193 from rfl] at this
  rw [this, sponge_absorb_read12 platform chunk 8#usize ab hab 1 (by omega) (by simp), hs]

def AssetBank26 (c : I1.Compilation) (tr : Bool) (a : U32) : Prop :=
  bankWord9 c 1 (16 * 2 + 12) = a ∧ bankWord9 c 1 (16 * 31 + 12) = a ∧
    (tr = true → bankWord9 c 1 (16 * 28 + 12) = a)

theorem asset_bank_of_storage26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1) :
    AssetBank26 c p.transfer p.asset := by
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  have bw : ∀ n, n < 57 → bankWord9 c 1 (16 * n + 12) = (pt.blocks.val[n]!)[193]! := by
    intro n hn
    rw [block_bank_word9 platform c w p pt hs hpt 1 (16 * n + 12) (by omega) (by omega)]
    have d : (16 * n + 12) / 16 = n := by omega
    have m : (16 * n + 12) % 16 = 12 := by omega
    rw [d, m]
  have wr : ∀ n, n < 57 → rust_writer_chain w p (usizen9 n) = ok pt.blocks.val[n]! := by
    intro n hn
    have := hblk (usizen9 n) (by rw [usizen9_val n (by omega)]; omega)
    rwa [usizen9_val n (by omega)] at this
  refine ⟨?_, ?_, fun htr => ?_⟩
  · rw [bw 2 (by omega)]
    exact asset_abs26 std platform w p (usizen9 2) _ (Or.inl (usizen9_val 2 (by omega))) (wr 2 (by omega))
  · rw [bw 31 (by omega)]
    exact asset_abs26 std platform w p (usizen9 31) _ (Or.inr (Or.inl (usizen9_val 31 (by omega)))) (wr 31 (by omega))
  · rw [bw 28 (by omega)]
    exact asset_abs26 std platform w p (usizen9 28) _ (Or.inr (Or.inr ⟨usizen9_val 28 (by omega), htr⟩)) (wr 28 (by omega))

#print axioms asset_bank_of_storage26
end I2
