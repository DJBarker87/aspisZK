import PlatformWord
import G37WalletLinkNamed
import PartsRead
import AspisTraceLinkCompile
import AspisHonestDigestBindingsG
import AspisHonestDigestBindingsT
import CpTracePoseidon

/-!
# CpTrace (2a) Part 2: Forward Extraction, Path Rows (912..1007), and Aux/Value/Occupancy Rows (1008..1023)

1. `compile_forest_extract`: forward extraction from `compile_forest_from_copies ... = ok (.Ok c)`
   to `CopyRecords.new = ok cr`, `parts cr.w cr.p = ok pt`, and the exact cell formula
   `((c.semantic_c1.c1.val[c_idx]!).val[r]!).val = compiledCellVal pt c_idx r`.
2. `path_arrays_abs`: links emitted `path_arrays w p = ok (cur, left, right)` to
   `HonestMembershipTrace.current` / `left` / `right` (with canonicality of `left`, `right`).
3. `path_rows_eq_model`: proves cell-for-cell equality on all 96 path rows `912..1007` × 16 cols.
4. `inv_r_abs_eq`: proves `((inv_r x).val : M31Exact) = ((x.val : M31Exact))⁻¹` via Fermat's little theorem.
5. `aux_rows_eq_innerG` / `aux_rows_eq_innerT`: proves cell-for-cell equality on all 16 value /
   occupancy / fee-conservation rows `1008..1023` × 16 cols for both withdrawal and transfer.

32-bit compliant: no `System.Platform.numBits = 64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpTrace

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisRefine.G37
open AspisRefine.TraceLink
open R0P

attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.poseidonPermutation R0P.poseidonTransition R0P.nodeCompress

private theorem arr_get_val' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Nat) :
    a.val[i]! = a[i]! := (Array.getElem!_Nat_eq a i).symm

/-- Extract `CopyRecords`, `Parts`, and exact `compiledCellVal` from any successful
`compile_forest_from_copies` return (both transfer and withdrawal). -/
theorem compile_forest_extract
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (rec : Option PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Array aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_forest_from_copies input out_value rec chg pub lane_anchor snapshot = ok (.Ok c)) :
    ∃ (cr : CopyRecords) (pt : Parts),
      CopyRecords.new input out_value rec chg snapshot pub.asset = ok cr ∧
      parts cr.w cr.p = ok pt ∧
      pt.blocks.val.length = 57 ∧
      (∀ c_idx < 16,
        (c.semantic_c1.c1.val[c_idx]!).val.length = 1024 ∧
        ∀ r < 1024, ((c.semantic_c1.c1.val[c_idx]!).val[r]!).val = compiledCellVal pt c_idx r) := by
  have hbanks_extract : ∀ (cr : CopyRecords) (banks : CopyBanks)
      (hcb : CopyRecords.banks cr = ok (some banks))
      (hc_mg : aspis_statement.pool_v1.fee_conservation.write_partial_bits banks.merged 1008#usize = ok c.semantic_c1.c1),
      ∃ pt : Parts,
        parts cr.w cr.p = ok pt ∧
        pt.blocks.val.length = 57 ∧
        (∀ c_idx < 16,
          (c.semantic_c1.c1.val[c_idx]!).val.length = 1024 ∧
          ∀ r < 1024, ((c.semantic_c1.c1.val[c_idx]!).val[r]!).val = compiledCellVal pt c_idx r) := by
    intro cr banks hcb hc_mg
    have hcb' := hcb
    unfold CopyRecords.banks at hcb'
    obtain ⟨⟨valid, s, l, m⟩, hmb, hcb'⟩ := I1.bind_returns _ _ _ hcb'
    unfold merged_banks at hmb
    obtain ⟨pt, hparts, _⟩ := I1.bind_returns _ _ _ hmb
    have hpt_len : pt.blocks.val.length = 57 := (I2.parts_read platformWord_holds cr.w cr.p pt hparts).1
    obtain ⟨cb', hcb'_ok, hcb'_spec⟩ := copy_records_banks_of_parts cr pt hparts hpt_len
    have hbeq : banks = cb' := Option.some.inj (Result.ok_injective (hcb.symm.trans hcb'_ok))
    subst hbeq
    have hmg_len : ∀ c_idx < 16, 1008 + 11 ≤ (banks.merged.val[c_idx]!).val.length := fun c_idx hc => by
      rw [(hcb'_spec c_idx hc).2.2.1]; omega
    obtain ⟨mg', hmg', hmg'_len, hmg'_spec⟩ :=
      write_partial_bits_spec banks.merged 1008#usize (by simp) hmg_len
    have hmeq : c.semantic_c1.c1 = mg' := Result.ok_injective (hc_mg.symm.trans hmg')
    refine ⟨pt, hparts, hpt_len, fun c_idx hc => ?_⟩
    rw [hmeq]
    refine ⟨by rw [hmg'_len c_idx hc, (hcb'_spec c_idx hc).2.2.1], fun r hr => ?_⟩
    rw [hmg'_spec c_idx hc r]
    unfold compiledCellVal
    have h1008 : (1008#usize : Usize).val = 1008 := by simp
    have h2 : (banks.merged.val[2]!).val[1008 + 6]! = copyCellSpec pt 2 1014 :=
      ((hcb'_spec 2 (by omega)).2.2.2 1014 (by omega)).2.2
    have hcr : (banks.merged.val[c_idx]!).val[r]! = copyCellSpec pt c_idx r :=
      ((hcb'_spec c_idx hc).2.2.2 r hr).2.2
    rw [h1008]
    cases feeBitOf 1008 r c_idx with
    | none => dsimp only; rw [hcr]
    | some t => dsimp only; rw [h2]
  unfold compile_forest_from_copies at h
  obtain ⟨cr, hnew, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h; cases b; swap; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, _, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  cases hrec_pub : pub.recipient_commitment with
  | none =>
    rw [hrec_pub] at h
    obtain ⟨b5, _, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
    obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r3 with v2 | e2
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with afterstate | e4
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b7, _, h⟩ := I1.bind_returns _ _ _ h; cases b7; swap; · cases Result.ok_injective h
    obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
    cases o with
    | none => cases Result.ok_injective h
    | some banks =>
      obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
      rcases r5 with ⟨⟩ | e5
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨row_start, hrow_start, h⟩ := I1.bind_returns _ _ _ h
      have hrs : row_start = 1008#usize := Result.ok_injective (hrow_start.symm.trans value_aux_row_start_ok)
      subst hrs
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨mg', hmg', h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
      have hsc : c.semantic_c1.c1 = mg' := by rw [← hc_eq]
      rw [← hsc] at hmg'
      obtain ⟨pt, hparts, hlen, hcells⟩ := hbanks_extract cr banks ho hmg'
      exact ⟨cr, pt, hnew, hparts, hlen, hcells⟩
  | some expected =>
    rw [hrec_pub] at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b5, _, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
    obtain ⟨b6, _, h⟩ := I1.bind_returns _ _ _ h; cases b6; swap; · cases Result.ok_injective h
    obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r3 with v2 | e2
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with afterstate | e4
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b7, _, h⟩ := I1.bind_returns _ _ _ h; cases b7; swap; · cases Result.ok_injective h
    obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
    cases o with
    | none => cases Result.ok_injective h
    | some banks =>
      obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
      rcases r5 with ⟨⟩ | e5
      swap
      · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨row_start, hrow_start, h⟩ := I1.bind_returns _ _ _ h
      have hrs : row_start = 1008#usize := Result.ok_injective (hrow_start.symm.trans value_aux_row_start_ok)
      subst hrs
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨mg', hmg', h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
      have hsc : c.semantic_c1.c1 = mg' := by rw [← hc_eq]
      rw [← hsc] at hmg'
      obtain ⟨pt, hparts, hlen, hcells⟩ := hbanks_extract cr banks ho hmg'
      exact ⟨cr, pt, hnew, hparts, hlen, hcells⟩

/-- Abstraction of `path_arrays w p = ok (cur, left, right)` at every level `l : Fin 24`. -/
theorem path_arrays_abs
    (w : RW) (p : RP) (cur left right : Array (Array U32 8#usize) 24#usize)
    (hpa : path_arrays w p = ok (cur, left, right))
    (leaf : Array U32 8#usize) (hleaf : input_leaf_r w p = ok leaf)
    (hsib_lt : ∀ j < 24, ∀ i < 8, ((w.sibs[j]!)[i]!).val < 2147483647) :
    ∀ l : Fin 24,
      (∀ i < 8, ((cur.val[l.val]!).val[i]!).val < 2147483647) ∧
      (∀ i < 8, ((left.val[l.val]!).val[i]!).val < 2147483647) ∧
      (∀ i < 8, ((right.val[l.val]!).val[i]!).val < 2147483647) ∧
      absDigestPA (cur.val[l.val]!) =
        AspisRefine.HonestMembershipTrace.current (absDigestPA leaf) (pathOfRW w) l ∧
      absDigestPA (left.val[l.val]!) =
        (if (pathOfRW w l).1 then (pathOfRW w l).2
         else AspisRefine.HonestMembershipTrace.current (absDigestPA leaf) (pathOfRW w) l) ∧
      absDigestPA (right.val[l.val]!) =
        (if (pathOfRW w l).1 then AspisRefine.HonestMembershipTrace.current (absDigestPA leaf) (pathOfRW w) l
         else (pathOfRW w l).2) := by
  have hleaf_lt : (leaf[7]!).val < I2.pM25 := (note_digest_r_input_abs w p leaf hleaf).1 7 (by omega)
  have hsib7 : ∀ j < 24, ((w.sibs[j]!)[7]!).val < I2.pM25 := fun j hj => hsib_lt j hj 7 (by omega)
  have hpa_unfold := hpa
  unfold path_arrays at hpa_unfold
  obtain ⟨cur', hcur', hpa_unfold⟩ := I1.bind_returns _ _ _ hpa_unfold
  obtain ⟨lr, hlr, hpa_unfold⟩ := I1.bind_returns _ _ _ hpa_unfold
  obtain ⟨left', hleft', hpa_unfold⟩ := I1.bind_returns _ _ _ hpa_unfold
  obtain ⟨right', hright', hpa_unfold⟩ := I1.bind_returns _ _ _ hpa_unfold
  cases Result.ok_injective hpa_unfold
  intro l
  have hl_bound : l.val < 2 ^ UScalarTy.Usize.numBits := by
    have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
    rw [UScalar.size_def] at hsz; omega
  set lu : Usize := Usize.ofNatCore l.val hl_bound
  have hlu_val : lu.val = l.val := rfl
  have hcur_eq := I2.path_arrays_current_read w p cur left right hpa lu (by rw [hlu_val]; exact l.isLt)
  rw [hlu_val] at hcur_eq
  have hcur_abs := tree_cur_r_abs w p leaf hleaf hleaf_lt hsib7 l.val lu hlu_val (by omega) (cur[l.val]!) hcur_eq
  obtain ⟨sib, bit, hsib_idx, hbit, hord⟩ := I2.path_pair_read cur w lr hlr lu (by rw [hlu_val]; exact l.isLt)
  rw [hlu_val] at hord
  have hsib_eq : sib = w.sibs[l.val]! := by
    have := I2.index_read _ _ _ hsib_idx; rwa [hlu_val] at this
  subst hsib_eq
  have hbit_eq : bit = (w.bits[l.val]! != 0#u32) := by
    unfold bit_b at hbit
    obtain ⟨bw, hbw, hbit⟩ := I1.bind_returns _ _ _ hbit
    have hbw_eq : bw = w.bits[l.val]! := by
      have := I2.index_read _ _ _ hbw; rwa [hlu_val] at this
    subst hbw_eq
    exact (Result.ok_injective hbit).symm
  subst hbit_eq
  have hlr_eq : lr[l.val]! = (left[l.val]!, right[l.val]!) := by
    rw [I2.path_left_read lr left hleft' l.val l.isLt, I2.path_right_read lr right hright' l.val l.isLt]
  rw [hlr_eq] at hord
  unfold ordered_r at hord
  have hlr_cases : left[l.val]! = (if (w.bits[l.val]! != 0#u32) then w.sibs[l.val]! else cur[l.val]!) ∧
      right[l.val]! = (if (w.bits[l.val]! != 0#u32) then cur[l.val]! else w.sibs[l.val]!) := by
    cases hb : (w.bits[l.val]! != 0#u32)
    · rw [hb, if_neg (by decide)] at hord
      have heq := Result.ok_injective hord
      exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    · rw [hb, if_pos rfl] at hord
      have heq := Result.ok_injective hord
      exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
  have hcur_lt : ∀ i < 8, ((cur.val[l.val]!).val[i]!).val < 2147483647 := fun i hi => by
    rw [arr_get_val' cur l.val, arr_get_val' (cur[l.val]!) i]; exact hcur_abs.1 i hi
  have hsib_lt_l : ∀ i < 8, ((w.sibs[l.val]!).val[i]!).val < 2147483647 := fun i hi => by
    rw [arr_get_val' (w.sibs[l.val]!) i]; exact hsib_lt l.val l.isLt i hi
  refine ⟨hcur_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [arr_get_val' left l.val, hlr_cases.1]
    split_ifs
    · exact hsib_lt_l i hi
    · rw [← arr_get_val' cur l.val]; exact hcur_lt i hi
  · intro i hi
    rw [arr_get_val' right l.val, hlr_cases.2]
    split_ifs
    · rw [← arr_get_val' cur l.val]; exact hcur_lt i hi
    · exact hsib_lt_l i hi
  · rw [arr_get_val' cur l.val]; exact hcur_abs.2
  · rw [arr_get_val' left l.val, hlr_cases.1]
    unfold pathOfRW
    cases hb : (w.bits[l.val]! != 0#u32)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcur_abs.2
    · simp only [↓reduceIte]
  · rw [arr_get_val' right l.val, hlr_cases.2]
    unfold pathOfRW
    cases hb : (w.bits[l.val]! != 0#u32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; exact hcur_abs.2

/-- Path rows `912 ≤ b.val < 1008` cell-for-cell equality: `compiledCellVal pt c.val b.val`
equals `HonestPathTrace.fill (fun _ _ => 0) cur path (c.castAdd 13) b`. -/
theorem path_rows_eq_model
    (w : RW) (p : RP) (pt : Parts) (hparts : parts w p = ok pt)
    (leaf : Array U32 8#usize) (hleaf : input_leaf_r w p = ok leaf)
    (hbits01 : ∀ j < 24, w.bits[j]! = 0#u32 ∨ w.bits[j]! = 1#u32)
    (hsib_lt : ∀ j < 24, ∀ i < 8, ((w.sibs[j]!)[i]!).val < 2147483647)
    (c : Fin 16) (b : Fin 1024) (hlo : 912 ≤ b.val) (hhi : b.val < 1008) :
    ((compiledCellVal pt c.val b.val : Nat) : M31Exact) =
      AspisRefine.HonestPathTrace.fill (fun _ _ => 0)
        (AspisRefine.HonestMembershipTrace.current (absDigestPA leaf) (pathOfRW w))
        (pathOfRW w) (c.castAdd 13) b := by
  obtain ⟨_, _, cur, left, right, hpa, hwp⟩ := I2.parts_read platformWord_holds w p pt hparts
  obtain ⟨pb, hpb, hpb_spec⟩ := path_block_spec w.bits cur left right
  have hpeq : pt.path = pb := Result.ok_injective (hwp.symm.trans hpb)
  have hno_fee : feeBitOf 1008 b.val c.val = none := by
    unfold feeBitOf; split_ifs <;> first | rfl | omega
  unfold compiledCellVal copyCellSpec
  rw [hno_fee]
  dsimp only
  rw [if_pos c.isLt, if_neg (by omega : ¬ b.val < 912), if_pos hhi, hpeq,
    hpb_spec ((b.val - 912) * 16 + c.val)]
  set k := (b.val - 912) * 16 + c.val
  have hk_lt : k < 1536 := by omega
  have hdiv16 : k / 16 = b.val - 912 := by omega
  have hmod16 : k % 16 = c.val := by omega
  have hlv_eq : lvl k = (AspisRefine.HonestPathTrace.level b).val := by
    unfold lvl AspisRefine.HonestPathTrace.level
    dsimp only
    omega
  have hlv_lt : lvl k < 24 := by rw [hlv_eq]; exact (AspisRefine.HonestPathTrace.level b).isLt
  have hlv_fin : (⟨lvl k, hlv_lt⟩ : Fin 24) = AspisRefine.HonestPathTrace.level b := Fin.ext hlv_eq
  have hpa_abs := path_arrays_abs w p cur left right hpa leaf hleaf hsib_lt ⟨lvl k, hlv_lt⟩
  have hsup : 57 ≤ b.val / 16 ∧ b.val / 16 < 63 := by omega
  unfold AspisRefine.HonestPathTrace.fill
  simp only [Fin.val_castAdd]
  rw [if_pos hsup]
  have hmod4 : k / 16 % 16 % 4 = b.val % 4 := by omega
  have hbm4 : b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3 := by omega
  rcases hbm4 with h0 | h1 | h2 | h3
  · have hnotwin : ¬ InWin k := by unfold InWin; omega
    rw [if_neg hnotwin, if_neg (by omega : b.val % 4 ≠ 1), if_neg (by omega : b.val % 4 ≠ 2)]; rfl
  · have hwin : InWin k := by unfold InWin; omega
    have hpb_eq : pbase (lvl k) = (b.val - 912) * 16 := by unfold pbase lvl; omega
    rw [if_pos hwin, if_pos h1]
    unfold PV
    rw [hpb_eq]
    by_cases hc0 : c.val = 0
    · rw [if_pos (by omega : k = (b.val - 912) * 16), if_pos hc0]
      rw [arr_get_val' w.bits (lvl k)]
      unfold pathOfRW
      rw [← hlv_fin]
      rcases hbits01 (lvl k) hlv_lt with hbz | hb1
      · rw [hbz]; rfl
      · rw [hb1]; rfl
    · rw [if_neg (by omega : k ≠ (b.val - 912) * 16), if_neg hc0]
      by_cases hc8 : c.val ≤ 8
      · have hrange : (b.val - 912) * 16 + 1 ≤ k ∧ k < (b.val - 912) * 16 + 9 := by omega
        rw [if_pos hrange, dif_pos hc8]
        have hidx : k - (b.val - 912) * 16 - 1 = c.val - 1 := by omega
        rw [hidx]
        have hcur_eq := congrFun hpa_abs.2.2.2.1 ⟨c.val - 1, by omega⟩
        unfold absDigestPA absM31PA at hcur_eq
        rw [arr_get_val' (cur.val[lvl k]!) (c.val - 1), hcur_eq, hlv_fin]
        rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_neg hc8]; rfl
  · have hwin : InWin k := by unfold InWin; omega
    have hpb_eq : pbase (lvl k) = (b.val - 913) * 16 := by unfold pbase lvl; omega
    rw [if_pos hwin, if_neg (by omega : b.val % 4 ≠ 1), if_pos h2, dif_pos c.isLt]
    unfold PV
    rw [hpb_eq]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hc8 : c.val < 8
    · have hrange : (b.val - 913) * 16 + 16 ≤ k ∧ k < (b.val - 913) * 16 + 24 := by omega
      rw [if_pos hrange, dif_pos hc8]
      have hidx : k - (b.val - 913) * 16 - 16 = c.val := by omega
      rw [hidx]
      have hleft_eq := congrFun hpa_abs.2.2.2.2.1 ⟨c.val, hc8⟩
      unfold absDigestPA absM31PA at hleft_eq
      rw [arr_get_val' (left.val[lvl k]!) c.val, hleft_eq, hlv_fin]
      cases (pathOfRW w (AspisRefine.HonestPathTrace.level b)).1 <;> rfl
    · have hrange : (b.val - 913) * 16 + 24 ≤ k ∧ k < (b.val - 913) * 16 + 32 := by omega
      rw [if_neg (by omega), if_pos hrange, dif_neg hc8]
      have hidx : k - (b.val - 913) * 16 - 24 = c.val - 8 := by omega
      rw [hidx]
      have hright_eq := congrFun hpa_abs.2.2.2.2.2 ⟨c.val - 8, by omega⟩
      unfold absDigestPA absM31PA at hright_eq
      rw [arr_get_val' (right.val[lvl k]!) (c.val - 8), hright_eq, hlv_fin]
      cases (pathOfRW w (AspisRefine.HonestPathTrace.level b)).1 <;> rfl
  · have hnotwin : ¬ InWin k := by unfold InWin; omega
    rw [if_neg hnotwin, if_neg (by omega : b.val % 4 ≠ 1), if_neg (by omega : b.val % 4 ≠ 2)]; rfl

/-- Fermat inversion in `M31Exact` (`ZMod 2147483647`): emitted `inv_r x` equals `((x.val : M31Exact))⁻¹`
for EVERY `x : U32` (including `x = 0` since `0^(p-2) = 0 = 0⁻¹`). -/
theorem inv_r_abs_eq (x out : U32) (h : inv_r x = ok out) :
    absM31PA out = (absM31PA x)⁻¹ := by
  obtain ⟨out', hout', hval⟩ := inv_r_spec x
  have heq : out = out' := Result.ok_injective (h.symm.trans hout')
  subst heq
  unfold absM31PA
  rw [hval, I3.natcast_mod25 charP25_M31Exact, Nat.cast_pow]
  set a : M31Exact := (x.val : M31Exact)
  by_cases ha : a = 0
  · rw [ha, zero_pow (by decide : 2147483645 ≠ 0), inv_zero]
  · have hfermat : a ^ (2147483647 - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hmul : a ^ 2147483645 * a = 1 := by
      rw [← pow_succ]; exact hfermat
    exact eq_inv_of_mul_eq_one_left hmul

/-- Helper: `m31_sub` on `y ≤ x < 2147483647` equals `x - y`. -/
private theorem m31_sub_exact (x y p : U32) (hx : x.val < 2147483647) (hxy : y.val ≤ x.val)
    (h : aspis_r0_writer_copies.m31_sub x y = ok p) :
    p.val = x.val - y.val := by
  obtain ⟨p', hp', hspec⟩ := m31_sub_ok x y
  have heq : p = p' := Result.ok_injective (h.symm.trans hp')
  subst heq
  have h1 := (hspec hx (by omega)).1
  have hmod : (x.val + 2147483647 - y.val) % 2147483647 = x.val - y.val := by
    rw [show x.val + 2147483647 - y.val = (x.val - y.val) + 2147483647 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact h1.trans hmod

/-- Helper: value-block cells (`1008 ≤ b.val < 1024`, excluding occupancy overwrites) match
`HonestValueTrace.putValuesOf` on all 16×16 cells. -/
private theorem valueBlock_eq_putValuesOf
    (x y z : U32) (psub : U32)
    (_hx : x.val < 2 ^ 30) (hxy : y.val ≤ x.val) (hpsub : psub.val = x.val - y.val)
    (c : Fin 16) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    ((match feeBitOf 1008 b.val c.val with
      | some bit => psub.val / 2 ^ bit % 2
      | none => valueBlockCell (Array.make 3#usize [x, y, z]) psub ((b.val - 1008) * 16 + c.val) : Nat) : M31Exact) =
    AspisRefine.HonestValueTrace.putValuesOf x.val y.val z.val (fun _ _ => 0) (c.castAdd 13) b := by
  have hsub_cast : ((x.val - y.val : Nat) : M31Exact) = (x.val : M31Exact) - (y.val : M31Exact) :=
    Nat.cast_sub hxy
  have hrow_cases :
      b.val = 1008 ∨ b.val = 1009 ∨ b.val = 1010 ∨ b.val = 1011 ∨
      b.val = 1012 ∨ b.val = 1013 ∨ b.val = 1014 ∨ b.val = 1015 ∨
      b.val = 1016 ∨ b.val = 1017 ∨ b.val = 1018 ∨ b.val = 1019 ∨
      b.val = 1020 ∨ b.val = 1021 ∨ b.val = 1022 ∨ b.val = 1023 := by omega
  rcases hrow_cases with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  all_goals
    unfold feeBitOf valueBlockCell valLoopCell valEntryCell InRows xr tOf
      AspisRefine.HonestValueTrace.putValuesOf AspisRefine.HonestValueTrace.valAt
      AspisRefine.HonestValueTrace.xorIndex AspisRefine.HonestValueTrace.bitK
      AspisRefine.HonestValueTrace.bitN
    simp only [r, Fin.val_castAdd, Array.make]
  all_goals
    have hc_cases :
        c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨
        c.val = 4 ∨ c.val = 5 ∨ c.val = 6 ∨ c.val = 7 ∨
        c.val = 8 ∨ c.val = 9 ∨ c.val = 10 ∨ c.val = 11 ∨
        c.val = 12 ∨ c.val = 13 ∨ c.val = 14 ∨ c.val = 15 := by omega
    rcases hc_cases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
      simp [hc, hpsub, hsub_cast]

/-- Aux/value/occupancy rows `1008 ≤ b.val < 1024` for WITHDRAWAL (`p.transfer = false`):
matches `HonestLinkedTrace.innerG g` cell-for-cell. -/
theorem aux_rows_eq_innerG
    (w : RW) (p : RP) (pt : Parts) (hparts : parts w p = ok pt)
    (htr : p.transfer = false)
    (hx : w.input_value.val < 2 ^ 30) (hxy : w.output_value.val ≤ w.input_value.val)
    (hbits0 : w.bits[0]! = 0#u32 ∨ w.bits[0]! = 1#u32)
    (g : AspisRefine.HonestSpend.DataG)
    (hvin : g.v.input = w.input_value.val)
    (hvout : g.v.output = w.output_value.val)
    (hvchg : g.v.change = w.change_value.val)
    (hocc : g.pair.secondOccupied = absM31PA w.pair_occupied)
    (hinv : g.pair.secondOccupancyInverse = absM31PA w.pair_inverse)
    (hsec : g.pair.secondCommitment = absDigestPA w.pair_second)
    (hbit0 : (g.path 0).1 = (w.bits[0]! != 0#u32))
    (c : Fin 16) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    ((compiledCellVal pt c.val b.val : Nat) : M31Exact) =
      AspisRefine.HonestLinkedTrace.innerG g (c.castAdd 13) b := by
  have hparts' := hparts
  unfold parts at hparts'
  obtain ⟨_, _, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨⟨cur, l, r⟩, hpa, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨_, _, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨inr, hinr, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨or1, hor1, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨auxb, hauxb, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  have hpt_aux : pt.aux = auxb := by have := Result.ok_injective hparts'; rw [← this]
  let inr0 : aspis_r0_writer_copies.OccRecord :=
    { occupied := w.pair_occupied, inverse := w.pair_inverse,
      commitment := w.pair_second, selected := w.bits.val[0]!, has_selected := true }
  let or0 : aspis_r0_writer_copies.OccRecord :=
    { occupied := 0#u32, inverse := 0#u32,
      commitment := ZERO8, selected := 0#u32, has_selected := false }
  have hinr_eq : inr = inr0 := Result.ok_injective (hinr.symm.trans (in_rec_spec w))
  have hor1_eq : or1 = or0 := Result.ok_injective (hor1.symm.trans (out_rec_withdrawal_spec w p htr))
  subst hinr_eq hor1_eq
  obtain ⟨auxb', psub, hauxb', hpsub_ok, haux_spec⟩ :=
    aux_block_spec (Array.make 3#usize [w.input_value, w.output_value, w.change_value]) inr0 or0
  have haux_eq : pt.aux = auxb' := hpt_aux.trans (Result.ok_injective (hauxb.symm.trans hauxb'))
  have hpsub_val : psub.val = w.input_value.val - w.output_value.val :=
    m31_sub_exact w.input_value w.output_value psub (by omega) hxy (by simpa [Array.make] using hpsub_ok)
  have hcell_2_1014 : (copyCellSpec pt 2 1014).val = psub.val := by
    unfold copyCellSpec
    simp only [show (2 : Nat) < 16 by omega, ↓reduceIte,
      show ¬ (1014 : Nat) < 912 by omega, show ¬ (1014 : Nat) < 1008 by omega]
    rw [haux_eq, haux_spec ((1014 - 1008) * 16 + 2)]
    simp [auxBlockCell, valueBlockCell]
  have hvb := valueBlock_eq_putValuesOf w.input_value w.output_value w.change_value psub hx hxy hpsub_val c b hb
  have hasset_zero : AspisRefine.HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (AspisRefine.HonestAssetTrace.seed g.d) (c.castAdd 13) b =
      AspisRefine.HonestValueTrace.putValuesOf w.input_value.val w.output_value.val w.change_value.val
        (fun _ _ => 0) (c.castAdd 13) b := by
    rw [hvin, hvout, hvchg]
    unfold AspisRefine.HonestValueTrace.putValuesOf AspisRefine.HonestAssetTrace.seed
    have h44 : b.val ≠ 44 := by omega
    have h508 : b.val ≠ 508 := by omega
    split_ifs <;> first | rfl | omega
  unfold AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
  simp only [Fin.val_castAdd]
  rw [hasset_zero, ← hvb]
  unfold compiledCellVal
  rw [hcell_2_1014]
  by_cases hb17 : b.val = 1017
  · have hno_fee : feeBitOf 1008 b.val c.val = none := by unfold feeBitOf; rw [hb17]; split_ifs <;> first | rfl | omega
    rw [if_pos hb17, hno_fee]
    dsimp only
    unfold copyCellSpec
    rw [if_pos c.isLt, if_neg (by omega), if_neg (by omega)]
    rw [haux_eq, haux_spec ((b.val - 1008) * 16 + c.val)]
    unfold auxBlockCell occRowCell
    dsimp only [inr0, or0]
    rw [hb17]
    have hk : 144 ≤ (1017 - 1008) * 16 + c.val ∧ (1017 - 1008) * 16 + c.val < 160 := by omega
    have hnot160 : ¬ (160 ≤ (1017 - 1008) * 16 + c.val ∧ (1017 - 1008) * 16 + c.val < 176) := by omega
    have hsub : (1017 - 1008) * 16 + c.val - 144 = c.val := by omega
    rw [if_neg hnot160, if_pos hk, hsub]
    by_cases hc0 : c.val = 0
    · rw [if_pos hc0, if_pos hc0, hocc]; rfl
    · rw [if_neg hc0, if_neg hc0]
      by_cases hc1 : c.val = 1
      · rw [if_pos hc1, if_pos hc1, hinv]; rfl
      · rw [if_neg hc1, if_neg hc1]
        by_cases hc10 : c.val < 10
        · rw [if_pos hc10, dif_pos ⟨by omega, hc10⟩, hsec]
          unfold absDigestPA absM31PA
          simp [arr_get_val']
        · rw [if_neg hc10, dif_neg (by omega)]
          by_cases hc_eq10 : c.val = 10
          · rw [if_pos ⟨hc_eq10, rfl⟩, if_pos hc_eq10, hbit0]
            rw [arr_get_val' w.bits 0]
            rcases hbits0 with h0 | h1
            · rw [h0]; rfl
            · rw [h1]; rfl
          · rw [if_neg (fun h => hc_eq10 h.1), if_neg hc_eq10]
            rfl
  · rw [if_neg hb17]
    cases hfee : feeBitOf 1008 b.val c.val with
    | some bit => rfl
    | none =>
      unfold copyCellSpec
      rw [if_pos c.isLt, if_neg (by omega), if_neg (by omega)]
      rw [haux_eq, haux_spec ((b.val - 1008) * 16 + c.val)]
      unfold auxBlockCell
      dsimp only [inr0, or0]
      by_cases hb18 : b.val = 1018
      · have hk : 160 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 176 := by omega
        have hsub : (b.val - 1008) * 16 + c.val - 160 = c.val := by omega
        rw [if_pos hk, hsub]
        unfold occRowCell
        dsimp only
        by_cases hc10 : c.val < 10
        · have hv0 : valueBlockCell (Array.make 3#usize [w.input_value, w.output_value, w.change_value])
              psub ((b.val - 1008) * 16 + c.val) = 0 := by
            rw [hb18]
            have hdiv : ((1018 - 1008) * 16 + c.val) / 16 = 10 := by omega
            unfold valueBlockCell valLoopCell valEntryCell InRows xr
            simp only [hdiv, show (1018 - 1008) * 16 + c.val ≠ 96 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 97 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 98 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 112 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 113 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 10 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 42 by omega,
              show (1018 - 1008) * 16 + c.val ≠ 74 by omega,
              ↓reduceIte]
            simp
          rw [hv0]
          have hzero8 : ∀ k < 8, (ZERO8.val[k]!).val = 0 := fun k hk => by
            unfold ZERO8
            rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate,
              if_pos (show k < (8#usize).val from hk)]
            rfl
          by_cases hc0 : c.val = 0
          · rw [if_pos hc0]; rfl
          · rw [if_neg hc0]
            by_cases hc1 : c.val = 1
            · rw [if_pos hc1]; rfl
            · rw [if_neg hc1, if_pos hc10]
              change ((ZERO8.val[c.val - 2]!).val : M31Exact) = 0
              rw [hzero8 (c.val - 2) (by omega)]; rfl
        · rw [if_neg (by omega), if_neg (by omega), if_neg hc10, if_neg (by simp)]
          rfl
      · have hnot160 : ¬ (160 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 176) := by omega
        have hnot144 : ¬ (144 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 160) := by omega
        rw [if_neg hnot160, if_neg hnot144]

/-- Aux/value/occupancy rows `1008 ≤ b.val < 1024` for PRIVATE TRANSFER (`p.transfer = true`):
matches `HonestLinkedTrace.innerT g` cell-for-cell. -/
theorem aux_rows_eq_innerT
    (w : RW) (p : RP) (pt : Parts) (hparts : parts w p = ok pt)
    (htr : p.transfer = true)
    (chg_d : Array U32 8#usize) (hchg_dr : change_dr w p = ok chg_d)
    (hx : w.input_value.val < 2 ^ 30) (hxy : w.output_value.val ≤ w.input_value.val)
    (hbits0 : w.bits[0]! = 0#u32 ∨ w.bits[0]! = 1#u32)
    (g : AspisRefine.HonestSpend.DataT)
    (hvin : g.v.input = w.input_value.val)
    (hvout : g.v.output = w.output_value.val)
    (hvchg : g.v.change = w.change_value.val)
    (hocc : g.pair.secondOccupied = absM31PA w.pair_occupied)
    (hinv : g.pair.secondOccupancyInverse = absM31PA w.pair_inverse)
    (hsec : g.pair.secondCommitment = absDigestPA w.pair_second)
    (hbit0 : (g.path 0).1 = (w.bits[0]! != 0#u32))
    (hchg_eq : AspisRefine.HonestSpend.changeF g.d g.f g.v = absDigestPA chg_d)
    (c : Fin 16) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    ((compiledCellVal pt c.val b.val : Nat) : M31Exact) =
      AspisRefine.HonestLinkedTrace.innerT g (c.castAdd 13) b := by
  have hparts' := hparts
  unfold parts at hparts'
  obtain ⟨_, _, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨⟨cur, l, r⟩, hpa, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨_, _, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨inr, hinr, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨or1, hor1, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  obtain ⟨auxb, hauxb, hparts'⟩ := I1.bind_returns _ _ _ hparts'
  have hpt_aux : pt.aux = auxb := by have := Result.ok_injective hparts'; rw [← this]
  let inr0 : aspis_r0_writer_copies.OccRecord :=
    { occupied := w.pair_occupied, inverse := w.pair_inverse,
      commitment := w.pair_second, selected := w.bits.val[0]!, has_selected := true }
  obtain ⟨inv_c, hinv_c, _⟩ := inv_r_spec (chg_d.val[7]!)
  let or0 : aspis_r0_writer_copies.OccRecord :=
    { occupied := 1#u32, inverse := inv_c,
      commitment := chg_d, selected := 0#u32, has_selected := false }
  have hinr_eq : inr = inr0 := Result.ok_injective (hinr.symm.trans (in_rec_spec w))
  have hor1_eq : or1 = or0 :=
    Result.ok_injective (hor1.symm.trans (out_rec_transfer_spec w p htr chg_d hchg_dr inv_c hinv_c))
  subst hinr_eq hor1_eq
  obtain ⟨auxb', psub, hauxb', hpsub_ok, haux_spec⟩ :=
    aux_block_spec (Array.make 3#usize [w.input_value, w.output_value, w.change_value]) inr0 or0
  have haux_eq : pt.aux = auxb' := hpt_aux.trans (Result.ok_injective (hauxb.symm.trans hauxb'))
  have hpsub_val : psub.val = w.input_value.val - w.output_value.val :=
    m31_sub_exact w.input_value w.output_value psub (by omega) hxy (by simpa [Array.make] using hpsub_ok)
  have hcell_2_1014 : (copyCellSpec pt 2 1014).val = psub.val := by
    unfold copyCellSpec
    simp only [show (2 : Nat) < 16 by omega, ↓reduceIte,
      show ¬ (1014 : Nat) < 912 by omega, show ¬ (1014 : Nat) < 1008 by omega]
    rw [haux_eq, haux_spec ((1014 - 1008) * 16 + 2)]
    simp [auxBlockCell, valueBlockCell]
  have hvb := valueBlock_eq_putValuesOf w.input_value w.output_value w.change_value psub hx hxy hpsub_val c b hb
  have hasset_zero : AspisRefine.HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (AspisRefine.HonestAssetTrace.seed g.d) (c.castAdd 13) b =
      AspisRefine.HonestValueTrace.putValuesOf w.input_value.val w.output_value.val w.change_value.val
        (fun _ _ => 0) (c.castAdd 13) b := by
    rw [hvin, hvout, hvchg]
    unfold AspisRefine.HonestValueTrace.putValuesOf AspisRefine.HonestAssetTrace.seed
    have h44 : b.val ≠ 44 := by omega
    have h508 : b.val ≠ 508 := by omega
    split_ifs <;> first | rfl | omega
  unfold AspisRefine.HonestLinkedTrace.innerT AspisRefine.HonestLinkedTrace.putOutT
    AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
  change _ = if b.val = 1018 then
    if c.val = 0 then 1
    else if c.val = 1 then (AspisRefine.HonestSpend.changeF g.d g.f g.v 7)⁻¹
    else if h : 2 ≤ c.val ∧ c.val < 10 then AspisRefine.HonestSpend.changeF g.d g.f g.v ⟨c.val - 2, by omega⟩
    else (if b.val = 1017 then _ else AspisRefine.HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (AspisRefine.HonestAssetTrace.seed g.d) (c.castAdd 13) b)
  else if b.val = 1017 then
    if c.val = 0 then g.pair.secondOccupied
    else if c.val = 1 then g.pair.secondOccupancyInverse
    else if h : 2 ≤ c.val ∧ c.val < 10 then g.pair.secondCommitment ⟨c.val - 2, by omega⟩
    else if c.val = 10 then if (g.path 0).1 then 1 else 0
    else AspisRefine.HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (AspisRefine.HonestAssetTrace.seed g.d) (c.castAdd 13) b
  else AspisRefine.HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
    (AspisRefine.HonestAssetTrace.seed g.d) (c.castAdd 13) b
  rw [hasset_zero, ← hvb]
  unfold compiledCellVal
  rw [hcell_2_1014]
  by_cases hb18 : b.val = 1018
  · rw [if_pos hb18]
    by_cases hc10 : c.val < 10
    · have hno_fee : feeBitOf 1008 b.val c.val = none := by
        unfold feeBitOf; rw [hb18]; split_ifs <;> first | rfl | omega
      rw [hno_fee]
      dsimp only
      unfold copyCellSpec
      rw [if_pos c.isLt, if_neg (by omega), if_neg (by omega)]
      rw [haux_eq, haux_spec ((b.val - 1008) * 16 + c.val)]
      unfold auxBlockCell occRowCell
      dsimp only [inr0, or0]
      have hk : 160 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 176 := by omega
      have hsub : (b.val - 1008) * 16 + c.val - 160 = c.val := by omega
      rw [if_pos hk, hsub]
      by_cases hc0 : c.val = 0
      · rw [if_pos hc0, if_pos hc0]; rfl
      · rw [if_neg hc0, if_neg hc0]
        by_cases hc1 : c.val = 1
        · rw [if_pos hc1, if_pos hc1, hchg_eq]
          have hinv_eq := inv_r_abs_eq (chg_d.val[7]!) inv_c hinv_c
          simpa [absDigestPA, absM31PA, arr_get_val'] using hinv_eq
        · rw [if_neg hc1, if_neg hc1, if_pos hc10, dif_pos ⟨by omega, hc10⟩, hchg_eq]
          simp [absDigestPA, absM31PA, arr_get_val']
    · have hfee_some : ∃ bit, feeBitOf 1008 b.val c.val = some bit := by
        refine ⟨c.val + 14, ?_⟩
        unfold feeBitOf; rw [hb18]; split_ifs <;> first | rfl | omega
      obtain ⟨bit, hbit⟩ := hfee_some
      rw [hbit, if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega : b.val ≠ 1017)]
  · rw [if_neg hb18]
    by_cases hb17 : b.val = 1017
    · have hno_fee : feeBitOf 1008 b.val c.val = none := by unfold feeBitOf; rw [hb17]; split_ifs <;> first | rfl | omega
      rw [if_pos hb17, hno_fee]
      dsimp only
      unfold copyCellSpec
      rw [if_pos c.isLt, if_neg (by omega), if_neg (by omega)]
      rw [haux_eq, haux_spec ((b.val - 1008) * 16 + c.val)]
      unfold auxBlockCell occRowCell
      dsimp only [inr0, or0]
      rw [hb17]
      have hk : 144 ≤ (1017 - 1008) * 16 + c.val ∧ (1017 - 1008) * 16 + c.val < 160 := by omega
      have hnot160 : ¬ (160 ≤ (1017 - 1008) * 16 + c.val ∧ (1017 - 1008) * 16 + c.val < 176) := by omega
      have hsub : (1017 - 1008) * 16 + c.val - 144 = c.val := by omega
      rw [if_neg hnot160, if_pos hk, hsub]
      by_cases hc0 : c.val = 0
      · rw [if_pos hc0, if_pos hc0, hocc]; rfl
      · rw [if_neg hc0, if_neg hc0]
        by_cases hc1 : c.val = 1
        · rw [if_pos hc1, if_pos hc1, hinv]; rfl
        · rw [if_neg hc1, if_neg hc1]
          by_cases hc10 : c.val < 10
          · rw [if_pos hc10, dif_pos ⟨by omega, hc10⟩, hsec]
            simp [absDigestPA, absM31PA, arr_get_val']
          · rw [if_neg hc10, dif_neg (by omega)]
            by_cases hc_eq10 : c.val = 10
            · rw [if_pos ⟨hc_eq10, rfl⟩, if_pos hc_eq10, hbit0]
              rw [arr_get_val' w.bits 0]
              rcases hbits0 with h0 | h1
              · rw [h0]; rfl
              · rw [h1]; rfl
            · rw [if_neg (fun h => hc_eq10 h.1), if_neg hc_eq10]
              rfl
    · rw [if_neg hb17]
      cases hfee : feeBitOf 1008 b.val c.val with
      | some bit => rfl
      | none =>
        unfold copyCellSpec
        rw [if_pos c.isLt, if_neg (by omega), if_neg (by omega)]
        rw [haux_eq, haux_spec ((b.val - 1008) * 16 + c.val)]
        unfold auxBlockCell
        have hnot160 : ¬ (160 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 176) := by omega
        have hnot144 : ¬ (144 ≤ (b.val - 1008) * 16 + c.val ∧ (b.val - 1008) * 16 + c.val < 160) := by omega
        rw [if_neg hnot160, if_neg hnot144]

#print axioms compile_forest_extract
#print axioms path_arrays_abs
#print axioms path_rows_eq_model
#print axioms inv_r_abs_eq
#print axioms aux_rows_eq_innerG
#print axioms aux_rows_eq_innerT

end CpTrace
end
