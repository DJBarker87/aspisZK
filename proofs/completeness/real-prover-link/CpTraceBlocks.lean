import PlatformWord
import G37WalletLinkNamed
import CpLinkG37bBridge
import CpTracePoseidon
import CpTraceAuxPath

/-!
# CpTrace (2a) Part 3: All 57 Poseidon Blocks + Complete 16×1024 Trace Equality (`CpTraceBlocks`)

Proves cell-for-cell equality across all 16 base columns × 1,024 rows (= 16,384 cells)
between the emitted Rust compiler's `compiled.semantic_c1.c1` and G32's
`AspisRefine.NonVacuityW12.honestTrace` for BOTH payment kinds:
- `compiled_c1_eq_honestTrace_transfer` (Private Transfer)
- `compiled_c1_eq_honestTrace_withdrawal` (Withdrawal)

Proved purely by block-kind structure (ZERO concrete cell evaluation of the 16,384 cells):
- Block 0: owner key sponge (`0x41530001`, len 8)
- Blocks 1..3: input note commitment sponge (`0x41530003`, len 18, `sclen = 8, 8, 2`)
- Blocks 4..24 & 54..56: 24 membership Merkle node-compression blocks
- Blocks 25..26: nullifier sponge (`0x41530002`, len 16)
- Blocks 27..29: recipient note commitment sponge (transfer) / zero block (withdrawal)
- Blocks 30..32: change note commitment sponge (`0x41530003`, len 18, `sclen = 8, 8, 2`)
- Block 33: output pair node compression (`(recip, change)` / `(change, 0)`)
- Blocks 34..53: 20 append-path node-compression blocks (`app_cur_r` / `AppendPath.pathPrefix`)
- Rows 912..1007: 96 path rows (`CpTraceAuxPath.path_rows_eq_model`)
- Rows 1008..1023: 16 value / occupancy / fee rows (`CpTraceAuxPath.aux_rows_eq_innerG` / `_innerT`)

32-bit compliant: no `System.Platform.numBits = 64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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
open AspisRefine.HonestDigestPlacement
open AspisR1 AspisR1.SemanticPublicWire AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission
open R0P

attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.poseidonPermutation R0P.poseidonTransition R0P.nodeCompress

private theorem arr_get_val'' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Nat) :
    a.val[i]! = a[i]! := (Array.getElem!_Nat_eq a i).symm

private theorem usize_ofNatCore_val (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) :
    (Usize.ofNatCore n h).val = n := rfl

/-- Unified cell formula for `HonestNodeTrace.trace pub A left right` on any node block `b`. -/
private theorem nodeTrace_cell_eq
    (pub : R0P.Public M31Exact) (A : R0P.Trace M31Exact)
    (left right : Fin 57 → R0P.Digest M31Exact)
    (b : Fin 57) (hn : R0P.ScheduleNode b.val) (r : Fin 16) (c : Fin 16)
    (hA0 : 13 ≤ r.val → A (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0) :
    R0P.poseidonState (AspisRefine.HonestNodeTrace.trace pub A left right) b r c =
      if r.val = 0 then AspisRefine.HonestNodeTrace.initial (right b) c
      else if 1 ≤ r.val ∧ r.val ≤ 11 then
        AspisRefine.HonestPoseidonTrace.states (AspisRefine.HonestNodeTrace.initial (right b))
          (fun l => if hl : l.val < 8 then left b ⟨l.val, hl⟩ else 0) r.val c
      else if r.val = 12 then (if hc : c.val < 8 then left b ⟨c.val, hc⟩ else 0)
      else 0 := by
  by_cases hr0 : r.val = 0
  · have hr0' : r = 0 := Fin.ext hr0
    subst hr0'
    simp only [Fin.val_zero, ↓reduceIte]
    exact congrFun (AspisRefine.HonestNodeTrace.initial_read pub A left right b hn) c
  · rw [if_neg hr0]
    by_cases hr11 : 1 ≤ r.val ∧ r.val ≤ 11
    · rw [if_pos hr11]
      have hsr := AspisRefine.HonestPoseidonTrace.state_read
        (AspisRefine.HonestScheduleTrace.seed pub (AspisRefine.HonestNodeTrace.seed A left right))
        b ⟨r.val, by omega⟩
      have h0 := AspisRefine.HonestNodeTrace.initial_read pub A left right b hn
      have h12 := AspisRefine.HonestNodeTrace.absorption_read pub A left right b hn
      have h0' : R0P.poseidonState
          (AspisRefine.HonestScheduleTrace.seed pub (AspisRefine.HonestNodeTrace.seed A left right)) b 0 =
          AspisRefine.HonestNodeTrace.initial (right b) := by
        funext l
        have := congrFun h0 l
        unfold AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace at this
        change AspisRefine.HonestPoseidonTrace.fill _ (l.castAdd 13) (R0P.poseidonBlockRow b 0) = _ at this
        rwa [AspisRefine.HonestPoseidonTrace.preserves _ _ _
          (Or.inr (Or.inr (Or.inl (by dsimp [R0P.poseidonBlockRow]; omega))))] at this
      have h12' : R0P.poseidonState
          (AspisRefine.HonestScheduleTrace.seed pub (AspisRefine.HonestNodeTrace.seed A left right)) b 12 =
          fun l => if hl : l.val < 8 then left b ⟨l.val, hl⟩ else 0 := by
        funext l
        have := congrFun h12 l
        unfold AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace at this
        change AspisRefine.HonestPoseidonTrace.fill _ (l.castAdd 13) (R0P.poseidonBlockRow b 12) = _ at this
        rwa [AspisRefine.HonestPoseidonTrace.preserves _ _ _
          (Or.inr (Or.inr (Or.inr (by dsimp [R0P.poseidonBlockRow]; omega))))] at this
      have hr_eq : (⟨r.val, by omega⟩ : Fin 12).castLE (by omega) = r := Fin.ext rfl
      have hc := congrFun hsr c
      rw [hr_eq, h0', h12'] at hc
      exact hc
    · rw [if_neg hr11]
      by_cases hr12 : r.val = 12
      · have hr12' : r = 12 := Fin.ext hr12
        subst hr12'
        simp only [show (12 : Fin 16).val = 12 from rfl, ↓reduceIte]
        exact congrFun (AspisRefine.HonestNodeTrace.absorption_read pub A left right b hn) c
      · rw [if_neg hr12]
        have hr13 : 13 ≤ r.val := by omega
        have hm : (16 * b.val + r.val) % 16 = r.val := by omega
        unfold R0P.poseidonState AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
        rw [AspisRefine.HonestPoseidonTrace.preserves _ _ _
          (Or.inr (Or.inr (Or.inr (by dsimp [R0P.poseidonBlockRow]; omega))))]
        unfold AspisRefine.HonestScheduleTrace.seed AspisRefine.HonestNodeTrace.seed
        simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hm, hr0, hr12,
          false_and, ↓reduceIte]
        split_ifs
        · exact hA0 hr13
        · exact hA0 hr13

/-- Helper: `innerG` is `0` on any row `< 1008` outside `{44, 508}` (fast: avoids `split_ifs` on `putValuesOf`). -/
private theorem innerG_eq_zero_of_lt1008 (g : AspisRefine.HonestSpend.DataG)
    (row : Fin 1024) (hlt : row.val < 1008) (hne44 : row.val ≠ 44) (hne508 : row.val ≠ 508)
    (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.innerG g (c.castAdd 13) row = 0 := by
  unfold AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
  have hne1017 : row.val ≠ 1017 := by omega
  simp only [hne1017, ↓reduceIte]
  unfold AspisRefine.HonestValueTrace.putValuesOf
  have hne1014 : row.val ≠ 1014 := by omega
  have hne1015 : row.val ≠ 1015 := by omega
  have hne1018 : row.val ≠ 1018 := by omega
  have hne1008 : ¬ (row.val = 1008 ∨ row.val = 1010 ∨ row.val = 1012) := by omega
  have hne1009 : ¬ (row.val = 1009 ∨ row.val = 1011 ∨ row.val = 1013) := by omega
  have hne1020 : ¬ (row.val = 1020 ∨ row.val = 1022 ∨ row.val = 1016) := by omega
  have hneAsset : ¬ (c.val = 1 ∧ (row.val = 44 ∨ row.val = 508)) := by omega
  simp only [Fin.val_castAdd, hne1014, hne1015, hne1018, hne1008, hne1009, hne1020,
    false_and, ↓reduceIte]
  split_ifs <;> simp [AspisRefine.HonestAssetTrace.seed, hneAsset]

private theorem innerT_eq_zero_of_lt1008 (g : AspisRefine.HonestSpend.DataT)
    (row : Fin 1024) (hlt : row.val < 1008) (hne44 : row.val ≠ 44) (hne508 : row.val ≠ 508)
    (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.innerT g (c.castAdd 13) row = 0 := by
  unfold AspisRefine.HonestLinkedTrace.innerT AspisRefine.HonestLinkedTrace.putOutT
  simp only [show row.val ≠ 1018 by omega, ↓reduceIte]
  exact innerG_eq_zero_of_lt1008 g.toG row hlt hne44 hne508 c

/-- Helper: rows `13..15` of any Poseidon block (`b < 57`) are `0` in `innerG` / `innerT` / `HonestPathTrace.fill`. -/
private theorem innerG_zero_poseidon_tail (g : AspisRefine.HonestSpend.DataG)
    (b : Fin 57) (r : Fin 16) (hr : 13 ≤ r.val) (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.innerG g (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0 :=
  innerG_eq_zero_of_lt1008 g (R0P.poseidonBlockRow b r)
    (by dsimp [R0P.poseidonBlockRow]; omega)
    (by dsimp [R0P.poseidonBlockRow]; omega)
    (by dsimp [R0P.poseidonBlockRow]; omega) c

private theorem innerT_zero_poseidon_tail (g : AspisRefine.HonestSpend.DataT)
    (b : Fin 57) (r : Fin 16) (hr : 13 ≤ r.val) (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.innerT g (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0 :=
  innerT_eq_zero_of_lt1008 g (R0P.poseidonBlockRow b r)
    (by dsimp [R0P.poseidonBlockRow]; omega)
    (by dsimp [R0P.poseidonBlockRow]; omega)
    (by dsimp [R0P.poseidonBlockRow]; omega) c

private theorem pathFill_zero_poseidon_tail (A : R0P.Trace M31Exact)
    (cur : Fin 24 → R0P.Digest M31Exact) (path : Fin 24 → Bool × R0P.Digest M31Exact)
    (b : Fin 57) (r : Fin 16) (c : Fin 16)
    (hA0 : A (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0) :
    AspisRefine.HonestPathTrace.fill A cur path (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0 := by
  unfold AspisRefine.HonestPathTrace.fill
  have hd : (16 * b.val + r.val) / 16 = b.val := by omega
  simp only [R0P.poseidonBlockRow, hd, show ¬ (57 ≤ b.val ∧ b.val < 63) by omega, ↓reduceIte]
  exact hA0

private theorem linkedTraceG_zero_poseidon_tail (g : AspisRefine.HonestSpend.DataG)
    (b : Fin 57) (r : Fin 16) (hr : 13 ≤ r.val) (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.traceG g (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0 := by
  have hm : (16 * b.val + r.val) % 16 = r.val := by omega
  unfold AspisRefine.HonestLinkedTrace.traceG AspisRefine.HonestMembershipTrace.trace
    AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
  rw [AspisRefine.HonestPoseidonTrace.preserves _ _ _
    (Or.inr (Or.inr (Or.inr (by dsimp [R0P.poseidonBlockRow]; omega))))]
  unfold AspisRefine.HonestScheduleTrace.seed AspisRefine.HonestNodeTrace.seed
  simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hm,
    show r.val ≠ 0 by omega, show r.val ≠ 12 by omega, false_and, ↓reduceIte]
  split_ifs
  · exact pathFill_zero_poseidon_tail _ _ _ b r c (innerG_zero_poseidon_tail g b r hr c)
  · exact pathFill_zero_poseidon_tail _ _ _ b r c (innerG_zero_poseidon_tail g b r hr c)

private theorem linkedTraceT_zero_poseidon_tail (g : AspisRefine.HonestSpend.DataT)
    (b : Fin 57) (r : Fin 16) (hr : 13 ≤ r.val) (c : Fin 16) :
    AspisRefine.HonestLinkedTrace.traceT g (c.castAdd 13) (R0P.poseidonBlockRow b r) = 0 := by
  have hm : (16 * b.val + r.val) % 16 = r.val := by omega
  unfold AspisRefine.HonestLinkedTrace.traceT AspisRefine.HonestMembershipTrace.trace
    AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
  rw [AspisRefine.HonestPoseidonTrace.preserves _ _ _
    (Or.inr (Or.inr (Or.inr (by dsimp [R0P.poseidonBlockRow]; omega))))]
  unfold AspisRefine.HonestScheduleTrace.seed AspisRefine.HonestNodeTrace.seed
  simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hm,
    show r.val ≠ 0 by omega, show r.val ≠ 12 by omega, false_and, ↓reduceIte]
  split_ifs
  · exact pathFill_zero_poseidon_tail _ _ _ b r c (innerT_zero_poseidon_tail g b r hr c)
  · exact pathFill_zero_poseidon_tail _ _ _ b r c (innerT_zero_poseidon_tail g b r hr c)

/-- Helper: `noteChunks` chunk 0, 1, 2 match emitted `owner_d` / `note_c2r` / `note_c3r`. -/
private theorem note_c2r_abs (v a : U32) (salt c : Array U32 8#usize)
    (h : note_c2r v a salt = ok c) (own : R0P.Digest M31Exact) :
    absDigestPA c = AspisRefine.HonestHashChain.noteChunks own (absM31PA v) (absM31PA a) (absDigestPA salt) 1 := by
  have hv := note_c2r_val v a salt c h
  funext i
  change absM31PA (c[i.val]!) =
    if i.val = 0 then absM31PA v else if i.val = 1 then absM31PA a else absDigestPA salt ⟨i.val - 2, by omega⟩
  rw [hv i.val i.isLt]
  by_cases h0 : i.val = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : i.val = 1
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]; rfl

private theorem note_c3r_abs (salt c : Array U32 8#usize)
    (h : note_c3r salt = ok c) (own : R0P.Digest M31Exact) (v a : M31Exact) :
    absDigestPA c = AspisRefine.HonestHashChain.noteChunks own v a (absDigestPA salt) 2 := by
  have hv := note_c3r_val salt c h
  funext i
  change absM31PA (c[i.val]!) =
    if h : i.val < 2 then absDigestPA salt ⟨i.val + 6, by omega⟩ else 0
  rw [hv i.val i.isLt]
  by_cases hlt : i.val < 2
  · rw [if_pos hlt, dif_pos hlt]; rfl
  · rw [if_neg hlt, dif_neg hlt]; rfl

private theorem note_chunk2_tail_zero (own : R0P.Digest M31Exact) (v a : M31Exact)
    (salt : R0P.Digest M31Exact) (i : Fin 8) (hi : 2 ≤ i.val) :
    AspisRefine.HonestHashChain.noteChunks own v a salt 2 i = 0 := by
  change (if h : i.val < 2 then salt ⟨i.val + 6, by omega⟩ else 0) = 0
  rw [dif_neg (by omega)]

/-- Helper: `init_owner`, `init_note`, `init_nul` abstractions. -/
private theorem init_owner_abs (s : Array U32 16#usize) (h : init_owner = ok s) :
    absStatePA s = R0P.spongeInit (0x4153_0001 : M31Exact) 8 := by
  unfold init_owner at h
  rw [sponge_init_abs _ _ s h]; rfl

private theorem init_note_abs (s : Array U32 16#usize) (h : init_note = ok s) :
    absStatePA s = R0P.spongeInit (0x4153_0003 : M31Exact) 18 := by
  unfold init_note at h
  rw [sponge_init_abs _ _ s h]; rfl

private theorem init_nul_abs (s : Array U32 16#usize) (h : init_nul = ok s) :
    absStatePA s = R0P.spongeInit (0x4153_0002 : M31Exact) 16 := by
  unfold init_nul at h
  rw [sponge_init_abs _ _ s h]; rfl

/-- Helper: `app_bit_r p lvl` matches `¬ digestBitZero pub lvl`. -/
private theorem app_bit_r_eq (p : RP) (pub : R0P.Public M31Exact)
    (hnpi : pub.nextPairIndex = p.next_pair_index.val) (lvl : Fin 20)
    (b : Bool) (h : app_bit_r p (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) = ok b) :
    b = decide (¬ R0P.digestBitZero pub lvl) := by
  unfold app_bit_r at h
  simp only [lift, bind_ok] at h
  have hshr : (U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega))).val =
      p.next_pair_index.val >>> lvl.val := by
    change (U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega))).bv.toNat =
      p.next_pair_index.bv.toNat >>> lvl.val
    rw [U64.wrapping_shr_bv_eq, show (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)).val % 64 = lvl.val by
      change lvl.val % 64 = lvl.val; omega]
    exact BitVec.toNat_ushiftRight p.next_pair_index.bv lvl.val
  have hand : (U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) &&& 1#u64).val =
      (p.next_pair_index.val >>> lvl.val) &&& 1 := by
    rw [UScalar.val_and, hshr]; rfl
  have hb_eq : b = (U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) &&& 1#u64 != 0#u64) :=
    (Result.ok_injective h).symm
  rw [hb_eq]
  unfold R0P.digestBitZero
  rw [hnpi]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hand ⊢
  by_cases hz : (p.next_pair_index.val / 2 ^ lvl.val) % 2 = 0
  · have h0 : U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) &&& 1#u64 = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [hand, hz]; rfl)
    rw [h0]; simp [hz]
  · have hne : U64.wrapping_shr p.next_pair_index (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) &&& 1#u64 ≠ 0#u64 := by
      intro heq; have := congrArg UScalar.val heq; rw [hand] at this; exact hz this
    rw [bne_iff_ne.mpr hne]; simp [hz]

/-- Helper: `app_sib_r p lvl` matches `if digestBitZero pub lvl then frozenEmpty lvl else pub.snapshotFrontier lvl`. -/
private theorem app_sib_r_abs (p : RP) (pub : R0P.Public M31Exact)
    (hnpi : pub.nextPairIndex = p.next_pair_index.val)
    (hfr : ∀ l : Fin 20, pub.snapshotFrontier l = absDigestPA (p.frontier[l.val]!))
    (hfr_lt : ∀ l < 20, ∀ i < 8, ((p.frontier[l]!)[i]!).val < 2147483647)
    (hemp : ∀ l : Fin 20, absDigestPA (p.empty[l.val]!) = AspisR1.AppendNode.frozenEmpty l.castSucc)
    (hemp_lt : ∀ l < 20, ∀ i < 8, ((p.empty[l]!)[i]!).val < 2147483647)
    (lvl : Fin 20) (sib : Array U32 8#usize)
    (h : app_sib_r p (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega)) = ok sib) :
    (∀ i < 8, (sib.val[i]!).val < 2147483647) ∧
    absDigestPA sib = if R0P.digestBitZero pub lvl then AspisR1.AppendNode.frozenEmpty lvl.castSucc
      else pub.snapshotFrontier lvl := by
  unfold app_sib_r at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hb_eq := app_bit_r_eq p pub hnpi lvl b hb
  subst hb_eq
  have hcast : (UScalar.cast .Usize (U32.ofNatCore lvl.val (by change lvl.val < 2 ^ 32; omega))).val = lvl.val := by
    rw [UScalar.cast_val_eq]
    have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
    rw [UScalar.size_def] at hsz
    exact Nat.mod_eq_of_lt (by change lvl.val < 2 ^ UScalarTy.Usize.numBits; omega)
  by_cases hbz : R0P.digestBitZero pub lvl
  · rw [if_neg (by simp [hbz])] at h
    simp only [lift, bind_ok] at h
    rw [if_pos hbz]
    have heq : sib = p.empty[lvl.val]! := by
      have := I2.index_read _ _ _ h; rwa [hcast] at this
    subst heq
    exact ⟨fun i hi => by rw [arr_get_val'']; exact hemp_lt lvl.val lvl.isLt i hi, hemp lvl⟩
  · rw [if_pos (by simp [hbz])] at h
    simp only [lift, bind_ok] at h
    rw [if_neg hbz]
    have heq : sib = p.frontier[lvl.val]! := by
      have := I2.index_read _ _ _ h; rwa [hcast] at this
    subst heq
    exact ⟨fun i hi => by rw [arr_get_val'']; exact hfr_lt lvl.val lvl.isLt i hi, (hfr lvl).symm⟩

/-- Induction on `app_cur_r w p n` matching `AppendPath.pathPrefix pub (absDigestPA op) n` for `n ≤ 20`. -/
private theorem app_cur_r_abs (w : RW) (p : RP) (pub : R0P.Public M31Exact)
    (op : Array U32 8#usize) (hop : out_pair_r w p = ok op)
    (hop_lt : ∀ i < 8, (op.val[i]!).val < 2147483647)
    (hnpi : pub.nextPairIndex = p.next_pair_index.val)
    (hfr : ∀ l : Fin 20, pub.snapshotFrontier l = absDigestPA (p.frontier[l.val]!))
    (hfr_lt : ∀ l < 20, ∀ i < 8, ((p.frontier[l]!)[i]!).val < 2147483647)
    (hemp : ∀ l : Fin 20, absDigestPA (p.empty[l.val]!) = AspisR1.AppendNode.frozenEmpty l.castSucc)
    (hemp_lt : ∀ l < 20, ∀ i < 8, ((p.empty[l]!)[i]!).val < 2147483647) :
    ∀ (n : Nat) (hn : n ≤ 20) (cur : Array U32 8#usize),
      app_cur_r w p (U32.ofNatCore n (by change n < 2 ^ 32; omega)) = ok cur →
      (∀ i < 8, (cur.val[i]!).val < 2147483647) ∧
      absDigestPA cur = AspisR1.AppendPath.pathPrefix pub (absDigestPA op) n := by
  intro n
  induction n with
  | zero =>
    intro _ cur hcur
    unfold app_cur_r at hcur
    have h0eq : U32.ofNatCore 0 (by change 0 < 2 ^ 32; omega) = 0#u32 := UScalar.eq_of_val_eq rfl
    rw [h0eq, if_pos rfl] at hcur
    have heq : cur = op := Result.ok_injective (hcur.symm.trans hop)
    subst heq
    exact ⟨hop_lt, rfl⟩
  | succ m ih =>
    intro hm cur hcur
    unfold app_cur_r at hcur
    have hne0 : U32.ofNatCore (m + 1) (by change m + 1 < 2 ^ 32; omega) ≠ 0#u32 := by
      intro h; have := congrArg UScalar.val h; change m + 1 = 0 at this; omega
    rw [if_neg hne0] at hcur
    have hsub : U32.wrapping_sub (U32.ofNatCore (m + 1) (by change m + 1 < 2 ^ 32; omega)) 1#u32 =
        U32.ofNatCore m (by change m < 2 ^ 32; omega) := by
      apply UScalar.eq_of_val_eq
      rw [u32_sub_small _ _ (by change 1 ≤ m + 1; omega)]
      change m + 1 - 1 = m; omega
    simp only [lift, bind_ok, hsub] at hcur
    obtain ⟨c0, hc0, hcur1⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨s0, hs0, hcur2⟩ := I1.bind_returns _ _ _ hcur1
    obtain ⟨b0, hb0, hcur3⟩ := I1.bind_returns _ _ _ hcur2
    obtain ⟨lr, hord, hcur4⟩ := I1.bind_returns _ _ _ hcur3
    rcases lr with ⟨l0, r0⟩
    have ⟨hc0_lt, hc0_abs⟩ := ih (by omega) c0 hc0
    have ⟨hs0_lt, hs0_abs⟩ := app_sib_r_abs p pub hnpi hfr hfr_lt hemp hemp_lt ⟨m, by omega⟩ s0 hs0
    have hb0_eq := app_bit_r_eq p pub hnpi ⟨m, by omega⟩ b0 hb0
    subst hb0_eq
    unfold ordered_r at hord
    have hlr_cases : l0 = (if decide (¬ R0P.digestBitZero pub ⟨m, by omega⟩) then s0 else c0) ∧
        r0 = (if decide (¬ R0P.digestBitZero pub ⟨m, by omega⟩) then c0 else s0) := by
      cases hb : decide (¬ R0P.digestBitZero pub ⟨m, by omega⟩)
      · rw [hb, if_neg (by decide)] at hord
        have heq := Result.ok_injective hord
        exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      · rw [hb, if_pos rfl] at hord
        have heq := Result.ok_injective hord
        exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    have hr0_7 : (r0[7]!).val < I2.pM25 := by
      rw [hlr_cases.2]; split_ifs
      · rw [← arr_get_val'']; exact hc0_lt 7 (by omega)
      · rw [← arr_get_val'']; exact hs0_lt 7 (by omega)
    have ⟨hcur_lt, hcur_abs⟩ := node_digest_r_abs l0 r0 cur hr0_7 hcur4
    refine ⟨fun i hi => by rw [arr_get_val'']; exact hcur_lt i hi, ?_⟩
    rw [hcur_abs, hlr_cases.1, hlr_cases.2]
    unfold AspisR1.AppendPath.pathPrefix
    rw [dif_pos (show m < 20 by omega)]
    unfold AspisR1.AppendPath.step
    by_cases hbz : R0P.digestBitZero pub ⟨m, by omega⟩
    · rw [if_pos hbz, if_neg (by simp [hbz]), if_neg (by simp [hbz]), hc0_abs, hs0_abs, if_pos hbz]
    · rw [if_neg hbz, if_pos (by simp [hbz]), if_pos (by simp [hbz]), hc0_abs, hs0_abs, if_neg hbz]

/-- Helper: `children w p (34 + lvl)` matches `HonestAppendTrace` left/right at level `lvl : Fin 20`. -/
private theorem children_append_abs (w : RW) (p : RP) (pub : R0P.Public M31Exact)
    (op : Array U32 8#usize) (hop : out_pair_r w p = ok op)
    (hop_lt : ∀ i < 8, (op.val[i]!).val < 2147483647)
    (hnpi : pub.nextPairIndex = p.next_pair_index.val)
    (hfr : ∀ l : Fin 20, pub.snapshotFrontier l = absDigestPA (p.frontier[l.val]!))
    (hfr_lt : ∀ l < 20, ∀ i < 8, ((p.frontier[l]!)[i]!).val < 2147483647)
    (hemp : ∀ l : Fin 20, absDigestPA (p.empty[l.val]!) = AspisR1.AppendNode.frozenEmpty l.castSucc)
    (hemp_lt : ∀ l < 20, ∀ i < 8, ((p.empty[l]!)[i]!).val < 2147483647)
    (hu : Usize) (hlo : 34 ≤ hu.val) (hhi : hu.val < 54)
    (l r : Array U32 8#usize) (hch : children w p hu = ok (l, r)) :
    absDigestPA l = (if R0P.digestBitZero pub ⟨hu.val - 34, by omega⟩
        then AspisR1.AppendPath.pathPrefix pub (absDigestPA op) (hu.val - 34)
        else pub.snapshotFrontier ⟨hu.val - 34, by omega⟩) ∧
    absDigestPA r = (if R0P.digestBitZero pub ⟨hu.val - 34, by omega⟩
        then AspisR1.AppendNode.frozenEmpty (Fin.castSucc ⟨hu.val - 34, by omega⟩)
        else AspisR1.AppendPath.pathPrefix pub (absDigestPA op) (hu.val - 34)) ∧
    ∀ i < 8, (r.val[i]!).val < 2147483647 := by
  unfold children at hch
  rw [if_pos (by change 4 ≤ hu.val; omega),
      if_neg (by change ¬ hu.val ≤ 24; omega),
      if_neg (by change ¬ 54 ≤ hu.val; omega),
      if_neg (by intro heq; have := congrArg UScalar.val heq; change hu.val = 33 at this; omega),
      if_pos (by change 34 ≤ hu.val; omega),
      if_pos (by change hu.val ≤ 53; omega)] at hch
  have hsub_u : (Usize.wrapping_sub hu 34#usize).val = hu.val - 34 := by
    rw [Usize.wrapping_sub_val_eq]
    have hlt : hu.val < UScalar.size .Usize := by
      have := hu.hBounds; rw [← UScalar.size_def] at this; exact this
    have h34 : (34#usize).val = 34 := rfl
    rw [h34, show hu.val + (UScalar.size .Usize - 34) = (hu.val - 34) + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [lift, bind_ok] at hch
  have hcast_eq : UScalar.cast .U32 (Usize.wrapping_sub hu 34#usize) =
      U32.ofNatCore (hu.val - 34) (by change hu.val - 34 < 2 ^ 32; omega) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hsub_u]
    exact Nat.mod_eq_of_lt (by change hu.val - 34 < 2 ^ 32; omega)
  rw [hcast_eq] at hch
  obtain ⟨c0, hc0, hch⟩ := I1.bind_returns _ _ _ hch
  obtain ⟨s0, hs0, hch⟩ := I1.bind_returns _ _ _ hch
  obtain ⟨b0, hb0, hch⟩ := I1.bind_returns _ _ _ hch
  have ⟨hc0_lt, hc0_abs⟩ := app_cur_r_abs w p pub op hop hop_lt hnpi hfr hfr_lt hemp hemp_lt
    (hu.val - 34) (by omega) c0 hc0
  have ⟨hs0_lt, hs0_abs⟩ := app_sib_r_abs p pub hnpi hfr hfr_lt hemp hemp_lt ⟨hu.val - 34, by omega⟩ s0 hs0
  have hb0_eq := app_bit_r_eq p pub hnpi ⟨hu.val - 34, by omega⟩ b0 hb0
  subst hb0_eq
  unfold ordered_r at hch
  by_cases hbz : R0P.digestBitZero pub ⟨hu.val - 34, by omega⟩
  · rw [if_neg (by simp [hbz])] at hch
    have heq := Result.ok_injective hch
    have hl_eq : l = c0 := (congrArg Prod.fst heq).symm
    have hr_eq : r = s0 := (congrArg Prod.snd heq).symm
    subst hl_eq hr_eq
    exact ⟨by rw [if_pos hbz]; exact hc0_abs, by rw [if_pos hbz]; rw [if_pos hbz] at hs0_abs; exact hs0_abs, hs0_lt⟩
  · rw [if_pos (by simp [hbz])] at hch
    have heq := Result.ok_injective hch
    have hl_eq : l = s0 := (congrArg Prod.fst heq).symm
    have hr_eq : r = c0 := (congrArg Prod.snd heq).symm
    subst hl_eq hr_eq
    exact ⟨by rw [if_neg hbz]; rw [if_neg hbz] at hs0_abs; exact hs0_abs, by rw [if_neg hbz]; exact hc0_abs, hc0_lt⟩

/-- Helper: `CopyRecords.new` extracts all `RW`/`RP` field equalities, bit 0/1 facts,
sibling canonicality, `pathOfRW = absPath`, and `empty = frozenEmpty`. -/
private theorem copy_records_all_facts
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (rec : Option PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : aspis_core.field.M31)
    (cr : CopyRecords)
    (hnew : CopyRecords.new input out_value rec chg snapshot asset = ok cr)
    (hcanon : forest_witness_canonical input rec chg snapshot asset = ok (.Ok ())) :
    cr.w.input_value = input.pair.value ∧
    cr.w.output_value = out_value ∧
    cr.w.change_value = chg.value ∧
    cr.w.sk = input.pair.nullifier_key ∧
    cr.w.salt = input.pair.salt ∧
    cr.w.change_owner = chg.owner_key ∧
    cr.w.change_salt = chg.salt ∧
    (∀ r, rec = some r → cr.w.recipient_owner = r.owner_key ∧ cr.w.recipient_salt = r.salt) ∧
    cr.w.pair_occupied = input.pair.pair_leaf.second_occupied ∧
    cr.w.pair_inverse = input.pair.pair_leaf.second_occupancy_inverse ∧
    cr.w.pair_second = input.pair.pair_leaf.second_commitment ∧
    cr.p.transfer = rec.isSome ∧
    cr.p.asset = asset ∧
    cr.p.next_pair_index = snapshot.next_pair_index ∧
    (∀ j < 24, cr.w.bits[j]! = 0#u32 ∨ cr.w.bits[j]! = 1#u32) ∧
    pathOfRW cr.w = absPath input ∧
    (∀ j < 24, ∀ i < 8, ((cr.w.sibs[j]!)[i]!).val < 2147483647) ∧
    (∀ l < 20, ∀ i < 8, ((cr.p.frontier[l]!)[i]!).val < 2147483647) ∧
    (∀ l : Fin 20, absDigestPA (cr.p.frontier[l.val]!) = absDigestPA (snapshot.frontier[l.val]!)) ∧
    (∀ l < 20, ∀ i < 8, ((cr.p.empty[l]!)[i]!).val < 2147483647) ∧
    (∀ l : Fin 20, absDigestPA (cr.p.empty[l.val]!) = AspisR1.AppendNode.frozenEmpty l.castSucc) := by
  have hnew' := hnew
  unfold CopyRecords.new at hnew'
  obtain ⟨⟨w0, p0⟩, hrec_ok, hcr_ok⟩ := I1.bind_returns _ _ _ hnew'
  have hcr_eq : cr = { w := w0, p := p0 } := (Result.ok_injective hcr_ok).symm
  subst hcr_eq
  dsimp only
  have hrf := records_facts input out_value rec chg snapshot asset w0 p0 hrec_ok
  obtain ⟨hfc_can, hsc_can, hmb_can, hsr_can, hfr_can⟩ :=
    forest_witness_canonical_facts input rec chg snapshot asset hcanon
  -- Extract `pair_empty_roots` from `records`
  have hrec_unfold := hrec_ok
  unfold pair_forest_copy_builder.records at hrec_unfold
  obtain ⟨_, _, hrec_unfold⟩ := I1.bind_returns _ _ _ hrec_unfold
  obtain ⟨_, _, hrec_unfold⟩ := I1.bind_returns _ _ _ hrec_unfold
  obtain ⟨empty, hempty, _⟩ := I1.bind_returns _ _ _ hrec_unfold
  obtain ⟨cr', hnew', hv_in, hv_out, hv_chg, hpo, hpi, htr, hass, hnpi, hbits_spec, hsibs_spec, hfr_spec, hemp_spec⟩ :=
    copy_records_new_spec input out_value rec chg snapshot asset empty hempty
  have hcr_eq' : ({ w := w0, p := p0 } : CopyRecords) = cr' :=
    Result.ok_injective (hnew.symm.trans hnew')
  have hw_eq : w0 = cr'.w := congrArg CopyRecords.w hcr_eq'
  have hp_eq : p0 = cr'.p := congrArg CopyRecords.p hcr_eq'
  have hpair_sec : w0.pair_second = input.pair.pair_leaf.second_commitment := by
    have hr2 := hrec_ok
    unfold pair_forest_copy_builder.records at hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨a4, ha4, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    obtain ⟨_, _, hr2⟩ := I1.bind_returns _ _ _ hr2
    have he := congrArg Prod.fst (Result.ok_injective hr2)
    cases he
    exact raw_eq _ _ ha4
  have hbits01 : ∀ j < 24, w0.bits[j]! = 0#u32 ∨ w0.bits[j]! = 1#u32 := by
    intro j hj
    rw [← arr_get_val'', hw_eq, hbits_spec j hj]
    unfold recBitSpec
    split_ifs <;> simp
  have hpath_eq : pathOfRW w0 = absPath input := by
    funext idx
    unfold pathOfRW absPath
    have hb_eq : (w0.bits[idx.val]! != 0#u32) =
        if idx.val = 0 then input.pair.selected_second
        else if idx.val ≤ 20 then Nat.testBit input.pair.membership.index.val (idx.val - 1)
        else input.super_root_directions[idx.val - 21]! := by
      rw [← arr_get_val'', hw_eq, hbits_spec idx.val idx.isLt]
      unfold recBitSpec
      by_cases h0 : idx.val = 0
      · rw [if_pos h0, if_pos h0]; cases input.pair.selected_second <;> rfl
      · rw [if_neg h0, if_neg h0]
        by_cases h20 : idx.val ≤ 20
        · rw [if_pos h20, if_pos h20, Nat.testBit_eq_decide_div_mod_eq]
          have hmod : (input.pair.membership.index.val / 2 ^ (idx.val - 1)) % 2 = 0 ∨
              (input.pair.membership.index.val / 2 ^ (idx.val - 1)) % 2 = 1 := by omega
          rcases hmod with hm0 | hm1
          · simp [hm0]
          · simp [hm1]
        · rw [if_neg h20, if_neg h20, arr_get_val'']
          cases input.super_root_directions[idx.val - 21]! <;> rfl
    have hs_eq : absDigestPA (w0.sibs[idx.val]!) =
        if idx.val = 0 then
          absDigestPA (if input.pair.selected_second then input.pair.pair_leaf.first_commitment
            else input.pair.pair_leaf.second_commitment)
        else if idx.val ≤ 20 then absDigestPA (input.pair.membership.siblings[idx.val - 1]!)
        else absDigestPA (input.super_root_siblings[idx.val - 21]!) := by
      have hsj := hrf.2.2.2.2.2.2.2.2.2.2.2.2.2 idx.val idx.isLt
      by_cases h0 : idx.val = 0
      · rw [if_pos h0, hsj.1 h0]
      · rw [if_neg h0]
        by_cases h20 : idx.val ≤ 20
        · rw [if_pos h20, hsj.2.1 (by omega) h20]
        · rw [if_neg h20, hsj.2.2 (by omega) idx.isLt]
    by_cases h0 : idx.val = 0
    · rw [if_pos h0] at hb_eq hs_eq ⊢; exact Prod.ext hb_eq hs_eq
    · rw [if_neg h0] at hb_eq hs_eq ⊢
      by_cases h20 : idx.val ≤ 20
      · rw [if_pos h20] at hb_eq hs_eq ⊢; exact Prod.ext hb_eq hs_eq
      · rw [if_neg h20] at hb_eq hs_eq ⊢; exact Prod.ext hb_eq hs_eq
  have hsib_lt : ∀ j < 24, ∀ i < 8, ((w0.sibs[j]!)[i]!).val < 2147483647 := by
    intro j hj i hi
    have hsj := hrf.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
    by_cases h0 : j = 0
    · rw [hsj.1 h0]
      cases input.pair.selected_second
      · exact hsc_can i hi
      · exact hfc_can i hi
    · by_cases h20 : j ≤ 20
      · rw [hsj.2.1 (by omega) h20]
        exact hmb_can (j - 1) (by omega) i hi
      · rw [hsj.2.2 (by omega) hj]
        exact hsr_can (j - 21) (by omega) i hi
  have hfr_abs : ∀ l : Fin 20, absDigestPA (p0.frontier[l.val]!) = absDigestPA (snapshot.frontier[l.val]!) := by
    intro l; funext i
    unfold absDigestPA absM31PA
    rw [← arr_get_val'' p0.frontier l.val, ← arr_get_val'' (p0.frontier.val[l.val]!) i.val, hp_eq,
      hfr_spec l.val l.isLt i.val i.isLt, arr_get_val'', arr_get_val'']
  have hfr_lt : ∀ l < 20, ∀ i < 8, ((p0.frontier[l]!)[i]!).val < 2147483647 := by
    intro l hl i hi
    rw [← arr_get_val'' p0.frontier l, ← arr_get_val'' (p0.frontier.val[l]!) i, hp_eq,
      hfr_spec l hl i hi, arr_get_val'', arr_get_val'']
    have h8 : (snapshot.frontier[l]!).val.length = 8 := by simpa using (snapshot.frontier[l]!).property
    have hi_len : i < (snapshot.frontier[l]!).val.length := by omega
    have hmem : (snapshot.frontier[l]!)[i]! ∈ (snapshot.frontier[l]!).val := by
      rw [← arr_get_val'' (snapshot.frontier[l]!) i, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hi_len, Option.getD_some]
      exact List.getElem_mem hi_len
    exact hfr_can ⟨l, hl⟩ _ hmem
  have hemp_lit := I2.pair_empty_roots_literal29 platformWord_holds empty hempty
  have hemp_lt : ∀ l < 20, ∀ i < 8, ((p0.empty[l]!)[i]!).val < 2147483647 := by
    intro l hl i hi
    rw [← arr_get_val'' p0.empty l, ← arr_get_val'' (p0.empty.val[l]!) i, hp_eq,
      hemp_spec l hl i hi, arr_get_val'', arr_get_val'', hemp_lit l hl]
    exact I2.empty_table_canon29 l hl i hi
  have hemp_abs : ∀ l : Fin 20, absDigestPA (p0.empty[l.val]!) = AspisR1.AppendNode.frozenEmpty l.castSucc := by
    intro l
    rw [← empty_table_eq_frozenEmpty l]
    funext i
    unfold absDigestPA absM31PA
    rw [← arr_get_val'' p0.empty l.val, ← arr_get_val'' (p0.empty.val[l.val]!) i.val, hp_eq,
      hemp_spec l.val l.isLt i.val i.isLt, arr_get_val'', arr_get_val'', hemp_lit l.val l.isLt]
  exact ⟨hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hrf.2.2.2.2.1, hrf.2.2.2.2.2.1,
    hrf.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.1, by rw [hw_eq, hpo], by rw [hw_eq, hpi], hpair_sec,
    hrf.2.2.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.2.2.1, hrf.2.2.2.2.2.2.2.2.2.2.1,
    hbits01, hpath_eq, hsib_lt, hfr_lt, hfr_abs, hemp_lt, hemp_abs⟩

/-- Helper: prove 3-block note sponge chain (`h0, h0+1, h0+2` with `h0 ∈ {1, 27, 30}`) matches
`HonestHashChain.trace (spongeInit 0x4153_0003 18) (noteChunks own val asset salt)`. -/
private theorem note_sponge_3blocks
    (w : RW) (p : RP) (h0 : Nat) (hh0 : h0 = 1 ∨ h0 = 27 ∨ h0 = 30)
    (htr_if27 : h0 = 27 → p.transfer = true)
    (own : R0P.Digest M31Exact) (val : M31Exact) (salt : R0P.Digest M31Exact)
    (hch0 : ∀ ch, schunk w p (Usize.ofNatCore h0 (by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge; rw [UScalar.size_def] at hsz; omega)) = ok ch →
      absDigestPA ch = own)
    (hch1 : ∀ ch, schunk w p (Usize.ofNatCore (h0 + 1) (by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge; rw [UScalar.size_def] at hsz; omega)) = ok ch →
      absDigestPA ch = AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt 1)
    (hch2 : ∀ ch, schunk w p (Usize.ofNatCore (h0 + 2) (by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge; rw [UScalar.size_def] at hsz; omega)) = ok ch →
      absDigestPA ch = AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt 2)
    (j : Fin 3) (blk : Array U32 256#usize)
    (hblk : rust_writer_chain w p (Usize.ofNatCore (h0 + j.val) (by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge; rw [UScalar.size_def] at hsz; omega)) = ok blk)
    (r : Fin 16) (c : Fin 16) :
    absM31PA (blk.val[r.val * 16 + c.val]!) =
      R0P.poseidonState
        (AspisRefine.HonestHashChain.trace (R0P.spongeInit (0x4153_0003 : M31Exact) 18)
          (AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt))
        (j.castLE (by omega)) r c := by
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
  rw [UScalar.size_def] at hsz
  set hu : Usize := Usize.ofNatCore (h0 + j.val) (by omega)
  have hnot_node : isNodeBlock hu.val = false := by
    unfold isNodeBlock
    change decide ((4 ≤ h0 + j.val ∧ h0 + j.val ≤ 24) ∨ (33 ≤ h0 + j.val ∧ h0 + j.val ≤ 56)) = false
    rw [decide_eq_false_iff_not]; rcases hh0 with rfl | rfl | rfl <;> omega
  have hnot_zero : isZeroBlock p.transfer hu.val = false := by
    unfold isZeroBlock
    rcases hh0 with rfl | rfl | rfl
    · fin_cases j <;> simp [hu]
    · simp [htr_if27 rfl]
    · fin_cases j <;> simp [hu]
  apply sponge_block_eq_hashChain w p hu blk hblk hnot_node hnot_zero
    (R0P.spongeInit (0x4153_0003 : M31Exact) 18)
    (AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt) (j.castLE (by omega))
  · -- pre
    intro pre hpre
    fin_cases j
    · -- j = 0: init_note
      rcases hh0 with rfl | rfl | rfl
      all_goals
        unfold sponge_pre at hpre
        exact init_note_abs pre hpre
    · -- j = 1: sponge_step init_note ch0 8
      rcases hh0 with rfl | rfl | rfl
      all_goals
        unfold sponge_pre at hpre
        obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨ch0, hch0_ok, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨len0, hlen0, hpre⟩ := I1.bind_returns _ _ _ hpre
        have hlen0' : len0 = 8#usize := by unfold sclen at hlen0; exact (Result.ok_injective hlen0).symm
        subst hlen0'
        rw [(sponge_step_abs s0 ch0 8#usize pre hpre).2, init_note_abs s0 hs0]
        change R0P.spongeStep _ (fun i : Fin 8 => if i.val < 8 then absM31PA (ch0[i.val]!) else 0) =
          R0P.spongeStep _ (AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt 0)
        congr 1; funext i
        rw [if_pos i.isLt]
        exact congrFun (hch0 ch0 hch0_ok) i
    · -- j = 2: sponge_step (sponge_step init_note ch0 8) ch1 8
      rcases hh0 with rfl | rfl | rfl
      all_goals
        unfold sponge_pre at hpre
        obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨ch0, hch0_ok, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨len0, hlen0, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨s1, hs1, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨ch1, hch1_ok, hpre⟩ := I1.bind_returns _ _ _ hpre
        obtain ⟨len1, hlen1, hpre⟩ := I1.bind_returns _ _ _ hpre
        have hlen0' : len0 = 8#usize := by unfold sclen at hlen0; exact (Result.ok_injective hlen0).symm
        have hlen1' : len1 = 8#usize := by unfold sclen at hlen1; exact (Result.ok_injective hlen1).symm
        subst hlen0' hlen1'
        rw [(sponge_step_abs s1 ch1 8#usize pre hpre).2,
            (sponge_step_abs s0 ch0 8#usize s1 hs1).2, init_note_abs s0 hs0]
        change R0P.spongeStep (R0P.spongeStep _ _) _ =
          R0P.spongeStep (R0P.spongeStep _ (AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt 0))
            (AspisRefine.HonestHashChain.noteChunks own val (absM31PA p.asset) salt 1)
        congr 1
        · congr 1; funext i; rw [if_pos (show i.val < (8#usize).val from i.isLt)]; exact congrFun (hch0 ch0 hch0_ok) i
        · funext i; rw [if_pos (show i.val < (8#usize).val from i.isLt)]; exact congrFun (hch1 ch1 hch1_ok) i
  · -- ch
    intro ch hch
    fin_cases j
    · exact hch0 ch hch
    · exact hch1 ch hch
    · exact hch2 ch hch
  · -- tail
    intro len hlen i hi
    fin_cases j
    · have hlen' : len = 8#usize := by
        rcases hh0 with rfl | rfl | rfl <;> (unfold sclen at hlen; exact (Result.ok_injective hlen).symm)
      subst hlen'; change 8 ≤ i.val at hi; omega
    · have hlen' : len = 8#usize := by
        rcases hh0 with rfl | rfl | rfl <;> (unfold sclen at hlen; exact (Result.ok_injective hlen).symm)
      subst hlen'; change 8 ≤ i.val at hi; omega
    · have hlen' : len = 2#usize := by
        rcases hh0 with rfl | rfl | rfl <;> (unfold sclen at hlen; exact (Result.ok_injective hlen).symm)
      subst hlen'; exact note_chunk2_tail_zero own val (absM31PA p.asset) salt i hi

/-- **Core 16×1024 Trace Equality for WITHDRAWAL**:
For any compiled withdrawal meeting the wallet sentinel check, every cell `(c, b)` (`c : Fin 16`,
`b : Fin 1024`) of `compiled.semantic_c1.c1` equals G32's `NonVacuityW12.honestTrace` under `absM31PA`. -/
theorem compiled_c1_eq_honestTrace_withdrawal
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwh : AspisRefine.PublicWitnessW14.WalletHonest20
      (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust)) :
    ∀ (c : Fin 16) (b : Fin 1024),
      absM31PA ((compiled.semantic_c1.c1.val[c.val]!).val[b.val]!) =
        AspisRefine.NonVacuityW12.honestTrace
          (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust)
          hwh.1 (c.castAdd 13) b := by
  have ⟨hin0, hinlt, hamt0, hamtlt, hchglt, hflt, hfee, hcons, hpool, hdom, hdest,
      hnul_c, hass_c, hchg_c, hspend, hcanon, lane_anchor, hcf⟩ :=
    compile_withdrawal_checks p w_rust ctx s compiled h
  obtain ⟨cr, pt, hnew, hparts, hpt_len, hc1_cells⟩ :=
    compile_forest_extract w_rust.input p.amount none w_rust.change
      { anchor := p.anchor_root, nullifier := p.nullifier,
        recipient_commitment := none, change_commitment := p.change_commitment, asset := p.asset_id }
      lane_anchor s compiled hcf
  have ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, _, hwpo, hwpi, hwps,
      hptr, hpass, hpnpi, hbits01, hpath_eq, hsib_lt, hfr_lt, hfr_abs, hemp_lt, hemp_abs⟩ :=
    copy_records_all_facts w_rust.input p.amount none w_rust.change s p.asset_id cr hnew hcanon
  have hptr_false : cr.p.transfer = false := hptr
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
  rw [UScalar.size_def] at hsz
  -- Unfold honestTrace to traceG g
  set x := pubOfWithdrawal p compiled
  set w := absWitnessWithdrawal p w_rust
  have hv_w : x.variant = .withdrawal := rfl
  have hht : AspisRefine.NonVacuityW12.honestTrace x w hwh.1 =
      traceG (AspisRefine.HonestSpend.ofSpend x w hwh.1.1.1.1 hv_w) := by
    unfold AspisRefine.NonVacuityW12.honestTrace
    split
    · rfl
    · rename_i hne; rw [hv_w] at hne; cases hne
  rw [hht]
  set g := AspisRefine.HonestSpend.ofSpend x w hwh.1.1.1.1 hv_w
  -- Key field equalities between `g` and `cr.w` / `cr.p`
  have hg_in : g.v.input = cr.w.input_value.val := by
    change (absVal30 w_rust.input.pair.value).val = _; rw [absVal30_val _ hinlt, hwin]
  have hg_out : g.v.output = cr.w.output_value.val := by
    change (absVal30 p.amount).val = _; rw [absVal30_val _ hamtlt, hwout]
  have hg_chg : g.v.change = cr.w.change_value.val := by
    change (absVal30 w_rust.change.value).val = _; rw [absVal30_val _ hchglt, hwchg]
  have hg_sk : g.d.sk = absDigestPA cr.w.sk := by rw [hwsk]; rfl
  have hg_salt : g.d.salt = absDigestPA cr.w.salt := by rw [hwsalt]; rfl
  have hg_chgo : g.d.changeOwner = absDigestPA cr.w.change_owner := by rw [hwchgo]; rfl
  have hg_chgs : g.d.changeSalt = absDigestPA cr.w.change_salt := by rw [hwchgs]; rfl
  have hg_asset : g.d.asset = absM31PA cr.p.asset := by rw [hpass]; rfl
  have hg_path : g.path = pathOfRW cr.w := hpath_eq.symm
  have hps_snap : compiled.public_statement.live_snapshot = s :=
    I2.compile_snapshot12 _ _ _ _ _ _ _ _ hcf
  have hg_npi : (AspisRefine.HonestSpend.seedG g).nextPairIndex = cr.p.next_pair_index.val := by
    change x.nextPairIndex = _; rw [hpnpi]
    simp [x, pubOfWithdrawal, hps_snap, SemanticPublicWire.toPublic, withdrawalWire,
      trLatePublic, trLiveSnapshot, absIndex]
  have hg_fr : ∀ l : Fin 20, (AspisRefine.HonestSpend.seedG g).snapshotFrontier l =
      absDigestPA (cr.p.frontier[l.val]!) := by
    intro l
    rw [hfr_abs l]
    change x.snapshotFrontier l = _
    funext i
    have h20 : s.frontier.val.length = 20 := by simpa using s.frontier.property
    have h8 : (s.frontier[l.val]!).val.length = 8 := by simpa using (s.frontier[l.val]!).property
    have hl : l.val < s.frontier.val.length := by have := l.isLt; omega
    have hi : i.val < (s.frontier.val[l.val]'hl).val.length := by
      have h8' : (s.frontier.val[l.val]'hl).val.length = 8 := by simpa using (s.frontier.val[l.val]'hl).property
      have := i.isLt; omega
    simp only [x, pubOfWithdrawal, hps_snap, SemanticPublicWire.toPublic, withdrawalWire,
      trLatePublic, trLiveSnapshot, absFrontier, absDigest, arrayAt, absDigestPA, absM31PA,
      Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, Option.getD_some, List.getElem?_eq_getElem hi]
    rfl
  -- Extract parts_read
  obtain ⟨_, hblocks, cur, left, right, hpa, hwp⟩ := I2.parts_read platformWord_holds cr.w cr.p pt hparts
  -- Extract input_leaf_r and out_pair_r from path_arrays and parts
  have hleaf_ok : ∃ leaf, input_leaf_r cr.w cr.p = ok leaf := by
    have h0 := I2.path_arrays_current_read cr.w cr.p cur left right hpa 0#usize (by simp)
    unfold tree_cur_r at h0; rw [if_pos rfl] at h0; exact ⟨cur[0]!, h0⟩
  obtain ⟨leaf, hleaf⟩ := hleaf_ok
  have hleaf_abs : absDigestPA leaf = AspisRefine.HonestSpend.inputCommitmentF g.d g.f g.v := by
    rw [(note_digest_r_input_abs cr.w cr.p leaf hleaf).2, ← hg_sk, ← hg_asset, ← hg_salt]
    change R0P.noteCommitment (R0P.ownerKey g.d.sk) (cr.w.input_value.val : M31Exact) g.d.asset g.d.salt = _
    rw [← hg_in]; rfl
  have hchg_ok : ∃ chgd, change_dr cr.w cr.p = ok chgd := by
    have hb33 := hblocks 33#usize (by simp)
    unfold rust_writer_chain at hb33
    rw [node_kind_spec 33#usize, show isNodeBlock (33#usize).val = true by decide, bind_ok] at hb33
    simp only [↓reduceIte] at hb33
    obtain ⟨⟨l33, r33⟩, hch33, _⟩ := I1.bind_returns _ _ _ hb33
    unfold children at hch33
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hptr_false, if_neg (by decide)] at hch33
    obtain ⟨chgd, hchgd, _⟩ := I1.bind_returns _ _ _ hch33
    exact ⟨chgd, hchgd⟩
  obtain ⟨chgd, hchgd⟩ := hchg_ok
  have hchgd_abs : absDigestPA chgd = AspisRefine.HonestSpend.changeF g.d g.f g.v := by
    rw [(change_dr_abs cr.w cr.p chgd hchgd).2, ← hg_chgo, ← hg_asset, ← hg_chgs]
    change R0P.noteCommitment g.d.changeOwner (cr.w.change_value.val : M31Exact) g.d.asset g.d.changeSalt = _
    rw [← hg_chg]; rfl
  have hop_ok : ∃ op, out_pair_r cr.w cr.p = ok op := by
    have hb34 := hblocks 34#usize (by simp)
    unfold rust_writer_chain at hb34
    rw [node_kind_spec 34#usize, show isNodeBlock (34#usize).val = true by decide, bind_ok] at hb34
    simp only [↓reduceIte] at hb34
    obtain ⟨⟨_, _⟩, hch34, _⟩ := I1.bind_returns _ _ _ hb34
    unfold children at hch34
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_pos (by decide), if_pos (by decide)] at hch34
    simp only [lift, bind_ok] at hch34
    have hcast0 : UScalar.cast .U32 (Usize.wrapping_sub 34#usize 34#usize) = 0#u32 := by
      have hsub : Usize.wrapping_sub 34#usize 34#usize = 0#usize := by
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq]
        have hsz' : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
        change (34 + (UScalar.size .Usize - 34)) % UScalar.size .Usize = 0
        rw [show 34 + (UScalar.size .Usize - 34) = UScalar.size .Usize by omega, Nat.mod_self]
      rw [hsub]
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    rw [hcast0] at hch34
    obtain ⟨op, hop, _⟩ := I1.bind_returns _ _ _ hch34
    unfold app_cur_r at hop; rw [if_pos rfl] at hop
    exact ⟨op, hop⟩
  obtain ⟨op, hop⟩ := hop_ok
  have ⟨hop_lt, hop_abs⟩ := out_pair_r_withdrawal_abs cr.w cr.p chgd op hptr_false hchgd hop
  have hop_eq_model : absDigestPA op = AspisRefine.HonestSpend.outputPairF g.d g.f g.v := by
    rw [hop_abs, hchgd_abs]; rfl
  -- Main case split on row `b : Fin 1024`
  intro c b
  unfold absM31PA
  rw [(hc1_cells c.val c.isLt).2 b.val b.isLt]
  by_cases hb912 : b.val < 912
  · -- Poseidon blocks 0..56
    have hno_fee : feeBitOf 1008 b.val c.val = none := by unfold feeBitOf; split_ifs <;> first | rfl | omega
    unfold compiledCellVal copyCellSpec
    rw [hno_fee]; dsimp only
    rw [if_pos c.isLt, if_pos hb912]
    set blkIdx : Fin 57 := ⟨b.val / 16, by omega⟩
    set rIdx : Fin 16 := ⟨b.val % 16, Nat.mod_lt _ (by omega)⟩
    have hb_eq : b = R0P.poseidonBlockRow blkIdx rIdx := Fin.ext (by dsimp [R0P.poseidonBlockRow, blkIdx, rIdx]; omega)
    have hdiv_eq : b.val / 16 = blkIdx.val := rfl
    have hmod_eq : b.val % 16 = rIdx.val := rfl
    rw [hdiv_eq, hmod_eq, hb_eq]
    -- Rewrite RHS as poseidonState (traceG g) blkIdx rIdx c
    change absM31PA ((pt.blocks.val[blkIdx.val]!).val[rIdx.val * 16 + c.val]!) =
      R0P.poseidonState (traceG g) blkIdx rIdx c
    by_cases h0 : blkIdx.val = 0
    · -- Block 0: owner key
      have hb0 : blkIdx = 0 := Fin.ext h0
      rw [hb0, owner_readG g rIdx]
      have hblk0 := hblocks 0#usize (by simp)
      exact sponge_block_eq_hashChain cr.w cr.p 0#usize _ hblk0 (by decide) (by simp [isZeroBlock])
        (R0P.spongeInit (0x4153_0001 : M31Exact) 8) (fun _ => g.d.sk) 0
        (fun pre hpre => by unfold sponge_pre at hpre; exact init_owner_abs pre hpre)
        (fun ch hch => by unfold schunk at hch; rw [← (Result.ok_injective hch), hg_sk])
        (fun len hlen i hi => by
          have hlen' : len = 8#usize := by unfold sclen at hlen; exact (Result.ok_injective hlen).symm
          subst hlen'; change 8 ≤ i.val at hi; omega) rIdx c
    · by_cases h13 : 1 ≤ blkIdx.val ∧ blkIdx.val < 4
      · -- Blocks 1..3: input note
        set j : Fin 3 := ⟨blkIdx.val - 1, by omega⟩
        have hbj : blkIdx = ⟨1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hbj, input_readG g j rIdx]
        have hblk := hblocks (Usize.ofNatCore (1 + j.val) (by omega)) (by change 1 + j.val < 57; omega)
        have hblk' := note_sponge_3blocks cr.w cr.p 1 (Or.inl rfl) (by omega)
          (R0P.ownerKey g.d.sk) (g.v.input : M31Exact) g.d.salt
          (fun ch hch => by unfold schunk at hch; rw [(owner_d_abs cr.w ch hch).2, ← hg_sk])
          (fun ch hch => by
            unfold schunk at hch
            rw [note_c2r_abs _ _ _ ch hch (R0P.ownerKey g.d.sk), ← hg_salt]
            congr 1; exact congrArg (fun n : Nat => (n : M31Exact)) hg_in.symm)
          (fun ch hch => by unfold schunk at hch; rw [note_c3r_abs _ ch hch, ← hg_salt])
          j _ hblk rIdx c
        simpa only [hg_asset, usize_ofNatCore_val] using hblk'
      · by_cases h25 : 25 ≤ blkIdx.val ∧ blkIdx.val < 27
        · -- Blocks 25..26: nullifier
          generalize hj_eq : (⟨blkIdx.val - 25, by omega⟩ : Fin 2) = j
          have hbj : blkIdx = ⟨25 + j.val, by omega⟩ := Fin.ext (by
            have hval : blkIdx.val - 25 = j.val := congrArg Fin.val hj_eq
            dsimp; omega)
          rw [hbj, nullifier_readG g j rIdx]
          have hblk := hblocks (Usize.ofNatCore (25 + j.val) (by omega)) (by change 25 + j.val < 57; omega)
          rw [usize_ofNatCore_val] at hblk
          apply sponge_block_eq_hashChain cr.w cr.p (Usize.ofNatCore (25 + j.val) (by omega)) _ hblk
            (by unfold isNodeBlock; change decide ((4 ≤ 25 + j.val ∧ 25 + j.val ≤ 24) ∨ (33 ≤ 25 + j.val ∧ 25 + j.val ≤ 56)) = false; rw [decide_eq_false_iff_not]; omega)
            (by unfold isZeroBlock; fin_cases j <;> simp)
          · intro pre hpre
            fin_cases j
            · unfold sponge_pre at hpre; exact init_nul_abs pre hpre
            · unfold sponge_pre at hpre
              obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
              obtain ⟨ch0, hch0, hpre⟩ := I1.bind_returns _ _ _ hpre
              obtain ⟨len0, hlen0, hpre⟩ := I1.bind_returns _ _ _ hpre
              have hlen0' : len0 = 8#usize := by unfold sclen at hlen0; exact (Result.ok_injective hlen0).symm
              subst hlen0'
              rw [(sponge_step_abs s0 ch0 8#usize pre hpre).2, init_nul_abs s0 hs0]
              unfold schunk at hch0
              have heq := Result.ok_injective hch0; subst heq
              congr 1; funext i; rw [if_pos (show i.val < (8#usize).val from i.isLt), hg_sk]; rfl
          · intro ch hch
            fin_cases j
            · unfold schunk at hch; rw [← Result.ok_injective hch, hg_sk]; rfl
            · unfold schunk at hch; rw [← Result.ok_injective hch, hg_salt]; rfl
          · intro len hlen i hi
            have hlen' : len = 8#usize := by
              fin_cases j <;> (unfold sclen at hlen; exact (Result.ok_injective hlen).symm)
            subst hlen'; change 8 ≤ i.val at hi; omega
        · by_cases h27 : 27 ≤ blkIdx.val ∧ blkIdx.val < 30
          · -- Blocks 27..29 (withdrawal): zero blocks!
            have h27' : blkIdx.val = 27 ∨ blkIdx.val = 28 ∨ blkIdx.val = 29 := by omega
            have hm27 := CpLink.honestTrace_withdrawal_blocks_27_29 x w hv_w hwh.1 blkIdx h27' rIdx c
            rw [hht] at hm27
            change _ = traceG g (c.castAdd 13) (R0P.poseidonBlockRow blkIdx rIdx)
            rw [hm27]
            have hblk := hblocks (Usize.ofNatCore blkIdx.val (by omega)) (by change blkIdx.val < 57; exact blkIdx.isLt)
            exact zero_block_eq_zeroStates cr.w cr.p _ _ hblk
              (by unfold isNodeBlock; change decide ((4 ≤ blkIdx.val ∧ blkIdx.val ≤ 24) ∨ (33 ≤ blkIdx.val ∧ blkIdx.val ≤ 56)) = false; rw [decide_eq_false_iff_not]; omega)
              (by unfold isZeroBlock; rw [hptr_false]; rcases h27' with h' | h' | h' <;> simp [h'])
              rIdx c
          · by_cases h30 : 30 ≤ blkIdx.val ∧ blkIdx.val < 33
            · -- Blocks 30..32: change note
              set j : Fin 3 := ⟨blkIdx.val - 30, by omega⟩
              have hbj : blkIdx = ⟨30 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
              rw [hbj, change_readG g j rIdx]
              have hblk := hblocks (Usize.ofNatCore (30 + j.val) (by omega)) (by change 30 + j.val < 57; omega)
              have hblk' := note_sponge_3blocks cr.w cr.p 30 (Or.inr (Or.inr rfl)) (by omega)
                g.d.changeOwner (g.v.change : M31Exact) g.d.changeSalt
                (fun ch hch => by unfold schunk at hch; rw [← Result.ok_injective hch, hg_chgo])
                (fun ch hch => by
                  unfold schunk at hch
                  rw [note_c2r_abs _ _ _ ch hch g.d.changeOwner, ← hg_chgs]
                  congr 1; exact congrArg (fun n : Nat => (n : M31Exact)) hg_chg.symm)
                (fun ch hch => by unfold schunk at hch; rw [note_c3r_abs _ ch hch, ← hg_chgs])
                j _ hblk rIdx c
              simpa only [hg_asset, usize_ofNatCore_val] using hblk'
            · by_cases h33 : blkIdx.val = 33
              · -- Block 33: output pair `(change, 0)`
                have hb33 : blkIdx = 33 := Fin.ext h33
                rw [hb33, append_readG g 33 (by decide) rIdx]
                unfold AspisRefine.HonestAppendTrace.traceG
                rw [nodeTrace_cell_eq _ _ _ _ 33 (by unfold R0P.ScheduleNode; omega) rIdx c
                  (fun hr13 => linkedTraceG_zero_poseidon_tail g 33 rIdx hr13 c)]
                have hblk := hblocks 33#usize (by simp)
                apply node_block_eq_nodeStates cr.w cr.p 33#usize _ hblk (by decide)
                intro l_arr r_arr hch33
                unfold children at hch33
                rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hptr_false, if_neg (by decide)] at hch33
                obtain ⟨chgd', hchgd', hch33⟩ := I1.bind_returns _ _ _ hch33
                have hce : chgd' = chgd := Result.ok_injective (hchgd'.symm.trans hchgd)
                rw [hce] at hch33
                have hpair := Result.ok_injective hch33
                have hl_eq : l_arr = chgd := (congrArg Prod.fst hpair).symm
                have hr_eq : r_arr = ZERO8 := (congrArg Prod.snd hpair).symm
                rw [hl_eq, hr_eq]
                refine ⟨hchgd_abs, ?_, ?_⟩
                · funext i; unfold absDigestPA absM31PA ZERO8 AspisRefine.HonestAppendTrace.rightG
                  simp only [show ¬ (34 ≤ (33 : Fin 57).val ∧ (33 : Fin 57).val < 54) by decide, ↓reduceDIte,
                    ← arr_get_val'', Array.repeat_val, List.getElem!_eq_getElem?_getD,
                    List.getElem?_replicate, show i.val < (8#usize).val from i.isLt, ↓reduceIte, Option.getD_some]
                  rfl
                · intro i hi; unfold ZERO8
                  simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD,
                    List.getElem?_replicate, show i < (8#usize).val from hi, ↓reduceIte, Option.getD_some]
                  decide
              · by_cases h34 : 34 ≤ blkIdx.val ∧ blkIdx.val < 54
                · -- Blocks 34..53: 20 append nodes
                  rw [append_readG g blkIdx (by omega) rIdx]
                  unfold AspisRefine.HonestAppendTrace.traceG
                  rw [nodeTrace_cell_eq _ _ _ _ blkIdx (by unfold R0P.ScheduleNode; omega) rIdx c
                    (fun hr13 => linkedTraceG_zero_poseidon_tail g blkIdx rIdx hr13 c)]
                  have hblk := hblocks (Usize.ofNatCore blkIdx.val (by omega)) (by change blkIdx.val < 57; exact blkIdx.isLt)
                  apply node_block_eq_nodeStates cr.w cr.p _ _ hblk
                    (by unfold isNodeBlock; change decide ((4 ≤ blkIdx.val ∧ blkIdx.val ≤ 24) ∨ (33 ≤ blkIdx.val ∧ blkIdx.val ≤ 56)) = true; rw [decide_eq_true_eq]; omega)
                  intro l_arr r_arr hch_app
                  have hca := children_append_abs cr.w cr.p (AspisRefine.HonestSpend.seedG g)
                    op hop (fun i hi => by rw [arr_get_val'']; exact hop_lt i hi)
                    hg_npi hg_fr hfr_lt hemp_abs hemp_lt
                    (Usize.ofNatCore blkIdx.val (by omega)) h34.1 h34.2 l_arr r_arr hch_app
                  have hl_mod : AspisRefine.HonestAppendTrace.leftG g blkIdx =
                      if R0P.digestBitZero (AspisRefine.HonestSpend.seedG g) ⟨blkIdx.val - 34, by omega⟩
                      then AspisR1.AppendPath.pathPrefix (AspisRefine.HonestSpend.seedG g) (absDigestPA op) (blkIdx.val - 34)
                      else (AspisRefine.HonestSpend.seedG g).snapshotFrontier ⟨blkIdx.val - 34, by omega⟩ := by
                    rw [hop_eq_model]
                    unfold AspisRefine.HonestAppendTrace.leftG AspisRefine.HonestAppendTrace.currentG
                    rw [if_neg (by omega), dif_pos h34]; rfl
                  have hr_mod : AspisRefine.HonestAppendTrace.rightG g blkIdx =
                      if R0P.digestBitZero (AspisRefine.HonestSpend.seedG g) ⟨blkIdx.val - 34, by omega⟩
                      then AspisR1.AppendNode.frozenEmpty (Fin.castSucc ⟨blkIdx.val - 34, by omega⟩)
                      else AspisR1.AppendPath.pathPrefix (AspisRefine.HonestSpend.seedG g) (absDigestPA op) (blkIdx.val - 34) := by
                    rw [hop_eq_model]
                    unfold AspisRefine.HonestAppendTrace.rightG AspisRefine.HonestAppendTrace.currentG
                    rw [dif_pos h34]
                  exact ⟨hca.1.trans hl_mod.symm, hca.2.1.trans hr_mod.symm, hca.2.2⟩
                · -- Blocks 4..24 and 54..56: 24 membership nodes
                  have hmem : (4 ≤ blkIdx.val ∧ blkIdx.val < 25) ∨ 54 ≤ blkIdx.val := by omega
                  rw [membership_readG g blkIdx hmem rIdx]
                  unfold AspisRefine.HonestLinkedTrace.traceG AspisRefine.HonestMembershipTrace.trace
                  rw [nodeTrace_cell_eq _ _ _ _ blkIdx (by unfold R0P.ScheduleNode; omega) rIdx c
                    (fun hr13 => pathFill_zero_poseidon_tail _ _ _ blkIdx rIdx c (innerG_zero_poseidon_tail g blkIdx rIdx hr13 c))]
                  have hblk := hblocks (Usize.ofNatCore blkIdx.val (by omega)) (by change blkIdx.val < 57; exact blkIdx.isLt)
                  apply node_block_eq_nodeStates cr.w cr.p _ _ hblk
                    (by unfold isNodeBlock; change decide ((4 ≤ blkIdx.val ∧ blkIdx.val ≤ 24) ∨ (33 ≤ blkIdx.val ∧ blkIdx.val ≤ 56)) = true; rw [decide_eq_true_eq]; omega)
                  intro l_arr r_arr hch_mem
                  set lev : Fin 24 := AspisRefine.HonestMembershipTrace.level blkIdx
                  set levu : Usize := Usize.ofNatCore lev.val (by omega)
                  have hpn : I2.pathNode levu = Usize.ofNatCore blkIdx.val (by omega) := by
                    unfold I2.pathNode
                    rcases hmem with h424 | h54
                    · have hlv : lev.val = blkIdx.val - 4 := by
                        unfold lev AspisRefine.HonestMembershipTrace.level; rw [dif_pos h424]
                      rw [if_pos (by change lev.val ≤ 20; omega)]
                      apply UScalar.eq_of_val_eq
                      rw [uadd levu 4#usize (by change lev.val + 4 < 2 ^ 32; omega)]
                      change lev.val + 4 = blkIdx.val; omega
                    · have hlv : lev.val = 21 + (blkIdx.val - 54) := by
                        unfold lev AspisRefine.HonestMembershipTrace.level
                        rw [dif_neg (by omega), dif_pos h54]
                      rw [if_neg (by change ¬ lev.val ≤ 20; omega)]
                      apply UScalar.eq_of_val_eq
                      rw [uadd levu 33#usize (by change lev.val + 33 < 2 ^ 32; omega)]
                      change lev.val + 33 = blkIdx.val; omega
                  have hpcr := I2.path_children_read platformWord_holds cr.w cr.p cur left right hpa levu
                    (by change lev.val < 24; exact lev.isLt)
                  rw [hpn] at hpcr
                  have hpair := Result.ok_injective (hch_mem.symm.trans hpcr)
                  have hl_eq : l_arr = left.val[lev.val]! := by
                    rw [arr_get_val'']; exact congrArg Prod.fst hpair
                  have hr_eq : r_arr = right.val[lev.val]! := by
                    rw [arr_get_val'']; exact congrArg Prod.snd hpair
                  subst hl_eq hr_eq
                  have hpa_l := path_arrays_abs cr.w cr.p cur left right hpa leaf hleaf hsib_lt lev
                  refine ⟨?_, ?_, hpa_l.2.2.1⟩
                  · rw [hpa_l.2.2.2.2.1, hleaf_abs, ← hg_path]; rfl
                  · rw [hpa_l.2.2.2.2.2, hleaf_abs, ← hg_path]; rfl
  · -- Late rows: 912 ≤ b.val < 1024
    rw [late_readG g (c.castAdd 13) b (by omega)]
    by_cases hb1008 : b.val < 1008
    · -- Path rows 912..1007
      rw [path_rows_eq_model cr.w cr.p pt hparts leaf hleaf hbits01 hsib_lt c b (by omega) hb1008]
      unfold AspisRefine.HonestLinkedTrace.traceG AspisRefine.HonestMembershipTrace.trace
        AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inl (by omega)))]
      have hnot57 : ¬ b.val / 16 < 57 := by omega
      have hnotfull : ¬ R0P.ScheduleFull (AspisRefine.HonestSpend.statementG g).variant (b.val / 16) := by
        unfold R0P.ScheduleFull; omega
      have hnotnode : ¬ R0P.ScheduleNode (b.val / 16) := by unfold R0P.ScheduleNode; omega
      have hnotabs : ¬ R0P.ScheduleAbsorbs (AspisRefine.HonestSpend.statementG g).variant (b.val / 16) c.val := by
        unfold R0P.ScheduleAbsorbs; split_ifs <;> omega
      unfold AspisRefine.HonestScheduleTrace.seed AspisRefine.HonestNodeTrace.seed
      simp only [Fin.val_castAdd, c.isLt, ↓reduceDIte, hnotfull, hnotnode, hnotabs, hnot57,
        false_and, and_false, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> all_goals (
        rw [hleaf_abs, ← hg_path]
        unfold AspisRefine.HonestPathTrace.fill
        have hinner0 : AspisRefine.HonestLinkedTrace.innerG g (c.castAdd 13) b = 0 :=
          innerG_eq_zero_of_lt1008 g b hb1008 (by omega) (by omega) c
        split_ifs <;> first | rfl | exact hinner0.symm)
    · -- Value / occupancy / fee rows 1008..1023
      rw [AspisRefine.HonestLinkedTrace.late_readG g (c.castAdd 13) b (by omega)]
      exact aux_rows_eq_innerG cr.w cr.p pt hparts hptr_false (by rw [hwin]; exact hinlt)
        (by rw [hwin, hwout]; omega) (hbits01 0 (by omega)) g
        hg_in hg_out hg_chg (by rw [hwpo]; rfl) (by rw [hwpi]; rfl) (by rw [hwps]; rfl)
        (by rw [hg_path]; rfl) c b (by omega)

/-- **Core 16×1024 Trace Equality for PRIVATE TRANSFER**:
For any compiled private transfer meeting the wallet sentinel check, every cell `(c, b)` (`c : Fin 16`,
`b : Fin 1024`) of `compiled.semantic_c1.c1` equals G32's `NonVacuityW12.honestTrace` under `absM31PA`. -/
theorem compiled_c1_eq_honestTrace_transfer
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwh : AspisRefine.PublicWitnessW14.WalletHonest20
      (pubOfTransfer p compiled) (absWitnessTransfer w_rust)) :
    ∀ (c : Fin 16) (b : Fin 1024),
      absM31PA ((compiled.semantic_c1.c1.val[c.val]!).val[b.val]!) =
        AspisRefine.NonVacuityW12.honestTrace
          (pubOfTransfer p compiled) (absWitnessTransfer w_rust)
          hwh.1 (c.castAdd 13) b := by
  have ⟨hin0, hinlt, hrec0, hreclt, hchglt, hflt, hfee, hcons, hpool, hdom,
      hnul_c, hass_c, hrec_c, hchg_c, hspend, hcanon, lane_anchor, hcf⟩ :=
    compile_transfer_checks p w_rust ctx s compiled h
  obtain ⟨cr, pt, hnew, hparts, hpt_len, hc1_cells⟩ :=
    compile_forest_extract w_rust.input w_rust.recipient.value (some w_rust.recipient) w_rust.change
      { anchor := p.anchor_root, nullifier := p.nullifier,
        recipient_commitment := some p.recipient_commitment,
        change_commitment := p.change_commitment, asset := p.asset_id }
      lane_anchor s compiled hcf
  have ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, hwrec, hwpo, hwpi, hwps,
      hptr, hpass, hpnpi, hbits01, hpath_eq, hsib_lt, hfr_lt, hfr_abs, hemp_lt, hemp_abs⟩ :=
    copy_records_all_facts w_rust.input w_rust.recipient.value (some w_rust.recipient) w_rust.change
      s p.asset_id cr hnew hcanon
  have hptr_true : cr.p.transfer = true := hptr
  have ⟨hwreco, hwrecs⟩ := hwrec w_rust.recipient rfl
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
  rw [UScalar.size_def] at hsz
  set x := pubOfTransfer p compiled
  set w := absWitnessTransfer w_rust
  have hv_t : x.variant = .privateTransfer := rfl
  have hht : AspisRefine.NonVacuityW12.honestTrace x w hwh.1 =
      traceT (AspisRefine.HonestSpend.ofSpendT x w hwh.1.1.1 hv_t) := by
    unfold AspisRefine.NonVacuityW12.honestTrace
    split
    · rename_i hne; rw [hv_t] at hne; cases hne
    · rfl
  rw [hht]
  set g := AspisRefine.HonestSpend.ofSpendT x w hwh.1.1.1 hv_t
  have hg_in : g.v.input = cr.w.input_value.val := by
    change (absVal30 w_rust.input.pair.value).val = _; rw [absVal30_val _ hinlt, hwin]
  have hg_out : g.v.output = cr.w.output_value.val := by
    change (absVal30 w_rust.recipient.value).val = _; rw [absVal30_val _ hreclt, hwout]
  have hg_chg : g.v.change = cr.w.change_value.val := by
    change (absVal30 w_rust.change.value).val = _; rw [absVal30_val _ hchglt, hwchg]
  have hg_sk : g.d.sk = absDigestPA cr.w.sk := by rw [hwsk]; rfl
  have hg_salt : g.d.salt = absDigestPA cr.w.salt := by rw [hwsalt]; rfl
  have hg_reco : g.recipientOwner = absDigestPA cr.w.recipient_owner := by rw [hwreco]; rfl
  have hg_recs : g.recipientSalt = absDigestPA cr.w.recipient_salt := by rw [hwrecs]; rfl
  have hg_chgo : g.d.changeOwner = absDigestPA cr.w.change_owner := by rw [hwchgo]; rfl
  have hg_chgs : g.d.changeSalt = absDigestPA cr.w.change_salt := by rw [hwchgs]; rfl
  have hg_asset : g.d.asset = absM31PA cr.p.asset := by rw [hpass]; rfl
  have hg_path : g.path = pathOfRW cr.w := hpath_eq.symm
  have hps_snap : compiled.public_statement.live_snapshot = s :=
    I2.compile_snapshot12 _ _ _ _ _ _ _ _ hcf
  have hg_npi : (AspisRefine.HonestSpend.seedT g).nextPairIndex = cr.p.next_pair_index.val := by
    change x.nextPairIndex = _; rw [hpnpi]
    simp [x, pubOfTransfer, hps_snap, SemanticPublicWire.toPublic, transferWire,
      trLatePublic, trLiveSnapshot, absIndex]
  have hg_fr : ∀ l : Fin 20, (AspisRefine.HonestSpend.seedT g).snapshotFrontier l =
      absDigestPA (cr.p.frontier[l.val]!) := by
    intro l
    rw [hfr_abs l]
    change x.snapshotFrontier l = _
    funext i
    have h20 : s.frontier.val.length = 20 := by simpa using s.frontier.property
    have h8 : (s.frontier[l.val]!).val.length = 8 := by simpa using (s.frontier[l.val]!).property
    have hl : l.val < s.frontier.val.length := by have := l.isLt; omega
    have hi : i.val < (s.frontier.val[l.val]'hl).val.length := by
      have h8' : (s.frontier.val[l.val]'hl).val.length = 8 := by simpa using (s.frontier.val[l.val]'hl).property
      have := i.isLt; omega
    simp only [x, pubOfTransfer, hps_snap, SemanticPublicWire.toPublic, transferWire,
      trLatePublic, trLiveSnapshot, absFrontier, absDigest, arrayAt, absDigestPA, absM31PA,
      Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, Option.getD_some, List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨_, hblocks, cur, left, right, hpa, hwp⟩ := I2.parts_read platformWord_holds cr.w cr.p pt hparts
  have hleaf_ok : ∃ leaf, input_leaf_r cr.w cr.p = ok leaf := by
    have h0 := I2.path_arrays_current_read cr.w cr.p cur left right hpa 0#usize (by simp)
    unfold tree_cur_r at h0; rw [if_pos rfl] at h0; exact ⟨cur[0]!, h0⟩
  obtain ⟨leaf, hleaf⟩ := hleaf_ok
  have hleaf_abs : absDigestPA leaf = AspisRefine.HonestSpend.inputCommitmentF g.d g.f g.v := by
    rw [(note_digest_r_input_abs cr.w cr.p leaf hleaf).2, ← hg_sk, ← hg_asset, ← hg_salt]
    change R0P.noteCommitment (R0P.ownerKey g.d.sk) (cr.w.input_value.val : M31Exact) g.d.asset g.d.salt = _
    rw [← hg_in]; rfl
  have hrc33 : ∃ recd chgd, recip_dr cr.w cr.p = ok recd ∧ change_dr cr.w cr.p = ok chgd := by
    have hb33 := hblocks 33#usize (by simp)
    unfold rust_writer_chain at hb33
    rw [node_kind_spec 33#usize, show isNodeBlock (33#usize).val = true by decide, bind_ok] at hb33
    simp only [↓reduceIte] at hb33
    obtain ⟨⟨l33, r33⟩, hch33, _⟩ := I1.bind_returns _ _ _ hb33
    unfold children at hch33
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hptr_true, if_pos rfl] at hch33
    obtain ⟨recd, hrecd, hch33⟩ := I1.bind_returns _ _ _ hch33
    obtain ⟨chgd, hchgd, _⟩ := I1.bind_returns _ _ _ hch33
    exact ⟨recd, chgd, hrecd, hchgd⟩
  obtain ⟨recd, chgd, hrecd, hchgd⟩ := hrc33
  have hrecd_abs : absDigestPA recd = AspisRefine.HonestSpend.recipientT g := by
    rw [(recip_dr_abs cr.w cr.p recd hrecd).2, ← hg_reco, ← hg_asset, ← hg_recs]
    change R0P.noteCommitment g.recipientOwner (cr.w.output_value.val : M31Exact) g.d.asset g.recipientSalt = _
    rw [← hg_out]; rfl
  have hchgd_abs : absDigestPA chgd = AspisRefine.HonestSpend.changeF g.d g.f g.v := by
    rw [(change_dr_abs cr.w cr.p chgd hchgd).2, ← hg_chgo, ← hg_asset, ← hg_chgs]
    change R0P.noteCommitment g.d.changeOwner (cr.w.change_value.val : M31Exact) g.d.asset g.d.changeSalt = _
    rw [← hg_chg]; rfl
  have hop_ok : ∃ op, out_pair_r cr.w cr.p = ok op := by
    have hb34 := hblocks 34#usize (by simp)
    unfold rust_writer_chain at hb34
    rw [node_kind_spec 34#usize, show isNodeBlock (34#usize).val = true by decide, bind_ok] at hb34
    simp only [↓reduceIte] at hb34
    obtain ⟨⟨_, _⟩, hch34, _⟩ := I1.bind_returns _ _ _ hb34
    unfold children at hch34
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_pos (by decide), if_pos (by decide)] at hch34
    simp only [lift, bind_ok] at hch34
    have hcast0 : UScalar.cast .U32 (Usize.wrapping_sub 34#usize 34#usize) = 0#u32 := by
      have hsub : Usize.wrapping_sub 34#usize 34#usize = 0#usize := by
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq]
        have hsz' : 2 ^ 32 ≤ UScalar.size .Usize := usize_size_ge
        change (34 + (UScalar.size .Usize - 34)) % UScalar.size .Usize = 0
        rw [show 34 + (UScalar.size .Usize - 34) = UScalar.size .Usize by omega, Nat.mod_self]
      rw [hsub]
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    rw [hcast0] at hch34
    obtain ⟨op, hop, _⟩ := I1.bind_returns _ _ _ hch34
    unfold app_cur_r at hop; rw [if_pos rfl] at hop
    exact ⟨op, hop⟩
  obtain ⟨op, hop⟩ := hop_ok
  have ⟨hop_lt, hop_abs⟩ := out_pair_r_transfer_abs cr.w cr.p recd chgd op hptr_true hrecd hchgd hop
  have hop_eq_model : absDigestPA op = AspisRefine.HonestSpend.outputPairT g := by
    rw [hop_abs, hrecd_abs, hchgd_abs]; rfl
  intro c b
  unfold absM31PA
  rw [(hc1_cells c.val c.isLt).2 b.val b.isLt]
  by_cases hb912 : b.val < 912
  · have hno_fee : feeBitOf 1008 b.val c.val = none := by unfold feeBitOf; split_ifs <;> first | rfl | omega
    unfold compiledCellVal copyCellSpec
    rw [hno_fee]; dsimp only
    rw [if_pos c.isLt, if_pos hb912]
    set blkIdx : Fin 57 := ⟨b.val / 16, by omega⟩
    set rIdx : Fin 16 := ⟨b.val % 16, Nat.mod_lt _ (by omega)⟩
    have hb_eq : b = R0P.poseidonBlockRow blkIdx rIdx := Fin.ext (by dsimp [R0P.poseidonBlockRow, blkIdx, rIdx]; omega)
    have hdiv_eq : b.val / 16 = blkIdx.val := rfl
    have hmod_eq : b.val % 16 = rIdx.val := rfl
    rw [hdiv_eq, hmod_eq, hb_eq]
    change absM31PA ((pt.blocks.val[blkIdx.val]!).val[rIdx.val * 16 + c.val]!) =
      R0P.poseidonState (traceT g) blkIdx rIdx c
    by_cases h0 : blkIdx.val = 0
    · have hb0 : blkIdx = 0 := Fin.ext h0
      rw [hb0, owner_readT g rIdx]
      have hblk0 := hblocks 0#usize (by simp)
      exact sponge_block_eq_hashChain cr.w cr.p 0#usize _ hblk0 (by decide) (by simp [isZeroBlock])
        (R0P.spongeInit (0x4153_0001 : M31Exact) 8) (fun _ => g.d.sk) 0
        (fun pre hpre => by unfold sponge_pre at hpre; exact init_owner_abs pre hpre)
        (fun ch hch => by unfold schunk at hch; rw [← Result.ok_injective hch, hg_sk])
        (fun len hlen i hi => by
          have hlen' : len = 8#usize := by unfold sclen at hlen; exact (Result.ok_injective hlen).symm
          subst hlen'; change 8 ≤ i.val at hi; omega) rIdx c
    · by_cases h13 : 1 ≤ blkIdx.val ∧ blkIdx.val < 4
      · set j : Fin 3 := ⟨blkIdx.val - 1, by omega⟩
        have hbj : blkIdx = ⟨1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hbj, input_readT g j rIdx]
        have hblk := hblocks (Usize.ofNatCore (1 + j.val) (by omega)) (by change 1 + j.val < 57; omega)
        have hblk' := note_sponge_3blocks cr.w cr.p 1 (Or.inl rfl) (by omega)
          (R0P.ownerKey g.d.sk) (g.v.input : M31Exact) g.d.salt
          (fun ch hch => by unfold schunk at hch; rw [(owner_d_abs cr.w ch hch).2, ← hg_sk])
          (fun ch hch => by
            unfold schunk at hch
            rw [note_c2r_abs _ _ _ ch hch (R0P.ownerKey g.d.sk), ← hg_salt]
            congr 1; exact congrArg (fun n : Nat => (n : M31Exact)) hg_in.symm)
          (fun ch hch => by unfold schunk at hch; rw [note_c3r_abs _ ch hch, ← hg_salt])
          j _ hblk rIdx c
        simpa only [hg_asset, usize_ofNatCore_val] using hblk'
      · by_cases h25 : 25 ≤ blkIdx.val ∧ blkIdx.val < 27
        · generalize hj_eq : (⟨blkIdx.val - 25, by omega⟩ : Fin 2) = j
          have hbj : blkIdx = ⟨25 + j.val, by omega⟩ := Fin.ext (by
            have hval : blkIdx.val - 25 = j.val := congrArg Fin.val hj_eq
            dsimp; omega)
          rw [hbj, nullifier_readT g j rIdx]
          have hblk := hblocks (Usize.ofNatCore (25 + j.val) (by omega)) (by change 25 + j.val < 57; omega)
          rw [usize_ofNatCore_val] at hblk
          apply sponge_block_eq_hashChain cr.w cr.p (Usize.ofNatCore (25 + j.val) (by omega)) _ hblk
            (by unfold isNodeBlock; change decide ((4 ≤ 25 + j.val ∧ 25 + j.val ≤ 24) ∨ (33 ≤ 25 + j.val ∧ 25 + j.val ≤ 56)) = false; rw [decide_eq_false_iff_not]; omega)
            (by unfold isZeroBlock; fin_cases j <;> simp)
          · intro pre hpre
            fin_cases j
            · unfold sponge_pre at hpre; exact init_nul_abs pre hpre
            · unfold sponge_pre at hpre
              obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
              obtain ⟨ch0, hch0, hpre⟩ := I1.bind_returns _ _ _ hpre
              obtain ⟨len0, hlen0, hpre⟩ := I1.bind_returns _ _ _ hpre
              have hlen0' : len0 = 8#usize := by unfold sclen at hlen0; exact (Result.ok_injective hlen0).symm
              subst hlen0'
              rw [(sponge_step_abs s0 ch0 8#usize pre hpre).2, init_nul_abs s0 hs0]
              unfold schunk at hch0
              have heq := Result.ok_injective hch0; subst heq
              congr 1; funext i; rw [if_pos (show i.val < (8#usize).val from i.isLt), hg_sk]; rfl
          · intro ch hch
            fin_cases j
            · unfold schunk at hch; rw [← Result.ok_injective hch, hg_sk]; rfl
            · unfold schunk at hch; rw [← Result.ok_injective hch, hg_salt]; rfl
          · intro len hlen i hi
            have hlen' : len = 8#usize := by
              fin_cases j <;> (unfold sclen at hlen; exact (Result.ok_injective hlen).symm)
            subst hlen'; change 8 ≤ i.val at hi; omega
        · by_cases h27 : 27 ≤ blkIdx.val ∧ blkIdx.val < 30
          · -- Blocks 27..29 (transfer): recipient note sponge
            set j : Fin 3 := ⟨blkIdx.val - 27, by omega⟩
            have hbj : blkIdx = ⟨27 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hbj, recipient_readT g j rIdx]
            have hblk := hblocks (Usize.ofNatCore (27 + j.val) (by omega)) (by change 27 + j.val < 57; omega)
            have hblk' := note_sponge_3blocks cr.w cr.p 27 (Or.inr (Or.inl rfl)) (fun _ => hptr_true)
              g.recipientOwner (g.v.output : M31Exact) g.recipientSalt
              (fun ch hch => by unfold schunk at hch; rw [← Result.ok_injective hch, hg_reco])
              (fun ch hch => by
                unfold schunk at hch
                rw [note_c2r_abs _ _ _ ch hch g.recipientOwner, ← hg_recs]
                congr 1; exact congrArg (fun n : Nat => (n : M31Exact)) hg_out.symm)
              (fun ch hch => by unfold schunk at hch; rw [note_c3r_abs _ ch hch, ← hg_recs])
              j _ hblk rIdx c
            simpa only [recipientChunksT, hg_asset, usize_ofNatCore_val] using hblk'
          · by_cases h30 : 30 ≤ blkIdx.val ∧ blkIdx.val < 33
            · set j : Fin 3 := ⟨blkIdx.val - 30, by omega⟩
              have hbj : blkIdx = ⟨30 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
              rw [hbj, change_readT g j rIdx]
              have hblk := hblocks (Usize.ofNatCore (30 + j.val) (by omega)) (by change 30 + j.val < 57; omega)
              have hblk' := note_sponge_3blocks cr.w cr.p 30 (Or.inr (Or.inr rfl)) (by omega)
                g.d.changeOwner (g.v.change : M31Exact) g.d.changeSalt
                (fun ch hch => by unfold schunk at hch; rw [← Result.ok_injective hch, hg_chgo])
                (fun ch hch => by
                  unfold schunk at hch
                  rw [note_c2r_abs _ _ _ ch hch g.d.changeOwner, ← hg_chgs]
                  congr 1; exact congrArg (fun n : Nat => (n : M31Exact)) hg_chg.symm)
                (fun ch hch => by unfold schunk at hch; rw [note_c3r_abs _ ch hch, ← hg_chgs])
                j _ hblk rIdx c
              simpa only [hg_asset, usize_ofNatCore_val] using hblk'
            · by_cases h33 : blkIdx.val = 33
              · -- Block 33 (transfer): output pair `(recipient, change)`
                have hb33 : blkIdx = 33 := Fin.ext h33
                rw [hb33, append_readT g 33 (by decide) rIdx]
                unfold AspisRefine.HonestAppendTrace.traceT
                rw [nodeTrace_cell_eq _ _ _ _ 33 (by unfold R0P.ScheduleNode; omega) rIdx c
                  (fun hr13 => linkedTraceT_zero_poseidon_tail g 33 rIdx hr13 c)]
                have hblk := hblocks 33#usize (by simp)
                apply node_block_eq_nodeStates cr.w cr.p 33#usize _ hblk (by decide)
                intro l_arr r_arr hch33
                unfold children at hch33
                rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hptr_true, if_pos rfl] at hch33
                obtain ⟨recd', hrecd', hch33⟩ := I1.bind_returns _ _ _ hch33
                obtain ⟨chgd', hchgd', hch33⟩ := I1.bind_returns _ _ _ hch33
                have hre : recd' = recd := Result.ok_injective (hrecd'.symm.trans hrecd)
                have hce : chgd' = chgd := Result.ok_injective (hchgd'.symm.trans hchgd)
                rw [hre, hce] at hch33
                have hpair := Result.ok_injective hch33
                have hl_eq : l_arr = recd := (congrArg Prod.fst hpair).symm
                have hr_eq : r_arr = chgd := (congrArg Prod.snd hpair).symm
                rw [hl_eq, hr_eq]
                exact ⟨hrecd_abs, hchgd_abs, fun i hi => by
                  rw [arr_get_val'']; exact (change_dr_abs cr.w cr.p chgd hchgd).1 i hi⟩
              · by_cases h34 : 34 ≤ blkIdx.val ∧ blkIdx.val < 54
                · -- Blocks 34..53: 20 append nodes
                  rw [append_readT g blkIdx (by omega) rIdx]
                  unfold AspisRefine.HonestAppendTrace.traceT
                  rw [nodeTrace_cell_eq _ _ _ _ blkIdx (by unfold R0P.ScheduleNode; omega) rIdx c
                    (fun hr13 => linkedTraceT_zero_poseidon_tail g blkIdx rIdx hr13 c)]
                  have hblk := hblocks (Usize.ofNatCore blkIdx.val (by omega)) (by change blkIdx.val < 57; exact blkIdx.isLt)
                  apply node_block_eq_nodeStates cr.w cr.p _ _ hblk
                    (by unfold isNodeBlock; change decide ((4 ≤ blkIdx.val ∧ blkIdx.val ≤ 24) ∨ (33 ≤ blkIdx.val ∧ blkIdx.val ≤ 56)) = true; rw [decide_eq_true_eq]; omega)
                  intro l_arr r_arr hch_app
                  have hca := children_append_abs cr.w cr.p (AspisRefine.HonestSpend.seedT g)
                    op hop (fun i hi => by rw [arr_get_val'']; exact hop_lt i hi)
                    hg_npi hg_fr hfr_lt hemp_abs hemp_lt
                    (Usize.ofNatCore blkIdx.val (by omega)) h34.1 h34.2 l_arr r_arr hch_app
                  have hl_mod : AspisRefine.HonestAppendTrace.leftT g blkIdx =
                      if R0P.digestBitZero (AspisRefine.HonestSpend.seedT g) ⟨blkIdx.val - 34, by omega⟩
                      then AspisR1.AppendPath.pathPrefix (AspisRefine.HonestSpend.seedT g) (absDigestPA op) (blkIdx.val - 34)
                      else (AspisRefine.HonestSpend.seedT g).snapshotFrontier ⟨blkIdx.val - 34, by omega⟩ := by
                    rw [hop_eq_model]
                    unfold AspisRefine.HonestAppendTrace.leftT AspisRefine.HonestAppendTrace.currentT
                    rw [if_neg (by omega), dif_pos h34]; rfl
                  have hr_mod : AspisRefine.HonestAppendTrace.rightT g blkIdx =
                      if R0P.digestBitZero (AspisRefine.HonestSpend.seedT g) ⟨blkIdx.val - 34, by omega⟩
                      then AspisR1.AppendNode.frozenEmpty (Fin.castSucc ⟨blkIdx.val - 34, by omega⟩)
                      else AspisR1.AppendPath.pathPrefix (AspisRefine.HonestSpend.seedT g) (absDigestPA op) (blkIdx.val - 34) := by
                    rw [hop_eq_model]
                    unfold AspisRefine.HonestAppendTrace.rightT AspisRefine.HonestAppendTrace.currentT
                    rw [if_neg (by omega), dif_pos h34]
                  exact ⟨hca.1.trans hl_mod.symm, hca.2.1.trans hr_mod.symm, hca.2.2⟩
                · -- Blocks 4..24 and 54..56: 24 membership nodes
                  have hmem : (4 ≤ blkIdx.val ∧ blkIdx.val < 25) ∨ 54 ≤ blkIdx.val := by omega
                  rw [membership_readT g blkIdx hmem rIdx]
                  unfold AspisRefine.HonestLinkedTrace.traceT AspisRefine.HonestMembershipTrace.trace
                  rw [nodeTrace_cell_eq _ _ _ _ blkIdx (by unfold R0P.ScheduleNode; omega) rIdx c
                    (fun hr13 => pathFill_zero_poseidon_tail _ _ _ blkIdx rIdx c (innerT_zero_poseidon_tail g blkIdx rIdx hr13 c))]
                  have hblk := hblocks (Usize.ofNatCore blkIdx.val (by omega)) (by change blkIdx.val < 57; exact blkIdx.isLt)
                  apply node_block_eq_nodeStates cr.w cr.p _ _ hblk
                    (by unfold isNodeBlock; change decide ((4 ≤ blkIdx.val ∧ blkIdx.val ≤ 24) ∨ (33 ≤ blkIdx.val ∧ blkIdx.val ≤ 56)) = true; rw [decide_eq_true_eq]; omega)
                  intro l_arr r_arr hch_mem
                  set lev : Fin 24 := AspisRefine.HonestMembershipTrace.level blkIdx
                  set levu : Usize := Usize.ofNatCore lev.val (by omega)
                  have hpn : I2.pathNode levu = Usize.ofNatCore blkIdx.val (by omega) := by
                    unfold I2.pathNode
                    rcases hmem with h424 | h54
                    · have hlv : lev.val = blkIdx.val - 4 := by
                        unfold lev AspisRefine.HonestMembershipTrace.level; rw [dif_pos h424]
                      rw [if_pos (by change lev.val ≤ 20; omega)]
                      apply UScalar.eq_of_val_eq
                      rw [uadd levu 4#usize (by change lev.val + 4 < 2 ^ 32; omega)]
                      change lev.val + 4 = blkIdx.val; omega
                    · have hlv : lev.val = 21 + (blkIdx.val - 54) := by
                        unfold lev AspisRefine.HonestMembershipTrace.level
                        rw [dif_neg (by omega), dif_pos h54]
                      rw [if_neg (by change ¬ lev.val ≤ 20; omega)]
                      apply UScalar.eq_of_val_eq
                      rw [uadd levu 33#usize (by change lev.val + 33 < 2 ^ 32; omega)]
                      change lev.val + 33 = blkIdx.val; omega
                  have hpcr := I2.path_children_read platformWord_holds cr.w cr.p cur left right hpa levu
                    (by change lev.val < 24; exact lev.isLt)
                  rw [hpn] at hpcr
                  have hpair := Result.ok_injective (hch_mem.symm.trans hpcr)
                  have hl_eq : l_arr = left.val[lev.val]! := by
                    rw [arr_get_val'']; exact congrArg Prod.fst hpair
                  have hr_eq : r_arr = right.val[lev.val]! := by
                    rw [arr_get_val'']; exact congrArg Prod.snd hpair
                  subst hl_eq hr_eq
                  have hpa_l := path_arrays_abs cr.w cr.p cur left right hpa leaf hleaf hsib_lt lev
                  refine ⟨?_, ?_, hpa_l.2.2.1⟩
                  · rw [hpa_l.2.2.2.2.1, hleaf_abs, ← hg_path]; rfl
                  · rw [hpa_l.2.2.2.2.2, hleaf_abs, ← hg_path]; rfl
  · rw [late_readT g (c.castAdd 13) b (by omega)]
    by_cases hb1008 : b.val < 1008
    · rw [path_rows_eq_model cr.w cr.p pt hparts leaf hleaf hbits01 hsib_lt c b (by omega) hb1008]
      unfold AspisRefine.HonestLinkedTrace.traceT AspisRefine.HonestMembershipTrace.trace
        AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inl (by omega)))]
      have hnot57 : ¬ b.val / 16 < 57 := by omega
      have hnotfull : ¬ R0P.ScheduleFull (AspisRefine.HonestSpend.statementT g).variant (b.val / 16) := by
        unfold R0P.ScheduleFull; omega
      have hnotnode : ¬ R0P.ScheduleNode (b.val / 16) := by unfold R0P.ScheduleNode; omega
      have hnotabs : ¬ R0P.ScheduleAbsorbs (AspisRefine.HonestSpend.statementT g).variant (b.val / 16) c.val := by
        unfold R0P.ScheduleAbsorbs; split_ifs <;> omega
      unfold AspisRefine.HonestScheduleTrace.seed AspisRefine.HonestNodeTrace.seed
      simp only [Fin.val_castAdd, c.isLt, ↓reduceDIte, hnotfull, hnotnode, hnotabs, hnot57,
        false_and, and_false, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> all_goals (
        rw [hleaf_abs, ← hg_path]
        unfold AspisRefine.HonestPathTrace.fill
        have hinner0 : AspisRefine.HonestLinkedTrace.innerT g (c.castAdd 13) b = 0 :=
          innerT_eq_zero_of_lt1008 g b hb1008 (by omega) (by omega) c
        split_ifs <;> first | rfl | exact hinner0.symm)
    · rw [AspisRefine.HonestLinkedTrace.late_readT g (c.castAdd 13) b (by omega)]
      exact aux_rows_eq_innerT cr.w cr.p pt hparts hptr_true chgd hchgd (by rw [hwin]; exact hinlt)
        (by rw [hwin, hwout]; omega) (hbits01 0 (by omega)) g
        hg_in hg_out hg_chg (by rw [hwpo]; rfl) (by rw [hwpi]; rfl) (by rw [hwps]; rfl)
        (by rw [hg_path]; rfl) hchgd_abs.symm c b (by omega)

#print axioms compiled_c1_eq_honestTrace_withdrawal
#print axioms compiled_c1_eq_honestTrace_transfer

end CpTrace
end
