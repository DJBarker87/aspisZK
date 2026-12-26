import Prover4Base
import MerkleTreeRefine
import MultiproofRefine
import CommitC1C2Refine
import CommitFoldedAndOpenRefine
import FastDomainRefine
import TranscriptAndOodRefine
import SumcheckRefine
import OpeningAndFoldRefine
import RankGuardsRefine
import HidingRankRefine
import Priv3.Priv.P12.Wire
import Priv3.Priv.P12.FinalRounds
import Priv3.Priv.P12.Capacity
import Geom.Group

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open V2.ZK3.StrictRank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest c1Col32 c2Col10 foldedCol10

private def saltKey (salt_seed : Block) (u : ℕ) : Bytes :=
  octets (value salt_seed) ++ le32 u

private theorem quadF_ne_zero : quadratic F ≠ 0 := field_tower.1.ne_zero
private theorem quadF_natDegree : (quadratic F).natDegree = 2 := by
  rw [quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]

/-- Exact `(lo, hi) : F × F` coordinate equivalence on `G = AdjoinRoot (quadratic F)`. -/
def decicBasis : G ≃ F × F :=
  (Payload.basis quadF_ne_zero quadF_natDegree).trans
    { toFun := fun v => (v 0, v 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }

private theorem quintic_one_abs : absF Quintic.ONE = 1 := by
  unfold absF Quintic.ONE eval5 absM31 limb
  simp

private theorem list_length_slice_le {α : Type} (a b : ℕ) (l : List α) :
    (List.slice a b l).length ≤ l.length := by
  simp only [List.slice, List.length_take, List.length_drop]; omega

private theorem list_length_slice_eq {α : Type} (a b : ℕ) (l : List α) :
    (List.slice a b l).length = min (b - a) (l.length - a) := by
  simp only [List.slice, List.length_take, List.length_drop]

/-! ## Module 7: `distinct_sorted`, `append_openings`, `append_paths`,
`compute_geometry_hints_f5`, `build_certificate_and_hints_f5`, and `prove_opening`

Refines the entire opening, folding, query-sampling, rank-guard, multiproof-assembly,
certificate-sumcheck, geometry-hints, and 65,372-byte wire-assembly stage of
`f5w24_prover.prove_opening` against `AspisV2Prover/Funs.lean` (`4dced9af`), matching
`V2.ZK3.Campaign.Seeded.Online.Wire.encode` (`Priv/P12/Wire.lean:65-67`) byte-for-byte.
-/

/-! ### 1. Exact format constants and Aeneas `Vec`/`Slice` helpers -/

/-- Explicit external specification for `core::result::Result::is_err` (`FunsExternal.lean:172`). -/
def ResultIsErrSpec : Prop :=
  ∀ {T E : Type} (r : core.result.Result T E),
    core.result.Result.is_err r = Result.ok (match r with | .Err _ => true | .Ok _ => false)

private theorem usize_add_checked_ok (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    a + b = Result.ok (UScalar.ofNatCore (a.val + b.val) (usize_lt_pow_big _ h)) := by
  have hm : a.val + b.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [UScalar.max, UScalarTy.numBits, hb] <;> omega
  obtain ⟨z, hz, hv⟩ := spec_elim_hr (UScalar.add_spec (x := a) (y := b) hm)
  rw [hz]; exact congrArg Result.ok (UScalar.val_eq_imp z _ hv)

private theorem usize_mul_checked_ok (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    a * b = Result.ok (UScalar.ofNatCore (a.val * b.val) (usize_lt_pow_big _ h)) := by
  have hm : a.val * b.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [UScalar.max, UScalarTy.numBits, hb] <;> omega
  obtain ⟨z, hz, hv⟩ := spec_elim_hr (UScalar.mul_spec (x := a) (y := b) hm)
  rw [hz]; exact congrArg Result.ok (UScalar.val_eq_imp z _ hv)

theorem usize_add_wrap_eq (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

theorem usize_mul_wrap_eq (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

private theorem usize_sub_wrap_eq (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  have hrew : a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_eq_ok {a b : Usize} (h : a.val = b.val) :
    Result.ok a = Result.ok b := congrArg Result.ok (UScalar.val_eq_imp a b h)

theorem fmt_ood_endpoints_bytes :
    OOD_ENDPOINTS_BYTES = Result.ok (UScalar.ofNatCore 1800 (usize_lt_pow_big _ (by decide))) := by
  unfold OOD_ENDPOINTS_BYTES OOD_POINTS COLS F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok, usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_round_bytes :
    ROUND_BYTES = Result.ok (UScalar.ofNatCore 240 (usize_lt_pow_big _ (by decide))) := by
  unfold ROUND_BYTES FOLD_ROUND_COEFFS G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_final_bytes :
    FINAL_BYTES = Result.ok (UScalar.ofNatCore 2560 (usize_lt_pow_big _ (by decide))) := by
  unfold FINAL_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_c1_leaf_bytes :
    C1_LEAF_BYTES = Result.ok (UScalar.ofNatCore 512 (usize_lt_pow_big _ (by decide))) := by
  unfold C1_LEAF_BYTES C1_POINT_BYTES BASE_COLS F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_c2_leaf_bytes :
    C2_LEAF_BYTES = Result.ok (UScalar.ofNatCore 160 (usize_lt_pow_big _ (by decide))) := by
  unfold C2_LEAF_BYTES C2_POINT_BYTES F_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_folded_leaf_bytes :
    FOLDED_LEAF_BYTES = Result.ok (UScalar.ofNatCore 160 (usize_lt_pow_big _ (by decide))) := by
  unfold FOLDED_LEAF_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_openings_bytes :
    OPENINGS_BYTES = Result.ok (UScalar.ofNatCore 19488 (usize_lt_pow_big _ (by decide))) := by
  unfold OPENINGS_BYTES OPENING_BYTES QUERIES
  rw [fmt_c1_leaf_bytes, bind_ok, fmt_c2_leaf_bytes, bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      fmt_folded_leaf_bytes, bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_nodes_bytes :
    NODES_BYTES = Result.ok (UScalar.ofNatCore 32032 (usize_lt_pow_big _ (by decide))) := by
  unfold NODES_BYTES SLOT_NODES
  have h0 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 0#usize = Result.ok 347#usize := rfl
  have h1 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 1#usize = Result.ok 347#usize := rfl
  have h2 : Array.index_usize (Array.make 3#usize [347#usize, 347#usize, 307#usize]) 2#usize = Result.ok 307#usize := rfl
  rw [h0, bind_ok, h1, bind_ok, usize_add_checked_ok _ _ (by decide), bind_ok,
      h2, bind_ok, usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

theorem fmt_certificate_bytes :
    CERTIFICATE_BYTES = Result.ok (UScalar.ofNatCore 480 (usize_lt_pow_big _ (by decide))) := by
  unfold CERTIFICATE_BYTES G_BYTES
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok, usize_mul_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_geometry_bytes :
    GEOMETRY_BYTES = Result.ok (UScalar.ofNatCore 420 (usize_lt_pow_big _ (by decide))) := by
  unfold GEOMETRY_BYTES QUERIES
  rw [usize_mul_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_semantic_bytes :
    SEMANTIC_BYTES = Result.ok (UScalar.ofNatCore 8024 (usize_lt_pow_big _ (by decide))) := by
  unfold SEMANTIC_BYTES SEMANTIC_PREFIX_BYTES SEM_ROUND_COEFFS F_BYTES COLS
  rw [usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_mul_checked_ok _ _ (by decide), bind_ok,
      usize_add_checked_ok _ _ (by decide)]
  exact usize_eq_ok (by simp)

private theorem fmt_off_semantic :
    OFF_SEMANTIC = Result.ok (UScalar.ofNatCore 16 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_SEMANTIC OFF_HEADER HEADER_BYTES
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_off_ood :
    OFF_OOD = Result.ok (UScalar.ofNatCore 8040 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_OOD; rw [fmt_off_semantic, bind_ok, fmt_semantic_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

private theorem fmt_off_inactive :
    OFF_INACTIVE = Result.ok (UScalar.ofNatCore 9840 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_INACTIVE; rw [fmt_off_ood, bind_ok, fmt_ood_endpoints_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_round0 :
    OFF_ROUND0 = Result.ok (UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_ROUND0 INACTIVE_BYTES G_BYTES; rw [fmt_off_inactive, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_folded_root :
    OFF_FOLDED_ROOT = Result.ok (UScalar.ofNatCore 10120 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_FOLDED_ROOT; rw [fmt_off_round0, bind_ok, fmt_round_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_round1 :
    OFF_ROUND1 = Result.ok (UScalar.ofNatCore 10152 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_ROUND1 FOLDED_ROOT_BYTES; rw [fmt_off_folded_root, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_final :
    OFF_FINAL = Result.ok (UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_FINAL; rw [fmt_off_round1, bind_ok, fmt_round_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_openings :
    OFF_OPENINGS = Result.ok (UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_OPENINGS; rw [fmt_off_final, bind_ok, fmt_final_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_nodes :
    OFF_NODES = Result.ok (UScalar.ofNatCore 32440 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_NODES; rw [fmt_off_openings, bind_ok, fmt_openings_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_certificate :
    OFF_CERTIFICATE = Result.ok (UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_CERTIFICATE; rw [fmt_off_nodes, bind_ok, fmt_nodes_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_off_geometry :
    OFF_GEOMETRY = Result.ok (UScalar.ofNatCore 64952 (usize_lt_pow_big _ (by decide))) := by
  unfold OFF_GEOMETRY; rw [fmt_off_certificate, bind_ok, fmt_certificate_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem fmt_proof_bytes :
    PROOF_BYTES = Result.ok (UScalar.ofNatCore 65372 (usize_lt_pow_big _ (by decide))) := by
  unfold PROOF_BYTES; rw [fmt_off_geometry, bind_ok, fmt_geometry_bytes, bind_ok]
  rw [usize_add_checked_ok _ _ (by decide)]; exact usize_eq_ok (by simp)

theorem vec_resize_u8_ok (v : alloc.vec.Vec U8) (n : Usize) (x : U8)
    (hle : v.val.length ≤ n.val) (hn : n.val ≤ 2 ^ 30) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.resize core.clone.CloneU8 v n x = Result.ok out ∧
      out.val = v.val ++ List.replicate (n.val - v.val.length) x := by
  have hlen : (v.val ++ List.replicate (n.val - v.val.length) x).length ≤ Usize.max := by
    rw [List.length_append, List.length_replicate, show v.val.length + (n.val - v.val.length) = n.val by omega]
    exact usize_max_ge_big _ hn
  refine ⟨alloc.vec.Vec.from (v.val ++ List.replicate (n.val - v.val.length) x) hlen, ?_, by simp⟩
  unfold alloc.vec.Vec.resize
  have hge : ¬ n.val < v.length := by change ¬ n.val < v.val.length; omega
  rw [ite_eq_right hge]
  change (do let value ← Result.ok x; Result.ok (alloc.vec.Vec.from (v.val.resize n.val value) _)) = _
  refine (bind_ok x _).trans (congrArg Result.ok ?_)
  cases v; dsimp only [alloc.vec.Vec.from]; congr 1
  simp [List.resize, List.take_of_length_le hle]

theorem vec_push_ok' {α : Type} (v : alloc.vec.Vec α) (x : α) (hlen : v.val.length + 1 ≤ 2 ^ 30) :
    ∃ v1 : alloc.vec.Vec α,
      alloc.vec.Vec.push v x = Result.ok v1 ∧ v1.val = v.val ++ [x] :=
  vec_push' v x (by omega)

theorem vec_index_ok' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) :=
  vec_idx' v i hi

theorem vec_index_mut_ok' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ back : α → alloc.vec.Vec α,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
        Result.ok (v.val[i.val]'hi, back) ∧
      ∀ x : α, (back x).val = v.val.set i.val x :=
  ⟨fun x => alloc.vec.Vec.set v i x, vec_idx_mut' v i hi, fun x => by simp [alloc.vec.Vec.set_val_eq]⟩

theorem vec_index_range_u8_ok (v : alloc.vec.Vec U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ s : Slice U8,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } =
        Result.ok s ∧
      s.val = (v.val.drop a.val).take (b.val - a.val) := by
  obtain ⟨s, hs, hv⟩ := spec_elim_hr
    (alloc.vec.Vec.index_Range_spec v { start := a, «end» := b } hab hb)
  exact ⟨s, hs, hv.1⟩

theorem vec_index_mut_range_u8_ok (v : alloc.vec.Vec U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ (s : Slice U8) (back : Slice U8 → alloc.vec.Vec U8),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } =
        Result.ok (s, back) ∧
      s.val.length = b.val - a.val ∧
      ∀ s' : Slice U8, s'.val.length = b.val - a.val →
        (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val := by
  obtain ⟨⟨s, back⟩, hs, _, hl, hb'⟩ := spec_elim_hr
    (alloc.vec.Vec.index_mut_Range_spec v { start := a, «end» := b } hab hb)
  refine ⟨s, back, hs, hl, fun s' hs' => ?_⟩
  rw [hb' s']
  have hlen_s : s'.val.length = b.val - a.val := hs'
  have hlen_v : b.val ≤ v.val.length := hb
  have hmin : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  have hadd : a.val + s'.val.length = b.val := by omega
  have hv_eq : (v.setSlice! a.val s'.val).val = v.val.setSlice! a.val s'.val := by
    cases v with | mk sl =>
      dsimp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.val, Slice.from]
      exact Data.ListN.ListN.from_to_inverse
  rw [hv_eq, List.setSlice!, hmin, List.take_of_length_le (le_refl _), hadd]

theorem vec_index_mut_range_from_u8_ok (v : alloc.vec.Vec U8) (a : Usize)
    (ha : a.val ≤ v.val.length) :
    ∃ (s : Slice U8) (back : Slice U8 → alloc.vec.Vec U8),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := a } =
        Result.ok (s, back) ∧
      s.val.length = v.val.length - a.val ∧
      ∀ s' : Slice U8, s'.val.length = v.val.length - a.val →
        (back s').val = v.val.take a.val ++ s'.val := by
  obtain ⟨⟨s, back⟩, hs, _, hl, hb'⟩ := spec_elim_hr
    (alloc.vec.Vec.index_mut_RangeFrom_spec v { start := a } ha)
  refine ⟨s, back, hs, hl, fun s' hs' => ?_⟩
  rw [hb' s']
  simp only [List.setSlice!, show min s'.val.length (v.val.length - a.val) = s'.val.length by omega,
    List.take_of_length_le (le_refl _), List.drop_eq_nil_of_le (by omega : v.val.length ≤ a.val + s'.val.length),
    List.append_nil]

theorem slice_copy_u8_ok (dst src : Slice U8) (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have h : dst.length = src.length := hlen
  simp [h]

private theorem slice_index_range_u8_ok (v : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ s : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v { start := a, «end» := b } =
        Result.ok s ∧
      s.val = (v.val.drop a.val).take (b.val - a.val) := by
  obtain ⟨s, hs, hv⟩ := spec_elim_hr
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } v hab hb)
  exact ⟨s, hs, hv.1⟩

private theorem slice_index_range_to_u8_ok (v : Slice U8) (b : Usize) (hb : b.val ≤ v.val.length) :
    ∃ s : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := b } =
        Result.ok s ∧
      s.val = v.val.take b.val := by
  obtain ⟨s, hs, hv⟩ := spec_elim_hr
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := b } v hb)
  exact ⟨s, hs, by simpa [List.slice] using hv.1⟩

theorem usize_range_next_lt_w (a b : Usize) (hab : a.val < b.val) (hb : b.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (some a, { start := UScalar.ofNatCore (a.val + 1) (usize_lt_pow_big _ (by omega)), «end» := b }) :=
  usize_range_next_lt' a b hab hb

theorem usize_range_next_eq_w (b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) :=
  usize_range_next_eq' b

theorem arr_idx_w {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem arr_idx_mut_w {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_mut_usize a i = Result.ok (a.val[i.val]'hi, fun x => Aeneas.Std.Array.set a i x) := by
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hi]

theorem arr_upd_w {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x := by
  refine ⟨Aeneas.Std.Array.set a i x, ?_, Aeneas.Std.Array.set_val_eq a i x⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi]

theorem vec_deref_val_w {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

/-! ### 2. `f5w24_weights.powers_f` and `field_f` / `field_g` refinements -/

/-- **Headline `powers_f` refinement**: returns `[1, x, x^2, ..., x^(N-1)]` in `F`. -/
theorem powers_f_refines (N : Usize) (hN_pos : 1 ≤ N.val) (hN_le : N.val ≤ 256)
    (x : Quintic) (hx : CanonF x) :
    ∃ out : Array Quintic N,
      f5w24_weights.powers_f N x = Result.ok out ∧
      (∀ i : Fin N.val, CanonF (out.val[i.val]'(by rw [out.property]; exact i.isLt))) ∧
      (∀ i : Fin N.val, absF (out.val[i.val]'(by rw [out.property]; exact i.isLt)) = absF x ^ i.val) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = N.val) (hrem : 1 ≤ rem)
      (cur : Array Quintic N) (p : Quintic) (hp_c : CanonF p) (hp_v : absF p = absF x ^ i.val)
      (hprev_c : ∀ k (hk : k < i.val), CanonF (cur.val[k]'(by rw [cur.property]; omega)))
      (hprev_v : ∀ k (hk : k < i.val), absF (cur.val[k]'(by rw [cur.property]; omega)) = absF x ^ k),
      ∃ out : Array Quintic N,
        f5w24_weights.powers_f_loop x cur p i = Result.ok out ∧
        (∀ k : Fin N.val, CanonF (out.val[k.val]'(by rw [out.property]; exact k.isLt))) ∧
        (∀ k : Fin N.val, absF (out.val[k.val]'(by rw [out.property]; exact k.isLt)) = absF x ^ k.val) := by
    intro rem; induction rem with
    | zero => intro _ _ hrem; omega
    | succ rem ih =>
      intro i hi _ cur p hp_c hp_v hprev_c hprev_v
      have hilt : i.val < N.val := by omega
      have hmut := arr_idx_mut_w cur i (by rw [cur.property]; exact hilt)
      let cur1 := Aeneas.Std.Array.set cur i p
      have hcur1_v : cur1.val = cur.val.set i.val p := Aeneas.Std.Array.set_val_eq cur i p
      let i1 := Usize.wrapping_add i 1#usize
      have hi1_v : i1.val = i.val + 1 := usize_add_wrap_eq i 1#usize (by change i.val + 1 ≤ 2 ^ 30; omega)
      have hcur1_c : ∀ k (hk : k < i.val + 1), CanonF (cur1.val[k]'(by rw [cur1.property]; omega)) := fun k hk => by
        by_cases hki : k = i.val
        · subst hki; simp [hcur1_v, hp_c]
        · have : cur1.val[k]'(by rw [cur1.property]; omega) = cur.val[k]'(by rw [cur.property]; omega) := by
            simp only [hcur1_v]; exact List.getElem_set_ne (Ne.symm hki) _
          rw [this]; exact hprev_c k (by omega)
      have hcur1_a : ∀ k (hk : k < i.val + 1), absF (cur1.val[k]'(by rw [cur1.property]; omega)) = absF x ^ k := fun k hk => by
        by_cases hki : k = i.val
        · subst hki; simp [hcur1_v, hp_v]
        · have : cur1.val[k]'(by rw [cur1.property]; omega) = cur.val[k]'(by rw [cur.property]; omega) := by
            simp only [hcur1_v]; exact List.getElem_set_ne (Ne.symm hki) _
          rw [this]; exact hprev_v k (by omega)
      cases rem with
      | zero =>
        have hi1_eq : i1 = N := UScalar.val_eq_imp _ _ (by omega)
        refine ⟨cur1, ?_, fun k => hcur1_c k.val (by omega), fun k => hcur1_a k.val (by omega)⟩
        have hbody : f5w24_weights.powers_f_loop.body x cur p i = Result.ok (ControlFlow.done cur1) := by
          unfold f5w24_weights.powers_f_loop.body
          rw [ite_eq_left (show i < N from hilt), hmut, prod_bind_ok, bind_lift]
          rw [ite_eq_left hi1_eq]
        unfold f5w24_weights.powers_f_loop; rw [loop]; dsimp only
        rw [hbody]; exact bind_ok _ _
      | succ rem' =>
        have hi1_ne : i1 ≠ N := fun h => by have := congrArg UScalar.val h; omega
        by_cases hi0 : i.val = 0
        · have hi1_1 : i1 = 1#usize := UScalar.val_eq_imp _ _ (by change i1.val = 1; omega)
          obtain ⟨out, hrest, hc, ha⟩ := ih i1 (by omega) (by omega) cur1 x hx (by rw [hi1_v, hi0]; simp)
            (fun k hk => hcur1_c k (by omega)) (fun k hk => hcur1_a k (by omega))
          refine ⟨out, ?_, hc, ha⟩
          have hbody : f5w24_weights.powers_f_loop.body x cur p i = Result.ok (ControlFlow.cont (cur1, x, i1)) := by
            unfold f5w24_weights.powers_f_loop.body
            rw [ite_eq_left (show i < N from hilt), hmut, prod_bind_ok, bind_lift]
            rw [ite_eq_right hi1_ne, ite_eq_left hi1_1]
          unfold f5w24_weights.powers_f_loop; rw [loop]; dsimp only
          rw [hbody]; refine (bind_ok _ _).trans hrest
        · have hi1_ne1 : i1 ≠ 1#usize := fun h => by have := congrArg UScalar.val h; change i1.val = 1 at this; omega
          obtain ⟨p1, hp1_ok, hp1_c, hp1_a⟩ := f_mul p x hp_c hx
          obtain ⟨out, hrest, hc, ha⟩ := ih i1 (by omega) (by omega) cur1 p1 hp1_c
            (by rw [hp1_a, hp_v, hi1_v, pow_succ])
            (fun k hk => hcur1_c k (by omega)) (fun k hk => hcur1_a k (by omega))
          refine ⟨out, ?_, hc, ha⟩
          have hbody : f5w24_weights.powers_f_loop.body x cur p i = Result.ok (ControlFlow.cont (cur1, p1, i1)) := by
            unfold f5w24_weights.powers_f_loop.body
            rw [ite_eq_left (show i < N from hilt), hmut, prod_bind_ok, bind_lift]
            rw [ite_eq_right hi1_ne, ite_eq_right hi1_ne1, hp1_ok]; exact bind_ok p1 _
          unfold f5w24_weights.powers_f_loop; rw [loop]; dsimp only
          rw [hbody]; refine (bind_ok _ _).trans hrest
  have h1c : CanonF Quintic.ONE := by rw [Quintic.ONE]; unfold CanonF CanonM31; decide
  have h1a : absF Quintic.ONE = absF x ^ (0#usize).val := by
    rw [quintic_one_abs]; simp
  obtain ⟨out, hok, hc, ha⟩ := hloop N.val 0#usize (by simp) hN_pos (Array.repeat N Quintic.ZERO)
    Quintic.ONE h1c h1a (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨out, hok, hc, ha⟩

private theorem u32_from_le_of_le32 (a : U32) (b0 b1 b2 b3 : U8)
    (hb : ProverRefine2.bytes [b0, b1, b2, b3] = le32 a.val) :
    core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = a := by
  have hval := codec_u32_from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
  have hle : Payload.word (le32 a.val) 0 = a.val := by
    unfold Payload.word le32
    have hlt := u32_val_lt a
    simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  apply UScalar.val_eq_imp
  rw [hval]; change Payload.word (ProverRefine2.bytes [b0, b1, b2, b3]) 0 = a.val
  rw [hb, hle]

/-- Reading a 20-byte slice equal to `quinticBytes q` via `f5w24_weights.field_f` recovers `q`. -/
theorem field_f_refines (bs : Slice U8) (i : Usize) (q : Quintic)
    (hlen : 20 * i.val + 20 ≤ bs.val.length) (hi : 20 * i.val + 20 ≤ 2 ^ 30)
    (hslice : ProverRefine2.bytes ((bs.val.drop (20 * i.val)).take 20) = quinticBytes q) :
    f5w24_weights.field_f bs i = Result.ok q := by
  let off := Usize.wrapping_mul 20#usize i
  let off20 := Usize.wrapping_add off 20#usize
  have h20 : (20#usize).val = 20 := rfl
  have hoff : off.val = 20 * i.val := usize_mul_wrap_eq 20#usize i (by rw [h20]; omega)
  have hoff20 : off20.val = 20 * i.val + 20 := by
    rw [usize_add_wrap_eq off 20#usize (by rw [hoff, h20]; omega), hoff, h20]
  obtain ⟨b, hb_ok, hb_v⟩ := slice_index_range_u8_ok bs off off20 (by omega) (by omega)
  have hb_len : b.val.length = 20 := by
    rw [hb_v, List.length_take, List.length_drop]; omega
  have hb_bytes : ProverRefine2.bytes b.val = quinticBytes q := by
    rw [hb_v, hoff, show off20.val - 20 * i.val = 20 by omega]; exact hslice
  have h4 : ∀ (k : ℕ) (hk : k < 5),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[4 * k]'(by omega), b.val[4 * k + 1]'(by omega),
        b.val[4 * k + 2]'(by omega), b.val[4 * k + 3]'(by omega)]) = limb q k := by
    intro k hk
    apply u32_from_le_of_le32
    have hsub : ProverRefine2.bytes [b.val[4 * k]'(by omega), b.val[4 * k + 1]'(by omega),
        b.val[4 * k + 2]'(by omega), b.val[4 * k + 3]'(by omega)] =
        ((ProverRefine2.bytes b.val).drop (4 * k)).take 4 := by
      apply List.ext_getElem
      · simp [ProverRefine2.bytes, hb_len]; omega
      · intro j hj1 hj2
        simp only [ProverRefine2.bytes, List.getElem_take, List.getElem_drop, List.getElem_map]
        have hj4 : j < 4 := by simp [ProverRefine2.bytes] at hj1; omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp
    rw [hsub, hb_bytes]; unfold quinticBytes
    have hl4 : ∀ x : ℕ, (le32 x).length = 4 := fun _ => rfl
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_append, hl4]; omega
    · intro j hj1 hj2
      have hj4 : j < 4 := by simp only [hl4] at hj2; exact hj2
      simp only [List.getElem_take, List.getElem_drop]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [le32]
  have hq_eq : Array.make 5#usize [limb q 0, limb q 1, limb q 2, limb q 3, limb q 4] = q := by
    have hql : q.val.length = 5 := by simp
    have hval : (Array.make 5#usize [limb q 0, limb q 1, limb q 2, limb q 3, limb q 4]).val = q.val := by
      apply List.ext_getElem
      · simp [hql]
      · intro j hj1 hj2
        have hj5 : j < 5 := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [limb]
    exact Aeneas.Std.Array.ext _ _ hval
  unfold f5w24_weights.field_f
  rw [bind_lift, bind_lift, bind_lift]
  dsimp only [off, off20] at hb_ok
  rw [hb_ok, bind_ok]
  have hsi : ∀ (m : Usize) (hm : m.val < 20), Slice.index_usize b m = Result.ok (b.val[m.val]'(by omega)) :=
    fun m hm => by simp [Slice.index_usize, List.getElem?_eq_getElem (by omega : m.val < b.val.length)]
  simp only [hsi 0#usize (by decide), hsi 1#usize (by decide), hsi 2#usize (by decide), hsi 3#usize (by decide),
    hsi 4#usize (by decide), hsi 5#usize (by decide), hsi 6#usize (by decide), hsi 7#usize (by decide),
    hsi 8#usize (by decide), hsi 9#usize (by decide), hsi 10#usize (by decide), hsi 11#usize (by decide),
    hsi 12#usize (by decide), hsi 13#usize (by decide), hsi 14#usize (by decide), hsi 15#usize (by decide),
    hsi 16#usize (by decide), hsi 17#usize (by decide), hsi 18#usize (by decide), hsi 19#usize (by decide),
    bind_ok, bind_lift]
  have h0 := h4 0 (by decide); have h1 := h4 1 (by decide); have h2 := h4 2 (by decide)
  have h3 := h4 3 (by decide); have h4' := h4 4 (by decide)
  simp only [UScalar.ofNatCore_val_eq]
  apply congrArg Result.ok
  refine Eq.trans ?_ hq_eq
  dsimp only [Array.make]; congr 1
  simp only [List.cons.injEq, and_true]
  exact ⟨h0, h1, h2, h3, h4'⟩

/-- Reading a 40-byte slice equal to `decicBytes d` via `f5w24_weights.field_g` recovers `d`. -/
theorem field_g_refines (bs : Slice U8) (i : Usize) (d : Decic)
    (hlen : 40 * i.val + 40 ≤ bs.val.length) (hi : 40 * i.val + 40 ≤ 2 ^ 30)
    (hslice : ProverRefine2.bytes ((bs.val.drop (40 * i.val)).take 40) = decicBytes d) :
    f5w24_weights.field_g bs i = Result.ok d := by
  let off := Usize.wrapping_mul 40#usize i
  let off40 := Usize.wrapping_add off 40#usize
  have h20 : (20#usize).val = 20 := rfl
  have h40 : (40#usize).val = 40 := rfl
  have hoff : off.val = 40 * i.val := usize_mul_wrap_eq 40#usize i (by rw [h40]; omega)
  have hoff40 : off40.val = 40 * i.val + 40 := by
    rw [usize_add_wrap_eq off 40#usize (by rw [hoff, h40]; omega), hoff, h40]
  obtain ⟨b, hb_ok, hb_v⟩ := slice_index_range_u8_ok bs off off40 (by omega) (by omega)
  have hb_len : b.val.length = 40 := by rw [hb_v, List.length_take, List.length_drop]; omega
  obtain ⟨s0, hs0_ok, hs0_v⟩ := slice_index_range_to_u8_ok b 20#usize (by omega)
  obtain ⟨s1, hs1_ok, hs1_v⟩ := slice_index_range_u8_ok b 20#usize 40#usize (by decide) (by omega)
  have hb_bytes : ProverRefine2.bytes b.val = quinticBytes d.lo ++ quinticBytes d.hi := by
    rw [hb_v, hoff, show off40.val - 40 * i.val = 40 by omega]; exact hslice
  have hlo : ProverRefine2.bytes ((s0.val.drop 0).take 20) = quinticBytes d.lo := by
    rw [List.drop_zero, hs0_v, h20, List.take_take, Nat.min_self]
    have : ProverRefine2.bytes (b.val.take 20) = (ProverRefine2.bytes b.val).take 20 := by
      simp [ProverRefine2.bytes, List.map_take]
    rw [this, hb_bytes, List.take_append_of_le_length (by rw [quinticBytes_len]),
        List.take_of_length_le (by rw [quinticBytes_len])]
  have hhi : ProverRefine2.bytes ((s1.val.drop 0).take 20) = quinticBytes d.hi := by
    rw [List.drop_zero, hs1_v, h20, h40, List.take_take, Nat.min_self]
    have : ProverRefine2.bytes ((b.val.drop 20).take 20) = ((ProverRefine2.bytes b.val).drop 20).take 20 := by
      simp [ProverRefine2.bytes, List.map_take, List.map_drop]
    rw [this, hb_bytes, List.drop_append_of_le_length (by rw [quinticBytes_len]),
        List.drop_eq_nil_of_le (by rw [quinticBytes_len]), List.nil_append,
        List.take_of_length_le (by rw [quinticBytes_len])]
  have hf0 := field_f_refines s0 0#usize d.lo (by rw [hs0_v, h20, List.length_take]; change 20 * 0 + 20 ≤ _; omega) (by decide) (by simpa using hlo)
  have hf1 := field_f_refines s1 0#usize d.hi (by rw [hs1_v, h20, h40, List.length_take, List.length_drop]; change 20 * 0 + 20 ≤ _; omega) (by decide) (by simpa using hhi)
  unfold f5w24_weights.field_g
  rw [bind_lift, bind_lift, bind_lift]
  dsimp only [off, off40] at hb_ok
  rw [hb_ok, bind_ok, hs0_ok, bind_ok, hf0, bind_ok, hs1_ok, bind_ok, hf1, bind_ok]

/-! ### 3. `f5w24_prover.distinct_sorted` refinement -/

private theorem listDedup_pairwise_lt (l : List U32) (hsort : List.Pairwise (· ≤ ·) (l.map (·.val))) :
    List.Pairwise (· < ·) ((listDedup l).map (·.val)) := by
  induction l with
  | nil => simp [listDedup]
  | cons a xs ih =>
    cases xs with
    | nil => simp [listDedup]
    | cons b ys =>
      simp only [listDedup]
      have hsort_tail : List.Pairwise (· ≤ ·) ((b :: ys).map (·.val)) := (List.pairwise_cons.mp hsort).2
      have ha_le : ∀ x ∈ (b :: ys).map (·.val), a.val ≤ x := (List.pairwise_cons.mp hsort).1
      by_cases hab : a = b
      · rw [ite_eq_left hab]; exact ih hsort_tail
      · rw [ite_eq_right hab, List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hsort_tail⟩
        intro y hy
        have hmem_sub : ∀ (z : U32) (m : List U32), z ∈ listDedup m → z ∈ m := by
          intro z m; induction m with
          | nil => simp [listDedup]
          | cons u vs ihv =>
            cases vs with
            | nil => simp [listDedup]
            | cons v ws =>
              simp only [listDedup]; split_ifs
              · intro h; exact List.mem_cons_of_mem u (ihv h)
              · intro h; rcases List.mem_cons.mp h with rfl | h2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem u (ihv h2)
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hz_in : z ∈ b :: ys := hmem_sub z (b :: ys) hz
        have hle_b : a.val ≤ b.val := ha_le b.val (by simp)
        have hlt_b : a.val < b.val := lt_of_le_of_ne hle_b (fun heq => hab (UScalar.val_eq_imp _ _ heq))
        have hb_le_z : b.val ≤ z.val := by
          rcases List.mem_cons.mp hz_in with rfl | hz_ys
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort_tail).1 z.val (List.mem_map_of_mem hz_ys)
        omega

private theorem listDedup_mem_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ listDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons a xs ih =>
    cases xs with
    | nil => simp [listDedup]
    | cons b ys =>
      simp only [listDedup]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab, ih]

private theorem listDedup_length_le {α : Type} [DecidableEq α] (l : List α) :
    (listDedup l).length ≤ l.length := by
  induction l with
  | nil => simp [listDedup]
  | cons a xs ih =>
    cases xs with
    | nil => simp [listDedup]
    | cons b ys =>
      simp only [listDedup]
      by_cases hab : a = b
      · rw [ite_eq_left hab]; simp only [List.length_cons] at ih ⊢; omega
      · rw [ite_eq_right hab]; simp only [List.length_cons] at ih ⊢; omega

/-- **Headline `distinct_sorted` refinement**: under `SliceSortUnstableU32Spec` and
`VecDedupU32Spec`, `distinct_sorted queries folded` returns a strictly increasing non-empty
list of length `≤ 21` whose elements are precisely `{ queries[i] }` (if `folded = false`)
or `{ queries[i] / 4 }` (if `folded = true`). -/
theorem distinct_sorted_refines
    (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (queries : Array U32 21#usize) (folded : Bool)
    (hq_lt : ∀ i : Fin 21, (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val < 2097152) :
    ∃ out : alloc.vec.Vec U32,
      f5w24_prover.distinct_sorted queries folded = Result.ok out ∧
      0 < out.val.length ∧ out.val.length ≤ 21 ∧
      List.Pairwise (· < ·) (out.val.map (·.val)) ∧
      (∀ x ∈ out.val, x.val < if folded then 524288 else 2097152) ∧
      (∀ v : ℕ, v ∈ out.val.map (·.val) ↔
        ∃ i : Fin 21, v = if folded then (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val / 4
                          else (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 21) (acc : alloc.vec.Vec U32)
      (hacc_l : acc.val.length = i.val)
      (hacc_v : ∀ (k : ℕ) (hk : k < i.val),
        (acc.val[k]'(by omega)).val =
          if folded then (queries.val[k]'(by rw [queries.property]; change k < 21; omega)).val / 4
          else (queries.val[k]'(by rw [queries.property]; change k < 21; omega)).val),
      ∃ out : alloc.vec.Vec U32,
        f5w24_prover.distinct_sorted_loop { start := i, «end» := QUERIES } queries folded acc = Result.ok out ∧
        ∃ hol : out.val.length = 21,
        ∀ k : Fin 21, (out.val[k.val]'(by rw [hol]; exact k.isLt)).val =
          if folded then (queries.val[k.val]'(by rw [queries.property]; exact k.isLt)).val / 4
          else (queries.val[k.val]'(by rw [queries.property]; exact k.isLt)).val := by
    intro rem; induction rem with
    | zero =>
      intro i hi acc hacc_l hacc_v
      have hie : i = QUERIES := UScalar.val_eq_imp _ _ (by rw [QUERIES]; change i.val = 21; omega)
      subst hie
      refine ⟨acc, ?_, ⟨by rw [QUERIES] at hacc_l; exact hacc_l, fun k => hacc_v k.val (by rw [QUERIES]; exact k.isLt)⟩⟩
      unfold f5w24_prover.distinct_sorted_loop; rw [loop]; dsimp only
      unfold f5w24_prover.distinct_sorted_loop.body
      rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi acc hacc_l hacc_v
      have hilt : i.val < 21 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt_w i QUERIES (by rw [QUERIES]; exact hilt) (by rw [QUERIES]; decide)
      have hgi := arr_idx_w queries i (by rw [queries.property]; exact hilt)
      let qi := queries.val[i.val]'(by rw [queries.property]; exact hilt)
      have hpush_step : ∃ (x : U32) (acc1 : alloc.vec.Vec U32),
          (if folded then do let i1 ← Array.index_usize queries i; let i2 ← i1 / 4#u32; alloc.vec.Vec.push acc i2
           else do let i1 ← Array.index_usize queries i; alloc.vec.Vec.push acc i1) = Result.ok acc1 ∧
          acc1.val = acc.val ++ [x] ∧
          x.val = if folded then qi.val / 4 else qi.val := by
        cases folded with
        | true =>
          obtain ⟨qd, hdiv, hqdv⟩ := UScalar.div_spec (x := qi) (y := 4#u32) (by decide)
          obtain ⟨acc1, hp, hv⟩ := vec_push_ok' acc qd (by omega)
          exact ⟨qd, acc1, by rw [ite_eq_left rfl, hgi, bind_ok, hdiv, bind_ok, hp], hv, by change qd.val = qi.val / 4; exact hqdv⟩
        | false =>
          obtain ⟨acc1, hp, hv⟩ := vec_push_ok' acc qi (by omega)
          exact ⟨qi, acc1, by rw [ite_eq_right (by decide), hgi, bind_ok, hp], hv, rfl⟩
      obtain ⟨x, acc1, hstep, hacc1_v, hx_v⟩ := hpush_step
      obtain ⟨out, hrest, ⟨hout_l, hout_v⟩⟩ := ih i1 (by change i.val + 1 + rem = 21; omega) acc1
        (by rw [hacc1_v, List.length_append, hacc_l]; rfl)
        (fun k hk => by
          by_cases hki : k < i.val
          · have : acc1.val[k]'(by rw [hacc1_v, List.length_append, hacc_l]; change k < i.val + 1 at hk; omega) = acc.val[k]'(by omega) := by
              simp [hacc1_v, List.getElem_append_left (by omega : k < acc.val.length)]
            rw [this]; exact hacc_v k hki
          · have hke : k = i.val := by change k < i.val + 1 at hk; omega
            subst hke
            have : acc1.val[i.val]'(by rw [hacc1_v, List.length_append, hacc_l]; simp) = x := by
              simp [hacc1_v, List.getElem_append_right (by omega : acc.val.length ≤ i.val), hacc_l]
            rw [this, hx_v])
      refine ⟨out, ?_, ⟨hout_l, hout_v⟩⟩
      unfold f5w24_prover.distinct_sorted_loop; rw [loop]; dsimp only
      unfold f5w24_prover.distinct_sorted_loop.body
      rw [hnext, prod_bind_ok]; dsimp only
      cases folded with
      | true =>
        simp only [↓reduceIte] at hstep ⊢
        rw [hgi, bind_ok] at hstep ⊢
        obtain ⟨qd, hdiv, _⟩ := UScalar.div_spec (x := qi) (y := 4#u32) (by decide)
        rw [hdiv, bind_ok] at hstep ⊢
        rw [hstep, bind_ok, bind_ok]; exact hrest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        rw [hgi, bind_ok] at hstep ⊢
        rw [hstep, bind_ok, bind_ok]; exact hrest
  let v0 := alloc.vec.Vec.with_capacity U32 QUERIES
  obtain ⟨v1, hv1_ok, ⟨hv1_len, hv1_v⟩⟩ := hloop 21 0#usize (by decide) v0 (by simp [v0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (fun _ h => by simp at h)
  have hdm := vec_deref_mut_ok v1
  obtain ⟨s1, hs1_ok, hs1_perm, hs1_pw⟩ := hsort (Slice.from v1.val v1.property)
  let v2 : alloc.vec.Vec U32 := alloc.vec.Vec.from s1.val s1.property
  obtain ⟨v3, hv3_ok, hv3_v⟩ := hdedup v2
  have hv2_perm : v2.val.Perm v1.val := by
    have h1 : v2.val = s1.val := by
      dsimp only [v2, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.val, Slice.from]
      exact Data.ListN.ListN.from_to_inverse
    have h2 : (Slice.from v1.val v1.property).val = v1.val := by
      dsimp only [Slice.from, Slice.val]; exact Data.ListN.ListN.from_to_inverse
    rw [h1]; exact hs1_perm.trans (by rw [h2])
  have hv3_mem : ∀ x : U32, x ∈ v3.val ↔ x ∈ v1.val := fun x => by
    rw [hv3_v, listDedup_mem_iff]; exact hv2_perm.mem_iff
  have hv3_ne : 0 < v3.val.length := by
    have h0 : v1.val[0]'(by omega) ∈ v3.val := (hv3_mem _).mpr (List.getElem_mem _)
    exact List.length_pos_of_mem h0
  have hv3_le : v3.val.length ≤ 21 := by
    rw [hv3_v]; exact (listDedup_length_le v2.val).trans (by rw [hv2_perm.length_eq, hv1_len])
  have hv3_pw : List.Pairwise (· < ·) (v3.val.map (·.val)) := by
    have h1 : v2.val = s1.val := by
      dsimp only [v2, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.val, Slice.from]
      exact Data.ListN.ListN.from_to_inverse
    rw [hv3_v]; exact listDedup_pairwise_lt v2.val (by rw [h1]; exact List.pairwise_map.mpr hs1_pw)
  refine ⟨v3, ?_, hv3_ne, hv3_le, hv3_pw, ?_, ?_⟩
  · unfold f5w24_prover.distinct_sorted
    dsimp only [v0] at hv1_ok
    dsimp only
    rw [hv1_ok, bind_ok, bind_lift]
    dsimp only [alloc.vec.Vec.deref_mut]
    have hveq : v1.slice = Slice.from v1.val v1.property := by
      apply Aeneas.Std.Slice.ext; dsimp only [Slice.from, Slice.val, alloc.vec.Vec.val]
      exact (Data.ListN.ListN.from_to_inverse).symm
    change (do let s1' ← core.slice.Slice.sort_unstable core.cmp.OrdU32 v1.slice
               alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 { slice := s1' }) = Result.ok v3
    rw [hveq, hs1_ok, bind_ok]
    have hfeq : ({ slice := s1 } : alloc.vec.Vec U32) = v2 := by
      dsimp only [v2, alloc.vec.Vec.from, Slice.val]; congr 1
      apply Aeneas.Std.Slice.ext; dsimp only [Slice.val]
      exact (Data.ListN.ListN.from_to_inverse).symm
    rw [hfeq]; exact hv3_ok
  · intro x hx
    have hx1 := (hv3_mem x).mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx1
    rw [hv1_v ⟨k, by omega⟩]
    have hq : (queries.val[k]'(by rw [queries.property]; change k < 21; omega)).val < 2097152 := hq_lt ⟨k, by omega⟩
    cases folded <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  · intro v; constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      have hx1 := (hv3_mem x).mp hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx1
      exact ⟨⟨k, by omega⟩, hv1_v ⟨k, by omega⟩⟩
    · rintro ⟨i, rfl⟩
      have hi1 : v1.val[i.val]'(by omega) ∈ v3.val := (hv3_mem _).mpr (List.getElem_mem _)
      exact List.mem_map.mpr ⟨v1.val[i.val]'(by omega), hi1, hv1_v i⟩

/-! ### 4. `f5w24_prover.append_openings` refinement -/

/-- Exact 928-byte opening record for query index `u < 2^21`:
`c1_leaf (512 B) ++ c2_leaf (160 B) ++ c1_salt (32 B) ++ c2_salt (32 B) ++ folded_leaf (160 B) ++ folded_salt (32 B)`.
Matches `V2.ZK3.Campaign.Seeded.Online.Wire.opening` (`Priv/P12/Wire.lean:36-39`). -/
def openingBytes (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (u : ℕ) (hu : u < V2.Sound.N) : Bytes :=
  let c1b := c1LeafBytes (c1Col32 base_coeffs d_coeffs) u hu
  let c2b := c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) u hu
  let s1 := octets (value (O (saltKey c1_salt_seed u)))
  let s2 := octets (value (O (saltKey c2_salt_seed u)))
  let fl := (List.ofFn (fun s : Fin 4 =>
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      let lo : F := (decicBasis evalG).1
      let hi : F := (decicBasis evalG).2
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten)).flatten
  let sf := octets (value (O (saltKey folded_salt_seed (u / 4))))
  c1b ++ c2b ++ s1 ++ s2 ++ fl ++ sf

private theorem basis_value_w {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl

private theorem quinticBytes_eq_basis (q : Quintic) (hq : CanonF q) :
    quinticBytes q = (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (absF q) i).val)).flatten := by
  have hc : ∀ i : Fin 5, (Payload.quinticBasis (absF q) i).val = (limb q i.val).val := fun i => by
    have hpb : Payload.quinticBasis (absF q) = fun j : Fin 5 => absM31 (limb q j.val) := by
      apply Payload.quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, Payload.quinticBasis, basis_value_w]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
        pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      unfold absF eval5; simp only [← add_assoc]
    rw [hpb]; unfold absM31
    have hm : CanonM31 (limb q i.val) := by
      fin_cases i; exact hq.1; exact hq.2.1; exact hq.2.2.1; exact hq.2.2.2.1; exact hq.2.2.2.2
    exact ZMod.val_natCast_of_lt hm
  unfold quinticBytes
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    Fin.val_zero, Fin.val_succ, hc, List.append_assoc]

private theorem decicBytes_eq_basis (d : Decic) (hd : CanonG d) :
    decicBytes d =
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (absG d)).1 i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (absG d)).2 i).val)).flatten := by
  have hdb : decicBasis (absG d) = (absF d.lo, absF d.hi) := by
    apply decicBasis.symm.injective
    rw [Equiv.symm_apply_apply, decicBasis, Equiv.symm_trans_apply, basis_value_w]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, absG]
    dsimp only [Equiv.coe_fn_symm_mk]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  rw [hdb, decicBytes, quinticBytes_eq_basis d.lo hd.1, quinticBytes_eq_basis d.hi hd.2]

private theorem openingBytes_len (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (u : ℕ) (hu : u < V2.Sound.N) :
    (openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
      c1_salt_seed c2_salt_seed folded_salt_seed u hu).length = 928 := by
  unfold openingBytes
  have h1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) u hu).length = 512 := by
    unfold c1LeafBytes; exact List.length_ofFn
  have h2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) u hu).length = 160 := by
    unfold c2LeafBytes; exact List.length_ofFn
  have hfl : ((List.ofFn (fun s : Fin 4 =>
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      let lo : F := (decicBasis evalG).1
      let hi : F := (decicBasis evalG).2
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis lo i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis hi i).val)).flatten)).flatten).length = 160 := by
    have h40 : ∀ s : Fin 4,
        ((List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ j : Fin 256, q1f j *
          algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8)))).1 i).val)).flatten ++
         (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ j : Fin 256, q1f j *
          algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8)))).2 i).val)).flatten).length = 40 := by
      intro _; simp [le32]
    have hl := V2.ZK3.Campaign.Seeded.Online.Wire.lengthOf _ 40 h40
    exact hl
  rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append,
      h1, h2, hfl]; simp only [octets, List.length_ofFn]

/-- **Headline `append_openings` refinement**: appends exact `21 × 928 = 19,488` bytes of
`openingBytes` onto `pref` and never fails (`Err Query` is unreachable for valid queries `< 2^21`). -/
theorem append_openings_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (hrev : U32ReverseBitsExactSpec)
    (pref : alloc.vec.Vec U8) (hpref_len : pref.val.length ≤ 20000)
    (queries : Array U32 21#usize)
    (hq_lt : ∀ i : Fin 21, (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val < V2.Sound.N)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))
    (q1 : Slice Decic) (hq1_len : q1.val.length = 256)
    (hq1_c : ∀ j : Fin 256, CanonG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt)))
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block) :
    let q1f : Fin 256 → G := fun j => absG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt))
    ∃ pref1 : alloc.vec.Vec U8,
      f5w24_prover.append_openings inst hash pref queries base_coeffs h1_coeffs h2_coeffs d_coeffs
        q1 c1_salt_seed c2_salt_seed folded_salt_seed = Result.ok (core.result.Result.Ok (), pref1) ∧
      pref1.val.length = pref.val.length + 19488 ∧
      ProverRefine2.bytes pref1.val = ProverRefine2.bytes pref.val ++
        (List.ofFn (fun i : Fin 21 =>
          openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
            c1_salt_seed c2_salt_seed folded_salt_seed
            (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val (hq_lt i))).flatten := by
  dsimp only
  let q1f : Fin 256 → G := fun j => absG (q1.val[j.val]'(by rw [hq1_len]; exact j.isLt))
  have hN : V2.Sound.N = 2097152 := rfl
  -- Inner loop: 4 evaluations of q1 at 4 * f_idx + s
  have hinner : ∀ (f_idx : Usize) (hf : f_idx.val < 524288) (rem : ℕ) (s : Usize) (_ : s.val + rem = 4)
      (p : alloc.vec.Vec U8) (hp_len : p.val.length + 40 * rem ≤ 100000),
      ∃ p1 : alloc.vec.Vec U8,
        f5w24_prover.append_openings_loop0_loop0 { start := s, «end» := 4#usize } p q1 f_idx = Result.ok p1 ∧
        p1.val.length = p.val.length + 40 * rem ∧
        ProverRefine2.bytes p1.val = ProverRefine2.bytes p.val ++
          (List.ofFn (fun d : Fin rem =>
            let evalG : G := ∑ j : Fin 256, q1f j *
              algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (Domain.factored (4 * f_idx.val + (s.val + d.val))).1 ^ 2 - 1) j.val 8))
            (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 i).val)).flatten ++
            (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 i).val)).flatten)).flatten := by
    intro f_idx hf rem; induction rem with
    | zero =>
      intro s hs p _
      have hse : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
      subst hse
      refine ⟨p, ?_, by simp, by simp⟩
      unfold f5w24_prover.append_openings_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.append_openings_loop0_loop0.body
      rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro s hs p hp_len
      have hslt : s.val < 4 := by omega
      let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt_w s 4#usize hslt (by decide)
      let i0 := Usize.wrapping_mul 4#usize f_idx
      let idx := Usize.wrapping_add i0 s
      have hi0 : i0.val = 4 * f_idx.val := usize_mul_wrap_eq 4#usize f_idx (by change 4 * f_idx.val ≤ 2 ^ 30; omega)
      have hidx : idx.val = 4 * f_idx.val + s.val := by
        rw [usize_add_wrap_eq i0 s (by omega), hi0]
      obtain ⟨v, hv_ok, hv_c, hv_a⟩ := eval_q1_at_g_refines q1 hq1_len hq1_c idx (by omega)
      obtain ⟨ba, hba_ok, hba_b⟩ := g_to_le_bytes v
      have h40 : (40#usize).val = 40 := rfl
      obtain ⟨p_m, hext, hpm_v⟩ := vec_extend_u8 p (Array.to_slice ba)
        (by rw [Array.val_to_slice, ba.property, h40]; omega)
      have hpm_len : p_m.val.length = p.val.length + 40 := by
        rw [hpm_v, List.length_append, Array.val_to_slice, ba.property, h40]
      obtain ⟨p_o, hrest, hpol, hpob⟩ := ih s1 (by change s.val + 1 + rem = 4; omega) p_m (by rw [hpm_len]; omega)
      refine ⟨p_o, ?_, by omega, ?_⟩
      · have hbody : f5w24_prover.append_openings_loop0_loop0.body q1 f_idx { start := s, «end» := 4#usize } p =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, p_m)) := by
          unfold f5w24_prover.append_openings_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, bind_lift]
          dsimp only [i0, idx] at hv_ok
          rw [hv_ok, bind_ok, hba_ok, bind_ok, bind_lift, hext, bind_ok]
        unfold f5w24_prover.append_openings_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hpob, hpm_v, bytes_append, Array.val_to_slice, hba_b, decicBytes_eq_basis v hv_c, hv_a, hidx]
        rw [List.append_assoc]; apply congrArg (ProverRefine2.bytes p.val ++ ·)
        rw [List.ofFn_succ (n := rem), List.flatten_cons]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · simp [q1f]
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext d
          have heq : s1.val + d.val = s.val + d.succ.val := by change s.val + 1 + d.val = s.val + (d.val + 1); omega
          simp only [heq]
  -- Outer loop: 21 queries
  have houter : ∀ (rem : ℕ) (qi : Usize) (_ : qi.val + rem = 21) (p : alloc.vec.Vec U8)
      (hp_len : p.val.length = pref.val.length + 928 * qi.val),
      ∃ p1 : alloc.vec.Vec U8,
        f5w24_prover.append_openings_loop0 inst hash p queries base_coeffs h1_coeffs h2_coeffs d_coeffs
          q1 c1_salt_seed c2_salt_seed folded_salt_seed qi = Result.ok (p1, QUERIES) ∧
        p1.val.length = pref.val.length + 19488 ∧
        ProverRefine2.bytes p1.val = ProverRefine2.bytes p.val ++
          (List.ofFn (fun d : Fin rem =>
            openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
              c1_salt_seed c2_salt_seed folded_salt_seed
              (queries.val[qi.val + d.val]'(by rw [queries.property]; change qi.val + d.val < 21; omega)).val
              (hq_lt ⟨qi.val + d.val, by omega⟩))).flatten := by
    intro rem; induction rem with
    | zero =>
      intro qi hqi p hp_len
      have hqe : qi = QUERIES := UScalar.val_eq_imp _ _ (by rw [QUERIES]; change qi.val = 21; omega)
      subst hqe
      refine ⟨p, ?_, by rw [QUERIES] at hp_len; change p.val.length = pref.val.length + 928 * 21 at hp_len; omega, by simp⟩
      unfold f5w24_prover.append_openings_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.append_openings_loop0.body
      rw [ite_eq_right (by simp), bind_ok]
    | succ rem ih =>
      intro qi hqi p hp_len
      have hqlt : qi.val < 21 := by omega
      have hgi := arr_idx_w queries qi (by rw [queries.property]; exact hqlt)
      let u32 := queries.val[qi.val]'(by rw [queries.property]; exact hqlt)
      have hu_lt : u32.val < 2097152 := by simpa [hN] using hq_lt ⟨qi.val, hqlt⟩
      let u_us : Usize := UScalar.cast .Usize u32
      have hu_us : u_us.val = u32.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
      have hfi_ok := fibre_index_new_ok u_us (by omega)
      obtain ⟨c1_leaf, c2_leaf, hof_ok, hc1_b, hc2_b⟩ :=
        open_fibre_f5_refines hrev u_us (by rw [hu_us, hN]; exact hu_lt) base_coeffs h1_coeffs h2_coeffs d_coeffs
          hbase hh1 hh2 hd
      have h512 : (512#usize).val = 512 := rfl
      have h160 : (160#usize).val = 160 := rfl
      have h32 : (32#usize).val = 32 := rfl
      obtain ⟨p1, hext1, hp1_v⟩ := vec_extend_u8 p (Array.to_slice c1_leaf)
        (by rw [Array.val_to_slice, c1_leaf.property, h512]; omega)
      obtain ⟨p2, hext2, hp2_v⟩ := vec_extend_u8 p1 (Array.to_slice c2_leaf)
        (by rw [hp1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, c1_leaf.property, c2_leaf.property, h512, h160]; omega)
      have hget_ok : aspis_core.r0.domain.FibreIndex.get u_us = Result.ok u_us := rfl
      have hs1_ok := salt_at_refines inst hash O hO c1_salt_seed u_us (by omega)
      have hs2_ok := salt_at_refines inst hash O hO c2_salt_seed u_us (by omega)
      obtain ⟨p3, hext3, hp3_v⟩ := vec_extend_u8 p2 (Array.to_slice (O (saltKey c1_salt_seed u_us.val)))
        (by rw [hp2_v, List.length_append, hp1_v, List.length_append, Array.val_to_slice, Array.val_to_slice,
                Array.val_to_slice, c1_leaf.property, c2_leaf.property, (O _).property, h512, h160, h32]; omega)
      obtain ⟨p4, hext4, hp4_v⟩ := vec_extend_u8 p3 (Array.to_slice (O (saltKey c2_salt_seed u_us.val)))
        (by rw [hp3_v, List.length_append, hp2_v, List.length_append, hp1_v, List.length_append,
                Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
                c1_leaf.property, c2_leaf.property, (O _).property, (O _).property, h512, h160, h32]; omega)
      have hp4_len : p4.val.length = p.val.length + 736 := by
        rw [hp4_v, List.length_append, hp3_v, List.length_append, hp2_v, List.length_append, hp1_v, List.length_append,
            Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
            c1_leaf.property, c2_leaf.property, (O _).property, (O _).property]
        simp only [h512, h160, h32]
      let f_idx : Usize := UScalar.ofNatCore (u_us.val / 4) (usize_lt_pow_big _ (by omega))
      have hdiv_ok : u_us / 4#usize = Result.ok f_idx := by
        obtain ⟨qd, hq_ok, hq_v⟩ := UScalar.div_spec (x := u_us) (y := 4#usize) (by decide)
        rw [hq_ok]; exact congrArg Result.ok (UScalar.val_eq_imp qd f_idx hq_v)
      obtain ⟨p5, hp5_ok, hp5_len, hp5_b⟩ := hinner f_idx (by change u_us.val / 4 < 524288; omega) 4 0#usize (by decide) p4 (by omega)
      have hsf_ok := salt_at_refines inst hash O hO folded_salt_seed f_idx (by change u_us.val / 4 < 2 ^ 32; omega)
      obtain ⟨p6, hext6, hp6_v⟩ := vec_extend_u8 p5 (Array.to_slice (O (saltKey folded_salt_seed f_idx.val)))
        (by rw [Array.val_to_slice, (O _).property, hp5_len, h32]; omega)
      let qi1 := Usize.wrapping_add qi 1#usize
      have hqi1 : qi1.val = qi.val + 1 := usize_add_wrap_eq qi 1#usize (by change qi.val + 1 ≤ 2 ^ 30; omega)
      have hp6_len : p6.val.length = pref.val.length + 928 * qi1.val := by
        rw [hp6_v, List.length_append, Array.val_to_slice, (O _).property, hp5_len, hp4_len, hp_len, hqi1, h32]; omega
      obtain ⟨p_o, hrest, hpol, hpob⟩ := ih qi1 (by omega) p6 hp6_len
      refine ⟨p_o, ?_, hpol, ?_⟩
      · have hbody : f5w24_prover.append_openings_loop0.body inst hash queries base_coeffs h1_coeffs h2_coeffs d_coeffs
            q1 c1_salt_seed c2_salt_seed folded_salt_seed p qi =
            Result.ok (ControlFlow.cont (p6, qi1)) := by
          unfold f5w24_prover.append_openings_loop0.body
          rw [ite_eq_left (show qi < QUERIES by rw [QUERIES]; exact hqlt), hgi, bind_ok, bind_lift]
          dsimp only [u_us] at hfi_ok hof_ok hget_ok hs1_ok hs2_ok hdiv_ok
          rw [hfi_ok, bind_ok]; dsimp only
          rw [hof_ok, prod_bind_ok, bind_lift, hext1, bind_ok, bind_lift, hext2, bind_ok,
              hget_ok, bind_ok, hs1_ok, bind_ok, bind_lift]
          have hext3' : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p2
              (Array.to_slice (saltBlock O c1_salt_seed u_us.val)) = Result.ok p3 := hext3
          have hext4' : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p3
              (Array.to_slice (saltBlock O c2_salt_seed u_us.val)) = Result.ok p4 := hext4
          have hext6' : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 p5
              (Array.to_slice (saltBlock O folded_salt_seed f_idx.val)) = Result.ok p6 := hext6
          rw [hext3', bind_ok, hs2_ok, bind_ok, bind_lift, hext4', bind_ok, hdiv_ok, bind_ok,
              hp5_ok, bind_ok, hsf_ok, bind_ok, bind_lift, hext6', bind_ok, bind_lift]
        unfold f5w24_prover.append_openings_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hpob, hp6_v, bytes_append, Array.val_to_slice, hp5_b, hp4_v, bytes_append, Array.val_to_slice,
            hp3_v, bytes_append, Array.val_to_slice, hp2_v, bytes_append, Array.val_to_slice,
            hp1_v, bytes_append, Array.val_to_slice, hc1_b, hc2_b, ← octets_value, ← octets_value, ← octets_value]
        simp only [List.append_assoc]
        apply congrArg (ProverRefine2.bytes p.val ++ ·)
        rw [List.ofFn_succ (n := rem), List.flatten_cons, openingBytes]
        simp only [List.append_assoc, hu_us, show f_idx.val = u32.val / 4 by change u_us.val / 4 = _; omega]
        refine congrArg (c1LeafBytes _ _ _ ++ ·) (congrArg (c2LeafBytes _ _ _ ++ ·)
          (congrArg (octets _ ++ ·) (congrArg (octets _ ++ ·) (congrArg₂ (· ++ ·) ?_ (congrArg (octets _ ++ ·) ?_)))))
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext s; simp only [show (0#usize).val = 0 from rfl, Fin.val_zero, Nat.zero_add, Nat.add_zero]; rfl
        · apply congrArg List.flatten; apply congrArg List.ofFn; funext d
          have heq : qi1.val + d.val = qi.val + d.succ.val := by rw [hqi1]; change qi.val + 1 + d.val = qi.val + (d.val + 1); omega
          simp only [heq]
  obtain ⟨p1, hloop_ok, hp1_len, hp1_b⟩ := houter 21 0#usize (by decide) pref (by simp)
  refine ⟨p1, ?_, hp1_len, ?_⟩
  · unfold f5w24_prover.append_openings
    rw [hloop_ok, prod_bind_ok]; simp
  · rw [hp1_b]; apply congrArg (ProverRefine2.bytes pref.val ++ ·)
    apply congrArg List.flatten; apply congrArg List.ofFn; funext i; simp [q1f]

/-! ### 5. `append_paths.append_slot` and `compute_geometry_hints_f5` refinements -/

/-- **Headline `append_slot` refinement**: when `mp.len ≤ 32 * cap`, returns `Ok ()` and
appends `mp` padded with trailing `0` bytes to exact length `32 * cap`, matching `Wire.pad`. -/
theorem append_slot_refines (pref mp : alloc.vec.Vec U8) (cap : Usize)
    (hcap : cap.val ≤ 1024) (hpref : pref.val.length ≤ 100000)
    (hle : mp.val.length ≤ 32 * cap.val) :
    ∃ pref2 : alloc.vec.Vec U8,
      f5w24_prover.append_paths.append_slot pref mp cap = Result.ok (core.result.Result.Ok (), pref2) ∧
      pref2.val.length = pref.val.length + 32 * cap.val ∧
      ProverRefine2.bytes pref2.val = ProverRefine2.bytes pref.val ++
        (ProverRefine2.bytes mp.val ++ List.replicate (32 * cap.val - mp.val.length) 0) := by
  have h32 : (32#usize).val = 32 := rfl
  let sb := Usize.wrapping_mul cap 32#usize
  have hsb : sb.val = 32 * cap.val := by
    rw [usize_mul_wrap_eq cap 32#usize (by rw [h32]; omega), h32]; omega
  have hnot_gt : ¬ (alloc.vec.Vec.len mp > sb) := by
    change ¬ (mp.val.length > sb.val); omega
  obtain ⟨pref1, hext, hp1_v⟩ := vec_extend_u8 pref (alloc.vec.Vec.deref mp)
    (by rw [vec_deref_val_w]; omega)
  have hp1_len : pref1.val.length = pref.val.length + mp.val.length := by
    rw [hp1_v, List.length_append, vec_deref_val_w]
  let rem_u := Usize.wrapping_sub sb (alloc.vec.Vec.len mp)
  have hrem_v : rem_u.val = 32 * cap.val - mp.val.length := by
    rw [usize_sub_wrap_eq sb (alloc.vec.Vec.len mp) (by change mp.val.length ≤ sb.val; omega), hsb]; rfl
  let target := Usize.wrapping_add (alloc.vec.Vec.len pref1) rem_u
  have htar_v : target.val = pref.val.length + 32 * cap.val := by
    rw [usize_add_wrap_eq (alloc.vec.Vec.len pref1) rem_u (by change pref1.val.length + rem_u.val ≤ 2 ^ 30; omega),
        hrem_v]; change pref1.val.length + (32 * cap.val - mp.val.length) = _; omega
  obtain ⟨pref2, hres, hp2_v⟩ := vec_resize_u8_ok pref1 target 0#u8 (by omega) (by omega)
  refine ⟨pref2, ?_, by rw [hp2_v, List.length_append, List.length_replicate]; omega, ?_⟩
  · unfold f5w24_prover.append_paths.append_slot
    rw [bind_lift]; dsimp only [sb] at hnot_gt
    rw [ite_eq_right hnot_gt]; dsimp only
    rw [hext, bind_ok, bind_lift, bind_lift]
    dsimp only [rem_u, target] at hres
    rw [hres, bind_ok]
  · rw [hp2_v, bytes_append, hp1_v, bytes_append, vec_deref_val_w, List.append_assoc]
    apply congrArg (ProverRefine2.bytes pref.val ++ ·)
    apply congrArg (ProverRefine2.bytes mp.val ++ ·)
    rw [show target.val - (pref.val ++ mp.val).length = 32 * cap.val - mp.val.length by rw [List.length_append]; omega]
    simp [ProverRefine2.bytes, ProverRefine2.byte]

theorem exchange_line_val (li : Line₁) :
    (Exchange.line li).val = 4 * li.1.val + li.2.val := by
  simp [Exchange.line, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem line_of_u32 (u : ℕ) (hu : u < V2.Sound.N) :
    ∃ li : Line₁, (Exchange.line li).val = u := by
  have hN : V2.Sound.N = 2097152 := rfl
  let li : Line₁ := (⟨u / 4, by omega⟩, ⟨u % 4, by omega⟩)
  refine ⟨li, ?_⟩
  rw [exchange_line_val]; dsimp only [li]; omega

private lemma zk3_mul_eq (a b : M × M) :
    V2.ZK3.Honest.Trial.Domain.mul a b = V2.ZK.Honest.Trial.Domain.mul a b := rfl

private lemma zk3_power_eq (n : ℕ) :
    V2.ZK3.Honest.Trial.Domain.power n = V2.ZK.Honest.Trial.Domain.power n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [V2.ZK3.Honest.Trial.Domain.power, V2.ZK.Honest.Trial.Domain.power, ih, zk3_mul_eq]
    rfl

private lemma zk3_factored_eq (u : ℕ) :
    V2.ZK3.Honest.Trial.Domain.factored u = V2.ZK.Honest.Trial.Domain.factored u := by
  unfold V2.ZK3.Honest.Trial.Domain.factored V2.ZK.Honest.Trial.Domain.factored
  simp only [zk3_mul_eq, zk3_power_eq]
  rfl

private lemma zk3_node_eq (i : Line₁) :
    V2.ZK3.Honest.Trial.Domain.node i = V2.ZK.Honest.Trial.Domain.node i := by
  unfold V2.ZK3.Honest.Trial.Domain.node V2.ZK.Honest.Trial.Domain.node
  rw [zk3_factored_eq]

/-- **Headline `geometry_row` refinement**: for every query `q < 2^21` corresponding to
`li : Line₁`, `geometry_row` never fails (`Err Query` is unreachable by `V2.Sound.Geom.run_divisor_ne_zero`)
and appends the exact 20 bytes `(List.ofFn fun k : Fin 5 => le32 ((divisor li k)⁻¹).val).flatten`. -/
theorem geometry_row_refines (q : U32) (li : Line₁) (hli : (Exchange.line li).val = q.val)
    (out : alloc.vec.Vec U8) (hout_len : out.val.length ≤ 1000) :
    ∃ out1 : alloc.vec.Vec U8,
      f5w24_one_tx.geometry_row q out = Result.ok (core.result.Result.Ok (), out1) ∧
      out1.val.length = out.val.length + 20 ∧
      ProverRefine2.bytes out1.val = ProverRefine2.bytes out.val ++
        (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor li k)⁻¹).val)).flatten := by
  have hq_lt : q.val < 2097152 := by rw [← hli]; exact (Exchange.line li).isLt
  let u : Usize := UScalar.cast .Usize q
  have hu : u.val = q.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
  have hfi0 := fibre_index_new_ok u (by omega)
  obtain ⟨pt, hpt_ok, hpt_x, hpt_y, hpt_fac⟩ := fast_domain_fibre_point_refines u (by omega)
  let i : Usize := UScalar.ofNatCore (u.val / 4) (usize_lt_pow_big _ (by omega))
  have hdiv_ok : u / 4#usize = Result.ok i := by
    obtain ⟨qd, hq_ok, hq_v⟩ := UScalar.div_spec (x := u) (y := 4#usize) (by decide)
    rw [hq_ok]; exact congrArg Result.ok (UScalar.val_eq_imp qd i hq_v)
  let i1 := Usize.wrapping_mul i 4#usize
  have h4u : (4#usize).val = 4 := rfl
  have h3u : (3#usize).val = 3 := rfl
  have hi1 : i1.val = 4 * (q.val / 4) := by
    rw [usize_mul_wrap_eq i 4#usize (by rw [h4u]; change u.val / 4 * 4 ≤ 2 ^ 30; omega), h4u]; change u.val / 4 * 4 = _; omega
  have hfi1 := fibre_index_new_ok i1 (by omega)
  obtain ⟨lx, hlx_ok, hlx_c, hlx_a⟩ := fast_domain_line_node_refines i1 (by omega)
  let i3 := Usize.wrapping_add i1 3#usize
  have hi3 : i3.val = 4 * (q.val / 4) + 3 := by
    rw [usize_add_wrap_eq i1 3#usize (by rw [h3u]; omega), hi1, h3u]
  have hfi2 := fibre_index_new_ok i3 (by omega)
  obtain ⟨ly, hly_ok, hly_c, hly_a⟩ := fast_domain_line_node_refines i3 (by omega)
  obtain ⟨m, hm_ok, hm_c, hm_a⟩ := m31_mul_refines lx lx hlx_c hlx_c
  obtain ⟨m1, hm1_ok, hm1_c, hm1_a⟩ := m31_double_refines m hm_c
  obtain ⟨z, hz_ok, hz_c, hz_a⟩ := m31_sub_refines m1 M31.ONE hm1_c (by rw [M31.ONE]; unfold CanonM31; decide)
  have hli1_eq : (Exchange.line (li.1, 0)).val = i1.val := by
    have h4 : 4 * li.1.val + li.2.val = q.val := by rw [← exchange_line_val]; exact hli
    have hdiv : q.val / 4 = li.1.val := by have := li.2.isLt; omega
    rw [exchange_line_val]; change 4 * li.1.val + 0 = i1.val; omega
  have hli3_eq : (Exchange.line (li.1, 3)).val = i3.val := by
    have h4 : 4 * li.1.val + li.2.val = q.val := by rw [← exchange_line_val]; exact hli
    have hdiv : q.val / 4 = li.1.val := by have := li.2.isLt; omega
    rw [exchange_line_val]; change 4 * li.1.val + 3 = i3.val; omega
  have hd0 : absM31 pt.x = Exchange.Strict.Run.divisor li 0 := by
    unfold Exchange.Strict.Run.divisor
    rw [hli, ← hu]; exact (congrArg Prod.fst hpt_fac).trans (congrArg Prod.fst (zk3_factored_eq u.val))
  have hd1 : absM31 pt.y = Exchange.Strict.Run.divisor li 1 := by
    unfold Exchange.Strict.Run.divisor
    rw [hli, ← hu]; exact (congrArg Prod.snd hpt_fac).trans (congrArg Prod.snd (zk3_factored_eq u.val))
  have hd2 : absM31 lx = Exchange.Strict.Run.divisor li 2 := by
    unfold Exchange.Strict.Run.divisor
    rw [hlx_a, ← hli1_eq]; exact zk3_node_eq (li.1, 0)
  have hd3 : absM31 ly = Exchange.Strict.Run.divisor li 3 := by
    unfold Exchange.Strict.Run.divisor
    rw [hly_a, ← hli3_eq]; exact zk3_node_eq (li.1, 3)
  have hd4 : absM31 z = Exchange.Strict.Run.divisor li 4 := by
    have hd2' : absM31 lx = Domain.node (li.1, 0) := by
      have : Exchange.Strict.Run.divisor li 2 = V2.ZK.Honest.Trial.Domain.node (li.1, 0) := rfl
      rw [hd2, this, zk3_node_eq]
    have h4eq : Exchange.Strict.Run.divisor li 4 = 2 * Domain.node (li.1, 0) ^ 2 - 1 := by
      change 2 * V2.ZK.Honest.Trial.Domain.node (li.1, 0) ^ 2 - 1 = _
      rw [← zk3_node_eq]
    rw [h4eq, hz_a, hm1_a, hm_a, show absM31 M31.ONE = 1 by rw [M31.ONE]; rfl, hd2']
    ring
  obtain ⟨x0, hx0_ok, hx0_c, hx0_a⟩ := m31_try_inv_refines pt.x hpt_x (hd0 ▸ V2.Sound.Geom.run_divisor_ne_zero li 0)
  obtain ⟨x1, hx1_ok, hx1_c, hx1_a⟩ := m31_try_inv_refines pt.y hpt_y (hd1 ▸ V2.Sound.Geom.run_divisor_ne_zero li 1)
  obtain ⟨x2, hx2_ok, hx2_c, hx2_a⟩ := m31_try_inv_refines lx hlx_c (hd2 ▸ V2.Sound.Geom.run_divisor_ne_zero li 2)
  obtain ⟨x3, hx3_ok, hx3_c, hx3_a⟩ := m31_try_inv_refines ly hly_c (hd3 ▸ V2.Sound.Geom.run_divisor_ne_zero li 3)
  obtain ⟨x4, hx4_ok, hx4_c, hx4_a⟩ := m31_try_inv_refines z hz_c (hd4 ▸ V2.Sound.Geom.run_divisor_ne_zero li 4)
  have hval_inv : ∀ (xv : M31) (k : Fin 5), CanonM31 xv → absM31 xv = (Exchange.Strict.Run.divisor li k)⁻¹ →
      xv.val = ((Exchange.Strict.Run.divisor li k)⁻¹).val := fun xv k hxc hxa => by
    rw [← hxa]; unfold absM31; exact (ZMod.val_natCast_of_lt hxc).symm
  obtain ⟨o1, he1, ho1_v⟩ := vec_extend_u8 out (Array.to_slice (core.num.U32.to_le_bytes x0)) (by rw [Array.val_to_slice, (core.num.U32.to_le_bytes x0).property]; omega)
  obtain ⟨o2, he2, ho2_v⟩ := vec_extend_u8 o1 (Array.to_slice (core.num.U32.to_le_bytes x1)) (by rw [ho1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, (core.num.U32.to_le_bytes x0).property, (core.num.U32.to_le_bytes x1).property]; omega)
  obtain ⟨o3, he3, ho3_v⟩ := vec_extend_u8 o2 (Array.to_slice (core.num.U32.to_le_bytes x2)) (by rw [ho2_v, List.length_append, ho1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, (core.num.U32.to_le_bytes x0).property, (core.num.U32.to_le_bytes x1).property, (core.num.U32.to_le_bytes x2).property]; omega)
  obtain ⟨o4, he4, ho4_v⟩ := vec_extend_u8 o3 (Array.to_slice (core.num.U32.to_le_bytes x3)) (by rw [ho3_v, List.length_append, ho2_v, List.length_append, ho1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, (core.num.U32.to_le_bytes x0).property, (core.num.U32.to_le_bytes x1).property, (core.num.U32.to_le_bytes x2).property, (core.num.U32.to_le_bytes x3).property]; omega)
  obtain ⟨o5, he5, ho5_v⟩ := vec_extend_u8 o4 (Array.to_slice (core.num.U32.to_le_bytes x4)) (by rw [ho4_v, List.length_append, ho3_v, List.length_append, ho2_v, List.length_append, ho1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, (core.num.U32.to_le_bytes x0).property, (core.num.U32.to_le_bytes x1).property, (core.num.U32.to_le_bytes x2).property, (core.num.U32.to_le_bytes x3).property, (core.num.U32.to_le_bytes x4).property]; omega)
  refine ⟨o5, ?_, ?_, ?_⟩
  · have hmap_ok : ∀ {F : Type} (instF : core.ops.function.FnOnce F aspis_core.r0.Error verifier.Error)
        (f : F) (v : aspis_core.r0.domain.FibreIndex),
        core.result.Result.map_err instF (core.result.Result.Ok v) f = Result.ok (core.result.Result.Ok v) :=
      fun _ _ _ => rfl
    have hbr_ok : ∀ (v : aspis_core.r0.domain.FibreIndex),
        core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
    unfold f5w24_one_tx.geometry_row
    rw [bind_lift]; dsimp only [u] at hfi0 hpt_ok hdiv_ok
    rw [hfi0, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hpt_ok, bind_ok, hdiv_ok, bind_ok, bind_lift]
    dsimp only [i1] at hfi1 hlx_ok hfi2 hly_ok
    rw [hfi1, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hlx_ok, bind_ok, bind_lift, bind_lift]
    dsimp only [i3] at hfi2 hly_ok
    rw [hfi2, bind_ok, hmap_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hly_ok, bind_ok,
        hm_ok, bind_ok, hm1_ok, bind_ok, hz_ok, bind_ok,
        hx0_ok, bind_ok]; dsimp only
    rw [bind_lift, bind_lift, he1, bind_ok, hx1_ok, bind_ok]; dsimp only
    rw [bind_lift, bind_lift, he2, bind_ok, hx2_ok, bind_ok]; dsimp only
    rw [bind_lift, bind_lift, he3, bind_ok, hx3_ok, bind_ok]; dsimp only
    rw [bind_lift, bind_lift, he4, bind_ok, hx4_ok, bind_ok]; dsimp only
    rw [bind_lift, bind_lift, he5, bind_ok]
  · rw [ho5_v, List.length_append, ho4_v, List.length_append, ho3_v, List.length_append, ho2_v, List.length_append,
        ho1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
        Array.val_to_slice, (core.num.U32.to_le_bytes x0).property, (core.num.U32.to_le_bytes x1).property,
        (core.num.U32.to_le_bytes x2).property, (core.num.U32.to_le_bytes x3).property, (core.num.U32.to_le_bytes x4).property]
    omega
  · rw [ho5_v, bytes_append, ho4_v, bytes_append, ho3_v, bytes_append, ho2_v, bytes_append, ho1_v, bytes_append]
    simp only [Array.val_to_slice, word_bytes, List.append_assoc,
      hval_inv x0 0 hx0_c (by rw [hx0_a, hd0]), hval_inv x1 1 hx1_c (by rw [hx1_a, hd1]),
      hval_inv x2 2 hx2_c (by rw [hx2_a, hd2]), hval_inv x3 3 hx3_c (by rw [hx3_a, hd3]),
      hval_inv x4 4 hx4_c (by rw [hx4_a, hd4])]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl

/-- **Headline `compute_geometry_hints_f5` refinement**: produces exact 420-byte geometry
hints matching `(List.ofFn (fun j : Fin 21 => (List.ofFn fun k : Fin 5 => le32 ((divisor (is j) k)⁻¹).val).flatten)).flatten`,
i.e. `(List.ofFn (Wire.hintsAt l i)).flatten` (`Priv/P12/Wire.lean:53-54`). -/
theorem compute_geometry_hints_f5_refines (hie : ResultIsErrSpec) (queries : Array U32 21#usize) (is : Fin 21 → Line₁)
    (his : ∀ j : Fin 21, (Exchange.line (is j)).val = (queries.val[j.val]'(by rw [queries.property]; exact j.isLt)).val) :
    ∃ out : alloc.vec.Vec U8,
      f5w24_one_tx.compute_geometry_hints_f5 queries = Result.ok (core.result.Result.Ok out) ∧
      out.val.length = 420 ∧
      ProverRefine2.bytes out.val =
        (List.ofFn (fun j : Fin 21 =>
          (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is j) k)⁻¹).val)).flatten)).flatten := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 21) (cur : alloc.vec.Vec U8)
      (hcur_l : cur.val.length = 20 * i.val),
      ∃ out : alloc.vec.Vec U8,
        f5w24_one_tx.compute_geometry_hints_f5_loop queries cur i = Result.ok (out, QUERIES) ∧
        out.val.length = 420 ∧
        ProverRefine2.bytes out.val = ProverRefine2.bytes cur.val ++
          (List.ofFn (fun d : Fin rem =>
            (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is ⟨i.val + d.val, by omega⟩) k)⁻¹).val)).flatten)).flatten := by
    intro rem; induction rem with
    | zero =>
      intro i hi cur hcur_l
      have hie : i = QUERIES := UScalar.val_eq_imp _ _ (by rw [QUERIES]; change i.val = 21; omega)
      subst hie
      refine ⟨cur, ?_, by rw [QUERIES] at hcur_l; change cur.val.length = 20 * 21 at hcur_l; omega, by simp⟩
      unfold f5w24_one_tx.compute_geometry_hints_f5_loop; rw [loop]; dsimp only
      unfold f5w24_one_tx.compute_geometry_hints_f5_loop.body
      rw [ite_eq_right (by simp), bind_ok]
    | succ rem ih =>
      intro i hi cur hcur_l
      have hilt : i.val < 21 := by omega
      have hgi := arr_idx_w queries i (by rw [queries.property]; exact hilt)
      obtain ⟨cur1, hrow_ok, hcur1_l, hcur1_b⟩ :=
        geometry_row_refines (queries.val[i.val]'(by rw [queries.property]; exact hilt))
          (is ⟨i.val, hilt⟩) (his ⟨i.val, hilt⟩) cur (by omega)
      let i1 := Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := usize_add_wrap_eq i 1#usize (by change i.val + 1 ≤ 2 ^ 30; omega)
      obtain ⟨out, hrest, hout_l, hout_b⟩ := ih i1 (by omega) cur1 (by omega)
      refine ⟨out, ?_, hout_l, ?_⟩
      · have hbody : f5w24_one_tx.compute_geometry_hints_f5_loop.body queries cur i =
            Result.ok (ControlFlow.cont (cur1, i1)) := by
          unfold f5w24_one_tx.compute_geometry_hints_f5_loop.body
          rw [ite_eq_left (show i < QUERIES by rw [QUERIES]; exact hilt), hgi, bind_ok, hrow_ok, prod_bind_ok]
          have hise : core.result.Result.is_err (core.result.Result.Ok (E := verifier.Error) ()) = Result.ok false :=
            hie (core.result.Result.Ok ())
          rw [hise, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_lift]; rfl
        unfold f5w24_one_tx.compute_geometry_hints_f5_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hout_b, hcur1_b, List.append_assoc]
        apply congrArg (ProverRefine2.bytes cur.val ++ ·)
        rw [List.ofFn_succ (n := rem), List.flatten_cons]
        refine congrArg₂ (· ++ ·) (by simp) ?_
        apply congrArg List.flatten; apply congrArg List.ofFn; funext d
        have heq : i1.val + d.val = i.val + d.succ.val := by rw [hi1]; change i.val + 1 + d.val = i.val + (d.val + 1); omega
        simp only [heq]
  let out0 := alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 420 (usize_lt_pow_big _ (by decide)))
  obtain ⟨out, hloop_ok, hout_l, hout_b⟩ := hloop 21 0#usize (by decide) out0 (by simp [out0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  refine ⟨out, ?_, hout_l, ?_⟩
  · unfold f5w24_one_tx.compute_geometry_hints_f5
    rw [fmt_geometry_bytes, bind_ok]; dsimp only
    rw [show alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 420 (usize_lt_pow_big _ (by decide))) = out0 from rfl, hloop_ok, prod_bind_ok]; simp
  · rw [hout_b]; simp only [out0, alloc.vec.Vec.with_capacity, ProverRefine2.bytes]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext j; simp

/-! ### 6. `finish_relation_round_g`, `claims_bytes_g`, and `build_certificate_and_hints_f5` refinements -/

/-- Exact refinement of `f5w24_one_tx.finish_relation_round_g`: evaluates the degree-6 round
polynomial recovered from 6 encoded `Decic` coefficients `(c0, c1, c2, c3, c5, c6)` and
`c4 = claim / 4 - c0` at `alpha` via Horner's rule. -/
theorem finish_relation_round_g_refines
    (round_bytes : Slice U8) (hlen : round_bytes.val.length = 240)
    (cs : Fin 6 → Decic) (hcs_c : ∀ k : Fin 6, CanonG (cs k))
    (hcs_b : ∀ k : Fin 6, ProverRefine2.bytes ((round_bytes.val.drop (40 * k.val)).take 40) = decicBytes (cs k))
    (alpha claim : Decic) (ha : CanonG alpha) (hc : CanonG claim) :
    ∃ acc : Decic,
      f5w24_one_tx.finish_relation_round_g round_bytes alpha claim = Result.ok (core.result.Result.Ok acc) ∧
      CanonG acc ∧
      let a := absG alpha
      let c4 := absG claim * algebraMap F G (algebraMap M F (absM31 weights.QUARTER)) - absG (cs 0)
      absG acc = absG (cs 0) + a * (absG (cs 1) + a * (absG (cs 2) + a * (absG (cs 3) +
        a * (c4 + a * (absG (cs 4) + a * absG (cs 5)))))) := by
  have hf0 := field_g_refines round_bytes 0#usize (cs 0) (by change 40 * 0 + 40 ≤ _; omega) (by decide) (hcs_b 0)
  have hf1 := field_g_refines round_bytes 1#usize (cs 1) (by change 40 * 1 + 40 ≤ _; omega) (by decide) (hcs_b 1)
  have hf2 := field_g_refines round_bytes 2#usize (cs 2) (by change 40 * 2 + 40 ≤ _; omega) (by decide) (hcs_b 2)
  have hf3 := field_g_refines round_bytes 3#usize (cs 3) (by change 40 * 3 + 40 ≤ _; omega) (by decide) (hcs_b 3)
  have hf4 := field_g_refines round_bytes 4#usize (cs 4) (by change 40 * 4 + 40 ≤ _; omega) (by decide) (hcs_b 4)
  have hf5 := field_g_refines round_bytes 5#usize (cs 5) (by change 40 * 5 + 40 ≤ _; omega) (by decide) (hcs_b 5)
  have hqc : CanonM31 weights.QUARTER := by rw [weights.QUARTER]; unfold CanonM31; decide
  obtain ⟨d, hd_ok, hd_c, hd_a⟩ := g_mul_m31 claim weights.QUARTER hc hqc
  obtain ⟨c4, hc4_ok, hc4_c, hc4_a⟩ := g_sub d (cs 0) hd_c (hcs_c 0)
  obtain ⟨d1, hd1_ok, hd1_c, hd1_a⟩ := g_mul_add (cs 5) alpha (cs 4) (hcs_c 5) ha (hcs_c 4)
  obtain ⟨d2, hd2_ok, hd2_c, hd2_a⟩ := g_mul_add d1 alpha c4 hd1_c ha hc4_c
  obtain ⟨d3, hd3_ok, hd3_c, hd3_a⟩ := g_mul_add d2 alpha (cs 3) hd2_c ha (hcs_c 3)
  obtain ⟨d4, hd4_ok, hd4_c, hd4_a⟩ := g_mul_add d3 alpha (cs 2) hd3_c ha (hcs_c 2)
  obtain ⟨d5, hd5_ok, hd5_c, hd5_a⟩ := g_mul_add d4 alpha (cs 1) hd4_c ha (hcs_c 1)
  obtain ⟨acc, hacc_ok, hacc_c, hacc_a⟩ := g_mul_add d5 alpha (cs 0) hd5_c ha (hcs_c 0)
  refine ⟨acc, ?_, hacc_c, ?_⟩
  · unfold f5w24_one_tx.finish_relation_round_g
    rw [hf0, bind_ok, hf1, bind_ok, hf2, bind_ok, hf3, bind_ok,
        hd_ok, bind_ok, hc4_ok, bind_ok, hf4, bind_ok, hf5, bind_ok,
        hd1_ok, bind_ok, hd2_ok, bind_ok, hd3_ok, bind_ok, hd4_ok, bind_ok, hd5_ok, bind_ok, hacc_ok, bind_ok]
  · rw [hacc_a, hd5_a, hd4_a, hd3_a, hd2_a, hd1_a, hc4_a, hd_a]; ring

/-- Exact refinement of `f5w24_one_tx.claims_bytes_g`: returns 80 bytes `decicBytes claim ++ decicBytes rhs2`. -/
theorem claims_bytes_g_refines (claim rhs2 : Decic) :
    ∃ out : Array U8 80#usize,
      f5w24_one_tx.claims_bytes_g claim rhs2 = Result.ok out ∧
      ProverRefine2.bytes out.val = decicBytes claim ++ decicBytes rhs2 := by
  obtain ⟨a, ha_ok, ha_b⟩ := g_to_le_bytes claim
  obtain ⟨a1, ha1_ok, ha1_b⟩ := g_to_le_bytes rhs2
  obtain ⟨s, b0, hs_ok, hcp0, hb0_v⟩ := prefix_copy_gen (Array.repeat 80#usize 0#u8) (by decide) a
  let out1 := b0 (Array.to_slice a)
  obtain ⟨s3, b1, hs3_ok, hcp1, hb1_v⟩ := range_copy out1 40#usize 80#usize a1 (by decide) (by decide) (by decide)
  let out2 := b1 (Array.to_slice a1)
  refine ⟨out2, ?_, ?_⟩
  · unfold f5w24_one_tx.claims_bytes_g
    dsimp only [out1] at hs3_ok hcp1
    dsimp only
    rw [hs_ok, prod_bind_ok, ha_ok, bind_ok, bind_lift, hcp0, bind_ok,
        hs3_ok, prod_bind_ok, ha1_ok, bind_ok, bind_lift, hcp1, bind_ok]
  · have ho1 : out1.val = a.val ++ List.replicate 40 0#u8 := by
      change (b0 (Array.to_slice a)).val = _
      rw [hb0_v, Array.repeat_val, List.drop_replicate]
      rfl
    have ho2 : out2.val = a.val ++ a1.val := by
      change (b1 (Array.to_slice a1)).val = _
      rw [hb1_v, ho1]
      have ha_len : a.val.length = 40 := a.property
      rw [show (40#usize).val = 40 from rfl, show (80#usize).val = 80 from rfl,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.drop_eq_nil_of_le (by simp [ha_len]), List.append_nil]
    rw [ho2, bytes_append, ha_b, ha1_b]

/-- Pure 6-round degree-2 certificate sumcheck trace matching `build_certificate_and_hints_f5_loop4`
and `V2.ZK3.Campaign.Seeded.Online.Wire.certificateAt` (`Priv/P12/FinalRounds.lean:40-45`). -/
def certSumcheckTrace (O : Bytes → Block) (f0 u0 : ℕ → G) (st0 : Block) :
    (k : ℕ) → k ≤ 6 → Block × Bytes × (ℕ → G) × (ℕ → G)
  | 0, _ => (st0, [], f0, u0)
  | k + 1, hk =>
    let (st, bs, f, u) := certSumcheckTrace O f0 u0 st0 k (by omega)
    let n : ℕ := 32 / 2 ^ k
    let s0 : G := ∑ m ∈ Finset.range n, f (2 * m) * u (2 * m)
    let c2 : G := ∑ m ∈ Finset.range n, (f (2 * m + 1) - f (2 * m)) * (u (2 * m + 1) - u (2 * m))
    let encG (x : G) : Bytes :=
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
      (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten
    let msg : Bytes := encG s0 ++ encG c2
    let d := O (octets (value st) ++ [0, (160 + (50 + k)).toUInt8] ++ le32 80 ++ msg)
    let r : F := RO.reduce sampleBasis (value (O (octets (value d) ++ [1])))
    let st1 := O (octets (value d) ++ [2])
    let f1 : ℕ → G := fun m => f (2 * m) + (f (2 * m + 1) - f (2 * m)) * algebraMap F G r
    let u1 : ℕ → G := fun m => u (2 * m) + (u (2 * m + 1) - u (2 * m)) * algebraMap F G r
    (st1, bs ++ msg, f1, u1)

theorem certSumcheckTrace_zero (O : Bytes → Block) (f0 u0 : ℕ → G) (st0 : Block) (hk : 0 ≤ 6) :
    certSumcheckTrace O f0 u0 st0 0 hk = (st0, [], f0, u0) := rfl

theorem certSumcheckTrace_succ (O : Bytes → Block) (f0 u0 : ℕ → G) (st0 : Block) (k : ℕ) (hk : k + 1 ≤ 6) :
    certSumcheckTrace O f0 u0 st0 (k + 1) hk =
      let (st, bs, f, u) := certSumcheckTrace O f0 u0 st0 k (by omega)
      let n : ℕ := 32 / 2 ^ k
      let s0 : G := ∑ m ∈ Finset.range n, f (2 * m) * u (2 * m)
      let c2 : G := ∑ m ∈ Finset.range n, (f (2 * m + 1) - f (2 * m)) * (u (2 * m + 1) - u (2 * m))
      let encG (x : G) : Bytes :=
        (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
        (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten
      let msg : Bytes := encG s0 ++ encG c2
      let d := O (octets (value st) ++ [0, (160 + (50 + k)).toUInt8] ++ le32 80 ++ msg)
      let r : F := RO.reduce sampleBasis (value (O (octets (value d) ++ [1])))
      let st1 := O (octets (value d) ++ [2])
      let f1 : ℕ → G := fun m => f (2 * m) + (f (2 * m + 1) - f (2 * m)) * algebraMap F G r
      let u1 : ℕ → G := fun m => u (2 * m) + (u (2 * m + 1) - u (2 * m)) * algebraMap F G r
      (st1, bs ++ msg, f1, u1) := rfl

attribute [local irreducible] certSumcheckTrace

theorem cert_loop4_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (f_init u_init : alloc.vec.Vec Decic)
    (hf0_len : f_init.val.length = 64) (hu0_len : u_init.val.length = 64)
    (hf0_c : ∀ j (hj : j < f_init.val.length), CanonG (f_init.val[j]'hj))
    (hu0_c : ∀ j (hj : j < u_init.val.length), CanonG (u_init.val[j]'hj))
    (f0 u0 : ℕ → G)
    (hf0_v : ∀ j (hj : j < 64), absG (f_init.val[j]'(by omega)) = f0 j)
    (hu0_v : ∀ j (hj : j < 64), absG (u_init.val[j]'(by omega)) = u0 j)
    (st0 : Block) :
    let inv2 : U32 := U32.wrapping_shl 1#u32 30#u32
    ∃ cert : alloc.vec.Vec U8,
      f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst
        { start := 0#usize, «end» := 6#usize } f_init { state := st0, hash } u_init inv2
        (alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 480 (usize_lt_pow_big _ (by decide)))) =
        Result.ok cert ∧
      cert.val.length = 480 ∧
      ProverRefine2.bytes cert.val = (certSumcheckTrace O f0 u0 st0 6 le_rfl).2.1 := by
  dsimp only
  let inv2 : U32 := U32.wrapping_shl 1#u32 30#u32
  have hinv2_v : inv2.val = 2 ^ 30 := by decide
  have hinv2_c : CanonM31 inv2 := by unfold CanonM31; rw [hinv2_v]; decide
  have hinv2_mul2 : (2 : G) * algebraMap F G (algebraMap M F (absM31 inv2)) = 1 := by
    have hm : (2 : M) * absM31 inv2 = 1 := by
      unfold absM31; rw [hinv2_v]; decide
    have := congrArg (algebraMap F G ∘ algebraMap M F) hm
    simpa only [Function.comp_apply, map_mul, map_ofNat, map_one] using this
  -- Inner loop 0: sums (s0, s1, s2) over m = 0..n-1
  have hsum_step : ∀ (n : Usize) (hn : n.val ≤ 32) (f u : alloc.vec.Vec Decic)
      (hfl : f.val.length = 2 * n.val) (hul : u.val.length = 2 * n.val)
      (hfc : ∀ j (hj : j < f.val.length), CanonG (f.val[j]'hj))
      (huc : ∀ j (hj : j < u.val.length), CanonG (u.val[j]'hj))
      (ff uu : ℕ → G)
      (hfv : ∀ j (hj : j < 2 * n.val), absG (f.val[j]'(by omega)) = ff j)
      (huv : ∀ j (hj : j < 2 * n.val), absG (u.val[j]'(by omega)) = uu j),
      ∃ s0 s1 s2 : Decic,
        f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 { start := 0#usize, «end» := n } f u
          Decic.ZERO Decic.ZERO Decic.ZERO = Result.ok (s0, s1, s2) ∧
        CanonG s0 ∧ CanonG s1 ∧ CanonG s2 ∧
        absG s0 = ∑ m ∈ Finset.range n.val, ff (2 * m) * uu (2 * m) ∧
        absG s1 = ∑ m ∈ Finset.range n.val, ff (2 * m + 1) * uu (2 * m + 1) ∧
        absG s2 = ∑ m ∈ Finset.range n.val, (2 * ff (2 * m + 1) - ff (2 * m)) * (2 * uu (2 * m + 1) - uu (2 * m)) := by
    intro n hn f u hfl hul hfc huc ff uu hfv huv
    have hrec : ∀ (rem : ℕ) (m : Usize) (_ : m.val + rem = n.val) (a0 a1 a2 : Decic)
        (ha0 : CanonG a0) (ha1 : CanonG a1) (ha2 : CanonG a2),
        ∃ s0 s1 s2 : Decic,
          f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 { start := m, «end» := n } f u a0 a1 a2 =
            Result.ok (s0, s1, s2) ∧
          CanonG s0 ∧ CanonG s1 ∧ CanonG s2 ∧
          absG s0 = absG a0 + ∑ d ∈ Finset.range rem, ff (2 * (m.val + d)) * uu (2 * (m.val + d)) ∧
          absG s1 = absG a1 + ∑ d ∈ Finset.range rem, ff (2 * (m.val + d) + 1) * uu (2 * (m.val + d) + 1) ∧
          absG s2 = absG a2 + ∑ d ∈ Finset.range rem, (2 * ff (2 * (m.val + d) + 1) - ff (2 * (m.val + d))) *
            (2 * uu (2 * (m.val + d) + 1) - uu (2 * (m.val + d))) := by
      intro rem; induction rem with
      | zero =>
        intro m hm a0 a1 a2 ha0 ha1 ha2
        have hme : m = n := UScalar.val_eq_imp _ _ (by omega)
        subst hme
        refine ⟨a0, a1, a2, ?_, ha0, ha1, ha2, by simp, by simp, by simp⟩
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0; rw [loop]; dsimp only
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body
        rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro m hm a0 a1 a2 ha0 ha1 ha2
        have hmlt : m.val < n.val := by omega
        let m1 : Usize := UScalar.ofNatCore (m.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w m n hmlt (by omega)
        let i0 := Usize.wrapping_mul 2#usize m
        let i1 := Usize.wrapping_add i0 1#usize
        have h1u : (1#usize).val = 1 := rfl
        have hi0 : i0.val = 2 * m.val := usize_mul_wrap_eq 2#usize m (by change 2 * m.val ≤ 2 ^ 30; omega)
        have hi1 : i1.val = 2 * m.val + 1 := by rw [usize_add_wrap_eq i0 1#usize (by rw [hi0, h1u]; omega), hi0, h1u]
        have hf0_i := vec_index_ok' f i0 (by omega)
        have hu0_i := vec_index_ok' u i0 (by omega)
        have hf1_i := vec_index_ok' f i1 (by omega)
        have hu1_i := vec_index_ok' u i1 (by omega)
        let fv0 := f.val[i0.val]'(by omega); let uv0 := u.val[i0.val]'(by omega)
        let fv1 := f.val[i1.val]'(by omega); let uv1 := u.val[i1.val]'(by omega)
        obtain ⟨p0, hp0, cp0, ap0⟩ := g_mul fv0 uv0 (hfc _ _) (huc _ _)
        obtain ⟨a0', ha0', ca0', aa0'⟩ := g_add a0 p0 ha0 cp0
        obtain ⟨p1, hp1, cp1, ap1⟩ := g_mul fv1 uv1 (hfc _ _) (huc _ _)
        obtain ⟨a1', ha1', ca1', aa1'⟩ := g_add a1 p1 ha1 cp1
        obtain ⟨df1, hdf1, cdf1, adf1⟩ := g_double fv1 (hfc _ _)
        obtain ⟨f2, hf2, cf2, af2⟩ := g_sub df1 fv0 cdf1 (hfc _ _)
        obtain ⟨du1, hdu1, cdu1, adu1⟩ := g_double uv1 (huc _ _)
        obtain ⟨u2, hu2, cu2, au2⟩ := g_sub du1 uv0 cdu1 (huc _ _)
        obtain ⟨p2, hp2, cp2, ap2⟩ := g_mul f2 u2 cf2 cu2
        obtain ⟨a2', ha2', ca2', aa2'⟩ := g_add a2 p2 ha2 cp2
        obtain ⟨s0, s1, s2, hrest, cs0, cs1, cs2, as0, as1, as2⟩ :=
          ih m1 (by change m.val + 1 + rem = n.val; omega) a0' a1' a2' ca0' ca1' ca2'
        refine ⟨s0, s1, s2, ?_, cs0, cs1, cs2, ?_, ?_, ?_⟩
        · have hbody : f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body f u { start := m, «end» := n } a0 a1 a2 =
              Result.ok (ControlFlow.cont ({ start := m1, «end» := n }, a0', a1', a2')) := by
            unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            simp only [bind_lift]
            dsimp only [i0, i1] at hf0_i hu0_i hf1_i hu1_i
            rw [hf0_i, bind_ok, hu0_i, bind_ok, hp0, bind_ok, ha0', bind_ok,
                hf1_i, bind_ok, hu1_i, bind_ok, hp1, bind_ok, ha1', bind_ok]
            refine (bind_ok _ _).trans ?_; rw [hdf1]
            refine (bind_ok _ _).trans ?_; refine (bind_ok _ _).trans ?_; rw [hf2]
            refine (bind_ok _ _).trans ?_; refine (bind_ok _ _).trans ?_; rw [hdu1]
            refine (bind_ok _ _).trans ?_; refine (bind_ok _ _).trans ?_; rw [hu2]
            refine (bind_ok _ _).trans ?_; rw [hp2]
            refine (bind_ok _ _).trans ?_; rw [ha2']
            exact bind_ok _ _
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [as0, aa0', ap0, Finset.sum_range_succ']
          have h0 : absG fv0 = ff (2 * m.val) := by simpa [fv0, hi0] using hfv (2 * m.val) (by omega)
          have h1 : absG uv0 = uu (2 * m.val) := by simpa [uv0, hi0] using huv (2 * m.val) (by omega)
          have hs : ∑ d ∈ Finset.range rem, ff (2 * (m1.val + d)) * uu (2 * (m1.val + d)) =
              ∑ d ∈ Finset.range rem, ff (2 * (m.val + (d + 1))) * uu (2 * (m.val + (d + 1))) := by
            apply Finset.sum_congr rfl; intro d _
            have : m1.val + d = m.val + (d + 1) := by change m.val + 1 + d = m.val + (d + 1); omega
            rw [this]
          rw [h0, h1, hs]; simp only [Nat.add_zero]; ring
        · rw [as1, aa1', ap1, Finset.sum_range_succ']
          have h0 : absG fv1 = ff (2 * m.val + 1) := by simpa [fv1, hi1] using hfv (2 * m.val + 1) (by omega)
          have h1 : absG uv1 = uu (2 * m.val + 1) := by simpa [uv1, hi1] using huv (2 * m.val + 1) (by omega)
          have hs : ∑ d ∈ Finset.range rem, ff (2 * (m1.val + d) + 1) * uu (2 * (m1.val + d) + 1) =
              ∑ d ∈ Finset.range rem, ff (2 * (m.val + (d + 1)) + 1) * uu (2 * (m.val + (d + 1)) + 1) := by
            apply Finset.sum_congr rfl; intro d _
            have : m1.val + d = m.val + (d + 1) := by change m.val + 1 + d = m.val + (d + 1); omega
            rw [this]
          rw [h0, h1, hs]; simp only [Nat.add_zero]; ring
        · rw [as2, aa2', ap2, af2, adf1, au2, adu1, Finset.sum_range_succ']
          have h0 : absG fv0 = ff (2 * m.val) := by simpa [fv0, hi0] using hfv (2 * m.val) (by omega)
          have h1 : absG uv0 = uu (2 * m.val) := by simpa [uv0, hi0] using huv (2 * m.val) (by omega)
          have h2 : absG fv1 = ff (2 * m.val + 1) := by simpa [fv1, hi1] using hfv (2 * m.val + 1) (by omega)
          have h3 : absG uv1 = uu (2 * m.val + 1) := by simpa [uv1, hi1] using huv (2 * m.val + 1) (by omega)
          have hs : ∑ d ∈ Finset.range rem, (2 * ff (2 * (m1.val + d) + 1) - ff (2 * (m1.val + d))) *
                (2 * uu (2 * (m1.val + d) + 1) - uu (2 * (m1.val + d))) =
              ∑ d ∈ Finset.range rem, (2 * ff (2 * (m.val + (d + 1)) + 1) - ff (2 * (m.val + (d + 1)))) *
                (2 * uu (2 * (m.val + (d + 1)) + 1) - uu (2 * (m.val + (d + 1)))) := by
            apply Finset.sum_congr rfl; intro d _
            have : m1.val + d = m.val + (d + 1) := by change m.val + 1 + d = m.val + (d + 1); omega
            rw [this]
          rw [h0, h1, h2, h3, hs]; simp only [Nat.add_zero]; ring
    obtain ⟨s0, s1, s2, hok, cs0, cs1, cs2, as0, as1, as2⟩ :=
      hrec n.val 0#usize (by simp) Decic.ZERO Decic.ZERO Decic.ZERO g_zero_canon g_zero_canon g_zero_canon
    refine ⟨s0, s1, s2, hok, cs0, cs1, cs2, ?_, ?_, ?_⟩
    · rw [as0, g_zero_abs, zero_add]; apply Finset.sum_congr rfl; intro d _; simp
    · rw [as1, g_zero_abs, zero_add]; apply Finset.sum_congr rfl; intro d _; simp
    · rw [as2, g_zero_abs, zero_add]; apply Finset.sum_congr rfl; intro d _; simp
  -- Inner fold helper (used for both loop4_loop1 and loop4_loop2)
  have hfold_vec : ∀ (is_u : Bool) (n : Usize) (hn : n.val ≤ 32) (v : alloc.vec.Vec Decic)
      (hvl : v.val.length = 2 * n.val) (hvc : ∀ j (hj : j < v.val.length), CanonG (v.val[j]'hj))
      (vv : ℕ → G) (hvv : ∀ j (hj : j < 2 * n.val), absG (v.val[j]'(by omega)) = vv j)
      (r : Quintic) (hr : CanonF r),
      ∃ out : alloc.vec.Vec Decic,
        (if is_u then f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 { start := 0#usize, «end» := n } v r
            (alloc.vec.Vec.with_capacity Decic n)
         else f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 { start := 0#usize, «end» := n } v r
            (alloc.vec.Vec.with_capacity Decic n)) = Result.ok out ∧
        ∃ hol : out.val.length = n.val,
        (∀ j (hj : j < out.val.length), CanonG (out.val[j]'hj)) ∧
        ∀ j (hj : j < n.val), absG (out.val[j]'(by rw [hol]; exact hj)) =
          vv (2 * j) + (vv (2 * j + 1) - vv (2 * j)) * algebraMap F G (absF r) := by
    intro is_u n hn v hvl hvc vv hvv r hr
    have hrec : ∀ (rem : ℕ) (m : Usize) (_ : m.val + rem = n.val) (acc : alloc.vec.Vec Decic)
        (hal : acc.val.length = m.val) (hac : ∀ j (hj : j < acc.val.length), CanonG (acc.val[j]'hj))
        (hav : ∀ j (hj : j < m.val), absG (acc.val[j]'(by omega)) =
          vv (2 * j) + (vv (2 * j + 1) - vv (2 * j)) * algebraMap F G (absF r)),
        ∃ out : alloc.vec.Vec Decic,
          (if is_u then f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 { start := m, «end» := n } v r acc
           else f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 { start := m, «end» := n } v r acc) = Result.ok out ∧
          ∃ hol : out.val.length = n.val,
          (∀ j (hj : j < out.val.length), CanonG (out.val[j]'hj)) ∧
          ∀ j (hj : j < n.val), absG (out.val[j]'(by rw [hol]; exact hj)) =
            vv (2 * j) + (vv (2 * j + 1) - vv (2 * j)) * algebraMap F G (absF r) := by
      intro rem; induction rem with
      | zero =>
        intro m hm acc hal hac hav
        have hme : m = n := UScalar.val_eq_imp _ _ (by omega)
        subst hme
        refine ⟨acc, ?_, ⟨hal, hac, hav⟩⟩
        cases is_u <;> simp only [↓reduceIte, Bool.false_eq_true]
        · unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body
          rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
        · unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body
          rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro m hm acc hal hac hav
        have hmlt : m.val < n.val := by omega
        let m1 : Usize := UScalar.ofNatCore (m.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt_w m n hmlt (by omega)
        let i0 := Usize.wrapping_mul 2#usize m
        let i1 := Usize.wrapping_add i0 1#usize
        have h1u : (1#usize).val = 1 := rfl
        have hi0 : i0.val = 2 * m.val := usize_mul_wrap_eq 2#usize m (by change 2 * m.val ≤ 2 ^ 30; omega)
        have hi1 : i1.val = 2 * m.val + 1 := by rw [usize_add_wrap_eq i0 1#usize (by rw [hi0, h1u]; omega), hi0, h1u]
        have hv0_i := vec_index_ok' v i0 (by omega)
        have hv1_i := vec_index_ok' v i1 (by omega)
        let v0 := v.val[i0.val]'(by omega); let v1 := v.val[i1.val]'(by omega)
        obtain ⟨d3, hd3, cd3, ad3⟩ := g_sub v1 v0 (hvc _ _) (hvc _ _)
        obtain ⟨d4, hd4, cd4, ad4⟩ := g_mul_f d3 r cd3 hr
        obtain ⟨d5, hd5, cd5, ad5⟩ := g_add v0 d4 (hvc _ _) cd4
        obtain ⟨acc1, hp1, ha1_v⟩ := vec_push_ok' acc d5 (by omega)
        have ha1_l : acc1.val.length = m1.val := by rw [ha1_v, List.length_append, hal]; rfl
        have ha1_c : ∀ j (hj : j < acc1.val.length), CanonG (acc1.val[j]'hj) := fun j hj => by
          by_cases hjm : j < m.val
          · have : acc1.val[j]'hj = acc.val[j]'(by omega) := by simp [ha1_v, List.getElem_append_left (by omega : j < acc.val.length)]
            rw [this]; exact hac j _
          · have hje : j = m.val := by rw [ha1_l] at hj; change j < m.val + 1 at hj; omega
            subst hje
            have hacc_eq : acc1.val[m.val]'hj = d5 := by
              simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ m.val), hal]
            rw [hacc_eq]; exact cd5
        have ha1_a : ∀ j (hj : j < m1.val), absG (acc1.val[j]'(by omega)) =
            vv (2 * j) + (vv (2 * j + 1) - vv (2 * j)) * algebraMap F G (absF r) := fun j hj => by
          by_cases hjm : j < m.val
          · have hacc_eq : acc1.val[j]'(by omega) = acc.val[j]'(by omega) := by
              simp [ha1_v, List.getElem_append_left (by omega : j < acc.val.length)]
            rw [hacc_eq]; exact hav j hjm
          · have hje : j = m.val := by change j < m.val + 1 at hj; omega
            subst hje
            have hacc_eq : acc1.val[m.val]'(by omega) = d5 := by
              simp [ha1_v, List.getElem_append_right (by omega : acc.val.length ≤ m.val), hal]
            rw [hacc_eq, ad5, ad4, ad3]
            have h0 : absG v0 = vv (2 * m.val) := by simpa [v0, hi0] using hvv (2 * m.val) (by omega)
            have h1 : absG v1 = vv (2 * m.val + 1) := by simpa [v1, hi1] using hvv (2 * m.val + 1) (by omega)
            rw [h0, h1]
        obtain ⟨out, hrest, ⟨hol, hoc, hoa⟩⟩ := ih m1 (by change m.val + 1 + rem = n.val; omega) acc1 ha1_l ha1_c ha1_a
        refine ⟨out, ?_, ⟨hol, hoc, hoa⟩⟩
        cases is_u <;> simp only [↓reduceIte, Bool.false_eq_true] at hrest ⊢
        · unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only; simp only [bind_lift]
          dsimp only [i0, i1] at hv0_i hv1_i
          rw [hv0_i, bind_ok, hv1_i, bind_ok, bind_ok, hd3, bind_ok, hd4, bind_ok, hd5, bind_ok, hp1, bind_ok, bind_ok]
          dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 at hrest
          simpa only [f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body, bind_lift] using hrest
        · unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2; rw [loop]; dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body
          rw [hnext, prod_bind_ok]; dsimp only; simp only [bind_lift]
          dsimp only [i0, i1] at hv0_i hv1_i
          rw [hv0_i, bind_ok, hv1_i, bind_ok, bind_ok, hd3, bind_ok, hd4, bind_ok, hd5, bind_ok, hp1, bind_ok, bind_ok]
          dsimp only
          unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 at hrest
          simpa only [f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body, bind_lift] using hrest
    exact hrec n.val 0#usize (by simp) (alloc.vec.Vec.with_capacity Decic n)
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun _ h => by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at h)
      (fun _ h => by simp at h)
  -- Outer loop: 6 sumcheck rounds
  have houter : ∀ (rem : ℕ) (b : Usize) (_ : b.val + rem = 6)
      (f u : alloc.vec.Vec Decic) (st : Block) (cert : alloc.vec.Vec U8)
      (hfl : f.val.length = 64 / 2 ^ b.val) (hul : u.val.length = 64 / 2 ^ b.val)
      (hfc : ∀ j (hj : j < f.val.length), CanonG (f.val[j]'hj))
      (huc : ∀ j (hj : j < u.val.length), CanonG (u.val[j]'hj))
      (hst : st = (certSumcheckTrace O f0 u0 st0 b.val (by omega)).1)
      (hcert_l : cert.val.length = 80 * b.val)
      (hcert_b : ProverRefine2.bytes cert.val = (certSumcheckTrace O f0 u0 st0 b.val (by omega)).2.1)
      (hfv : ∀ j (hj : j < 64 / 2 ^ b.val), absG (f.val[j]'(by omega)) = (certSumcheckTrace O f0 u0 st0 b.val (by omega)).2.2.1 j)
      (huv : ∀ j (hj : j < 64 / 2 ^ b.val), absG (u.val[j]'(by omega)) = (certSumcheckTrace O f0 u0 st0 b.val (by omega)).2.2.2 j),
      ∃ cert_o : alloc.vec.Vec U8,
        f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst { start := b, «end» := 6#usize } f { state := st, hash } u inv2 cert =
          Result.ok cert_o ∧
        cert_o.val.length = 480 ∧
        ProverRefine2.bytes cert_o.val = (certSumcheckTrace O f0 u0 st0 6 le_rfl).2.1 := by
    intro rem; induction rem with
    | zero =>
      intro b hb f u st cert _ _ _ _ _ hcert_l hcert_b _ _
      have hbe : b = 6#usize := UScalar.val_eq_imp _ _ (by change b.val = 6; omega)
      subst hbe
      refine ⟨cert, ?_, hcert_l, hcert_b⟩
      unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4; rw [loop]; dsimp only
      unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4.body
      rw [usize_range_next_eq_w, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro b hb f u st cert hfl hul hfc huc hst hcert_l hcert_b hfv huv
      have hblt : b.val < 6 := by omega
      let b1 : Usize := UScalar.ofNatCore (b.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt_w b 6#usize hblt (by decide)
      have hdiv_pow : 64 / 2 ^ b.val = 2 * (32 / 2 ^ b.val) := by
        rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5) with
          h | h | h | h | h | h <;> simp [h]
      have hdiv_next : 64 / 2 ^ (b.val + 1) = 32 / 2 ^ b.val := by
        rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5) with
          h | h | h | h | h | h <;> simp [h]
      let n : Usize := UScalar.ofNatCore (32 / 2 ^ b.val) (usize_lt_pow_big _ (by
        have : 32 / 2 ^ b.val ≤ 32 := Nat.div_le_self _ _; omega))
      have hn_le : n.val ≤ 32 := Nat.div_le_self _ _
      have hlen_div : alloc.vec.Vec.len f / 2#usize = Result.ok n :=
        usize_div_eq (alloc.vec.Vec.len f) 2#usize n (by decide) (by change f.val.length / 2 = 32 / 2 ^ b.val; omega)
      let tr := certSumcheckTrace O f0 u0 st0 b.val (by omega)
      have hn_val : n.val = 32 / 2 ^ b.val := rfl
      obtain ⟨s0, s1, s2, hsum_ok, cs0, cs1, cs2, as0, as1, as2⟩ :=
        hsum_step n hn_le f u (by rw [hn_val]; omega)
          (by rw [hn_val]; omega) hfc huc tr.2.2.1 tr.2.2.2
          (fun j hj => hfv j (by rw [hdiv_pow]; exact hj)) (fun j hj => huv j (by rw [hdiv_pow]; exact hj))
      obtain ⟨d, hd_ok, cd, ad⟩ := g_sub s2 s1 cs2 cs1
      obtain ⟨d1, hd1_ok, cd1, ad1⟩ := g_sub d s1 cd cs1
      obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_add d1 s0 cd1 cs0
      obtain ⟨c2, hc2_ok, cc2, ac2⟩ := g_mul_m31 d2 inv2 cd2 hinv2_c
      have hc2_spec : absG c2 = ∑ m ∈ Finset.range (32 / 2 ^ b.val),
          (tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * (tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m)) := by
        rw [ac2, ad2, ad1, ad, as0, as1, as2]
        have hcomb : (∑ m ∈ Finset.range n.val, (2 * tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * (2 * tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m))) -
            (∑ m ∈ Finset.range n.val, tr.2.2.1 (2 * m + 1) * tr.2.2.2 (2 * m + 1)) -
            (∑ m ∈ Finset.range n.val, tr.2.2.1 (2 * m + 1) * tr.2.2.2 (2 * m + 1)) +
            (∑ m ∈ Finset.range n.val, tr.2.2.1 (2 * m) * tr.2.2.2 (2 * m)) =
            (2 : G) * ∑ m ∈ Finset.range n.val, (tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * (tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; ring
        rw [hcomb, mul_comm (2 : G), mul_assoc, hinv2_mul2, mul_one]; rfl
      obtain ⟨bs0, hbs0_ok, hbs0_b⟩ := g_to_le_bytes s0
      obtain ⟨bc2, hbc2_ok, hbc2_b⟩ := g_to_le_bytes c2
      have h40u : (40#usize).val = 40 := rfl
      have h80u : (80#usize).val = 80 := rfl
      obtain ⟨cert1, hext1, hcert1_v⟩ := vec_extend_u8 cert (Array.to_slice bs0)
        (by rw [Array.val_to_slice, bs0.property, h40u]; omega)
      obtain ⟨cert2, hext2, hcert2_v⟩ := vec_extend_u8 cert1 (Array.to_slice bc2)
        (by rw [hcert1_v, List.length_append, Array.val_to_slice, Array.val_to_slice, bs0.property, bc2.property, h40u]; omega)
      have hcert2_len : cert2.val.length = 80 * b.val + 80 := by
        rw [hcert2_v, List.length_append, hcert1_v, List.length_append, Array.val_to_slice, Array.val_to_slice,
            bs0.property, bc2.property, hcert_l, h40u]
      let row_b : U8 := U8.wrapping_add f5w24_one_tx.ROW_ROUND (UScalar.cast .U8 b)
      have hrow_b : row_b.val = 50 + b.val := by
        have hbc : (UScalar.cast .U8 b).val = b.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change b.val < 256; omega)
        unfold row_b; rw [f5w24_one_tx.ROW_ROUND, U8.wrapping_add_val_eq, UScalar.size_def, hbc]
        exact Nat.mod_eq_of_lt (by change 50 + b.val < 256; omega)
      let i4 := Usize.wrapping_mul 80#usize b
      let i6 := Usize.wrapping_add i4 80#usize
      have hi4 : i4.val = 80 * b.val := usize_mul_wrap_eq 80#usize b (by change 80 * b.val ≤ 2 ^ 30; omega)
      have hi6 : i6.val = 80 * b.val + 80 := by rw [usize_add_wrap_eq i4 80#usize (by rw [hi4, h80u]; omega), hi4, h80u]
      obtain ⟨s4, hs4_ok, hs4_v⟩ := vec_index_range_u8_ok cert2 i4 i6 (by omega) (by omega)
      have hs4_len : s4.val.length = 80 := by rw [hs4_v, List.length_take, List.length_drop, hcert2_len, hi4, hi6]; omega
      have hs4_bytes : ProverRefine2.bytes s4.val = decicBytes s0 ++ decicBytes c2 := by
        rw [hs4_v, hi4, show i6.val - 80 * b.val = 80 by omega, hcert2_v, hcert1_v, List.append_assoc]
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
        rw [List.take_of_length_le (by simp [Array.val_to_slice, bs0.property, bc2.property, h40u])]
        rw [bytes_append, Array.val_to_slice, Array.val_to_slice, hbs0_b, hbc2_b]
      obtain ⟨r_sc, hr_ok, hr_c, hr_a⟩ :=
        transcript_scalar_f_refines inst O { state := st, hash } hO row_b s4 (by omega)
      let st1 := O (octets (value (O (transcriptAbsorbKey st row_b s4))) ++ [2])
      obtain ⟨next1, hnext1_ok, ⟨hnext1_l, hnext1_c, hnext1_v⟩⟩ :=
        hfold_vec false n hn_le f (by rw [hn_val]; omega) hfc tr.2.2.1
          (fun j hj => hfv j (by rw [hdiv_pow, ← hn_val]; exact hj)) r_sc hr_c
      obtain ⟨next3, hnext3_ok, ⟨hnext3_l, hnext3_c, hnext3_v⟩⟩ :=
        hfold_vec true n hn_le u (by rw [hn_val]; omega) huc tr.2.2.2
          (fun j hj => huv j (by rw [hdiv_pow, ← hn_val]; exact hj)) r_sc hr_c
      simp only [Bool.false_eq_true, ↓reduceIte] at hnext1_ok
      simp only [↓reduceIte] at hnext3_ok
      have htr_step : certSumcheckTrace O f0 u0 st0 (b.val + 1) (by omega) =
          (st1, tr.2.1 ++ ProverRefine2.bytes s4.val,
           fun m => tr.2.2.1 (2 * m) + (tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * algebraMap F G (absF r_sc),
           fun m => tr.2.2.2 (2 * m) + (tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m)) * algebraMap F G (absF r_sc)) := by
        rw [certSumcheckTrace_succ]; dsimp only [tr]
        have hmsg : ProverRefine2.bytes s4.val =
            ((List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ m ∈ Finset.range (32 / 2 ^ b.val), tr.2.2.1 (2 * m) * tr.2.2.2 (2 * m))).1 i).val)).flatten ++
             (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ m ∈ Finset.range (32 / 2 ^ b.val), tr.2.2.1 (2 * m) * tr.2.2.2 (2 * m))).2 i).val)).flatten) ++
            ((List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ m ∈ Finset.range (32 / 2 ^ b.val), (tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * (tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m)))).1 i).val)).flatten ++
             (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis (∑ m ∈ Finset.range (32 / 2 ^ b.val), (tr.2.2.1 (2 * m + 1) - tr.2.2.1 (2 * m)) * (tr.2.2.2 (2 * m + 1) - tr.2.2.2 (2 * m)))).2 i).val)).flatten) := by
          rw [hs4_bytes, decicBytes_eq_basis s0 cs0, decicBytes_eq_basis c2 cc2, as0, hc2_spec]; rfl
        have hkey : transcriptAbsorbKey st row_b s4 =
            octets (value tr.1) ++ [0, (160 + (50 + b.val)).toUInt8] ++ le32 80 ++ ProverRefine2.bytes s4.val := by
          unfold transcriptAbsorbKey transcriptFrame; rw [hst, hrow_b, hs4_len]
          simp only [List.append_assoc]
          rfl
        simp only [st1, hr_a, hkey, hmsg]; rfl
      have hb1_v : b1.val = b.val + 1 := rfl
      have hcert2_b : ProverRefine2.bytes cert2.val = (certSumcheckTrace O f0 u0 st0 b1.val (by omega)).2.1 := by
        have hstep1 : (certSumcheckTrace O f0 u0 st0 b1.val (by omega)).2.1 = (certSumcheckTrace O f0 u0 st0 (b.val + 1) (by omega)).2.1 := by
          congr!
        rw [hstep1]
        rw [htr_step, hcert2_v, bytes_append, hcert1_v, bytes_append, hcert_b, Array.val_to_slice, Array.val_to_slice,
            hbs0_b, hbc2_b, hs4_bytes, List.append_assoc]
      obtain ⟨cert_o, hrest, hco_l, hco_b⟩ := ih b1 (by change b.val + 1 + rem = 6; omega) next1 next3 st1 cert2
        (by change next1.val.length = 64 / 2 ^ (b.val + 1); rw [hnext1_l, hdiv_next]; rfl)
        (by change next3.val.length = 64 / 2 ^ (b.val + 1); rw [hnext3_l, hdiv_next]; rfl)
        hnext1_c hnext3_c
        (by change st1 = (certSumcheckTrace O f0 u0 st0 (b.val + 1) (by omega)).1; rw [htr_step])
        (by change cert2.val.length = 80 * (b.val + 1); omega)
        hcert2_b
        (fun j hj => by
          change absG (next1.val[j]'(by rw [hnext1_l, hn_val, ← hdiv_next]; exact hj)) = (certSumcheckTrace O f0 u0 st0 (b.val + 1) (by omega)).2.2.1 j
          rw [htr_step]; exact hnext1_v j (by rw [hn_val, ← hdiv_next]; exact hj))
        (fun j hj => by
          change absG (next3.val[j]'(by rw [hnext3_l, hn_val, ← hdiv_next]; exact hj)) = (certSumcheckTrace O f0 u0 st0 (b.val + 1) (by omega)).2.2.2 j
          rw [htr_step]; exact hnext3_v j (by rw [hn_val, ← hdiv_next]; exact hj))
      refine ⟨cert_o, ?_, hco_l, hco_b⟩
      have hbody : f5w24_one_tx.build_certificate_and_hints_f5_loop4.body inst inv2 { start := b, «end» := 6#usize }
            f { state := st, hash } u cert =
          Result.ok (ControlFlow.cont ({ start := b1, «end» := 6#usize }, next1, { state := st1, hash }, next3, cert2)) := by
        unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hlen_div, bind_ok, hsum_ok, prod_bind_ok]
        have hstep1 : ∀ (x y : Decic), x = s1 → y = s2 →
            (do let d ← y.sub x; let d1 ← d.sub x; let d2 ← d1.add s0; let c2 ← d2.mul_m31 inv2
                let a ← s0.to_le_bytes; let s ← lift a.to_slice
                let cert1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cert s
                let a1 ← c2.to_le_bytes; let s3 ← lift a1.to_slice
                let cert2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cert1 s3
                let i2 ← lift (UScalar.cast .U8 b); let i3 ← lift (f5w24_one_tx.ROW_ROUND.wrapping_add i2)
                let i4 ← lift (Usize.wrapping_mul 80#usize b); let i5 ← lift (Usize.wrapping_mul 80#usize b)
                let i6 ← lift (i5.wrapping_add 80#usize)
                let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) cert2 { start := i4, «end» := i6 }
                let (r, t1) ← TranscriptF5.scalar_f inst { state := st, hash } i3 s4 false
                let next1 ← f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 { start := 0#usize, «end» := n } f r (alloc.vec.Vec.with_capacity Decic n)
                let next3 ← f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 { start := 0#usize, «end» := n } u r (alloc.vec.Vec.with_capacity Decic n)
                Result.ok (ControlFlow.cont (β := alloc.vec.Vec U8) (({ start := b1, «end» := 6#usize } : core.ops.range.Range Usize), next1, t1, next3, cert2))) =
            Result.ok (ControlFlow.cont (β := alloc.vec.Vec U8) (({ start := b1, «end» := 6#usize } : core.ops.range.Range Usize), next1, ({ state := st1, hash } : TranscriptF5 H), next3, cert2)) := by
          rintro x y rfl rfl
          rw [hd_ok, bind_ok, hd1_ok, bind_ok, hd2_ok, bind_ok, hc2_ok, bind_ok, hbs0_ok, bind_ok, bind_lift, hext1, bind_ok,
              hbc2_ok, bind_ok, bind_lift, hext2, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
          dsimp only [i4, i6, row_b] at hs4_ok hr_ok
          rw [hs4_ok, bind_ok, hr_ok, prod_bind_ok, hnext1_ok, bind_ok, hnext3_ok, bind_ok]
        exact hstep1 s1 s2 rfl rfl
      unfold f5w24_one_tx.build_certificate_and_hints_f5_loop4; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  exact houter 6 0#usize (by decide) f_init u_init st0
    (alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 480 (usize_lt_pow_big _ (by decide))))
    (by simpa using hf0_len) (by simpa using hu0_len) hf0_c hu0_c
    (by change st0 = (certSumcheckTrace O f0 u0 st0 0 (by decide)).1; rw [certSumcheckTrace_zero])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by change _ = (certSumcheckTrace O f0 u0 st0 0 (by decide)).2.1; rw [certSumcheckTrace_zero]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, ProverRefine2.bytes])
    (fun j hj => by change absG _ = (certSumcheckTrace O f0 u0 st0 0 (by decide)).2.2.1 j; rw [certSumcheckTrace_zero]; exact hf0_v j (by simpa using hj))
    (fun j hj => by change absG _ = (certSumcheckTrace O f0 u0 st0 0 (by decide)).2.2.2 j; rw [certSumcheckTrace_zero]; exact hu0_v j (by simpa using hj))

/-- In checked_geometry_f5, line_x uses the first lane in the group.
The value stored in line_z is the double of line_x. -/
def replayLineZ (q : ℕ) : M :=
  2 * (2 * (Domain.factored (q / 4 * 4)).1 ^ 2 - 1) ^ 2 - 1

/-- The certificate loop doubles the stored coordinate once more. -/
def replayNode (q : ℕ) : M := 2 * replayLineZ q ^ 2 - 1

/-- Remaining verifier equations on the assembled prefix with 900 zero bytes.
The hints are recomputed from the transcript queries. -/
structure VerifierReplaySpec {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (prefix_with_nodes : Slice U8)
    (alpha_pt : Array Quintic 10#usize)
    (z_pts : Array QuinticCirclePoint 3#usize) (kappa rho : Quintic)
    (alpha_g : Array Decic 2#usize) (queries : Array U32 21#usize)
    (state_after35 : Block) (rel_claim query_claim : Decic) : Prop where
  from_proof_ok : ∀ (buf2 : alloc.vec.Vec U8),
    buf2.val = prefix_with_nodes.val ++ List.replicate 900 0#u8 →
    ∃ (val : f5w24_verify.PreparedF5W24) (g1 : Array Decic 30#usize),
      f5w24_verify.PreparedF5W24.from_proof inst pub (alloc.vec.Vec.deref buf2) hash
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (core.result.Result.Ok val, g1) ∧
      val.queries = queries ∧ val.rho = rho ∧ val.alpha = alpha_g ∧
      val.point_alpha = alpha_pt ∧ val.z = z_pts ∧ val.kappa = kappa ∧
      val.state = state_after35 ∧ CanonG val.claim ∧
      ∀ (hints : alloc.vec.Vec U8),
        f5w24_one_tx.compute_geometry_hints_f5 queries = Result.ok (core.result.Result.Ok hints) →
        ∃ (geo : f5w24_one_tx.QueryGeometryF5) (proj : f5w24_one_tx.ProjectedF5)
          (merged : Array Decic 4#usize) (lhs1 rhs1 : Decic) (w : Array Quintic 21#usize)
          (openings : Slice U8) (r0_sl r1_sl : Slice U8) (c_mid : Decic),
          f5w24_one_tx.checked_geometry_f5 queries (alloc.vec.Vec.deref hints) = Result.ok (core.result.Result.Ok geo) ∧
          (∃ hlz : geo.line_z.val.length = 21,
            (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt))) ∧
            (∀ i : Fin 21,
              absM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt)) =
                replayLineZ (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val)) ∧
          f5w24_weights.powers_f 21#usize rho = Result.ok w ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 32440 (usize_lt_pow_big _ (by decide)) } = Result.ok openings ∧
          f5w24_one_tx.projected_f5 w geo = Result.ok (core.result.Result.Ok proj) ∧
          f5w24_one_tx.joint_base_g openings g1 proj.circle = Result.ok (core.result.Result.Ok merged) ∧
          f5w24_one_tx.line_sums_and_cubic_g openings queries geo w (alloc.vec.Vec.deref proj.line)
            alpha_g merged = Result.ok (lhs1, rhs1, query_claim) ∧
          core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1 = Result.ok false ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10120 (usize_lt_pow_big _ (by decide)) } = Result.ok r0_sl ∧
          f5w24_one_tx.finish_relation_round_g r0_sl (alpha_g.val[0]'(by rw [alpha_g.property]; decide)) val.claim =
            Result.ok (core.result.Result.Ok c_mid) ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 10152 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide)) } = Result.ok r1_sl ∧
          f5w24_one_tx.finish_relation_round_g r1_sl (alpha_g.val[1]'(by rw [alpha_g.property]; decide)) c_mid =
            Result.ok (core.result.Result.Ok rel_claim)

end
end V2.ProverRefine4
