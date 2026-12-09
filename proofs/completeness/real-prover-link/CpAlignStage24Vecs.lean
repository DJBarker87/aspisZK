import PlatformWord
import CpAlignStage24Weights
import CpAlignStage24Query
import AspisBlitzRustConvW15Final
import AspisBlitzRustConvW6Tail
import AspisHonestFinalRowsW5
import AspisHonestCertificate

/-!
# CpAlign Stage 24 (`final_sumcheck_vectors` + 6-Round Stage-D Certificate Equality) (`CpAlignStage24Vecs`)

Closes the two remaining core pieces of Stage 24:
1. **Bytes `[8, 28359)` Slice Congruence** (`pa_canonical_scan_eq_of_front_eq`,
   `pa_prepare_packed_eq_of_front_eq`, `pa_relation_view_eq_of_front_eq`,
   `pa_openings_slice_eq_of_front_eq`): any two byte slices of length `≥ 28359` agreeing on
   bytes `8..28359` produce identical outputs across Stages 2–8 of `ProverAspis`.
2. **`pa_final_sumcheck_vectors_of_model_accepts`**: from `ProverAspis...verify_unobserved ... wire = ok (.Ok ())`
   (already proved in `CpAlignStage24Pre`) + `ModelAccepts D H input` + `[8, 28359)` agreement
   between `compact` and `wire`, proves that emitted
   `ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors HostSha256 pubPA compact ()`
   returns `ok (.Ok (p_pa, claim_pa, rhs2_pa, f_pa, rel_pa, query_pa))` with all canonicality
   invariants and exact algebraic agreement with `i_src.data`, `i_src.state32`, `q`, `relW`,
   `qweight`, `p1.eval alpha1`, and `rhs2Of`.
3. **`cert_eq_of_stageD_rounds`**: 6-round induction via `AspisRefine.HonestFinalRowsW5.roundsFrom_pair_take`
   and `AspisRefine.final_round_scalar_refines`, proving that the 384-byte Stage-D certificate
   emitted by `one_tx.pack` equals `AspisRefine.HonestCertificate.certificate pairs`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open AspisV8R15.ExactTowerBase AspisWideTower AspisAcceptance AspisFuture.StageD
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Messages
open AspisRefine.HonestFinalRowsW5 AspisRefine.HonestCertificate
open AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW4 AspisBlitzRustConvW6 AspisBlitzRustConvW15
open PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.S8
open CpLink CpLink.VerifyBridge CpVerif CpVerif.Reverse

attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 AspisR1.RoundPairing.quarter

/-! ## 1. Bytes `[8, 28359)` Slice Congruence for `ProverAspis` -/

private theorem eq_compact_OFF_Y1_v :
    ProverAspis.compact.OFF_Y1 = AspisX1.aspis_r1_cost_probe.compact.OFF_Y1 := by
  unfold ProverAspis.compact.OFF_Y1 AspisX1.aspis_r1_cost_probe.compact.OFF_Y1
    ProverAspis.compact.OFF_SEMANTIC AspisX1.aspis_r1_cost_probe.compact.OFF_SEMANTIC
    ProverAspis.compact.HEADER
    ProverAspis.compact.COMPACT_SEMANTIC AspisX1.aspis_r1_cost_probe.compact.COMPACT_SEMANTIC
    ProverAspis.compact.SEMANTIC_COMPACT_VALUES AspisX1.aspis_r1_cost_probe.compact.SEMANTIC_COMPACT_VALUES
  rw [eq_compact_LOGICAL_SEMANTIC]

private theorem eq_compact_OFF_INACTIVE_v :
    ProverAspis.compact.OFF_INACTIVE = AspisX1.aspis_r1_cost_probe.compact.OFF_INACTIVE := by
  unfold ProverAspis.compact.OFF_INACTIVE AspisX1.aspis_r1_cost_probe.compact.OFF_INACTIVE
    ProverAspis.compact.COMPACT_Y1 AspisX1.aspis_r1_cost_probe.compact.COMPACT_Y1
  rw [eq_compact_OFF_Y1_v]

private theorem eq_compact_OFF_ROUND0_v :
    ProverAspis.compact.OFF_ROUND0 = AspisX1.aspis_r1_cost_probe.compact.OFF_ROUND0 := by
  unfold ProverAspis.compact.OFF_ROUND0 AspisX1.aspis_r1_cost_probe.compact.OFF_ROUND0
  rw [eq_compact_OFF_INACTIVE_v]

private theorem eq_compact_OFF_FOLDED_ROOT_v :
    ProverAspis.compact.OFF_FOLDED_ROOT = AspisX1.aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT := by
  unfold ProverAspis.compact.OFF_FOLDED_ROOT AspisX1.aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT
  rw [eq_compact_OFF_ROUND0_v]

private theorem eq_compact_OFF_ROUND1_v :
    ProverAspis.compact.OFF_ROUND1 = AspisX1.aspis_r1_cost_probe.compact.OFF_ROUND1 := by
  unfold ProverAspis.compact.OFF_ROUND1 AspisX1.aspis_r1_cost_probe.compact.OFF_ROUND1
  rw [eq_compact_OFF_FOLDED_ROOT_v]

private theorem eq_compact_OFF_FINAL_v :
    ProverAspis.compact.OFF_FINAL = AspisX1.aspis_r1_cost_probe.compact.OFF_FINAL := by
  unfold ProverAspis.compact.OFF_FINAL AspisX1.aspis_r1_cost_probe.compact.OFF_FINAL
  rw [eq_compact_OFF_ROUND1_v]

private theorem pa_OFF_SEMANTIC_val : ProverAspis.compact.OFF_SEMANTIC = 16#usize := by
  unfold ProverAspis.compact.OFF_SEMANTIC ProverAspis.compact.HEADER; rfl

private theorem pa_OFF_Y1_val : ProverAspis.compact.OFF_Y1 = ok 7031#usize := by
  rw [eq_compact_OFF_Y1_v]; exact Parser.offset_y1

private theorem pa_OFF_INACTIVE_val : ProverAspis.compact.OFF_INACTIVE = ok 7495#usize := by
  rw [eq_compact_OFF_INACTIVE_v]; exact Parser.offset_inactive

private theorem pa_OFF_ROUND0_val : ProverAspis.compact.OFF_ROUND0 = ok 7527#usize := by
  rw [eq_compact_OFF_ROUND0_v]; exact Parser.offset_round0

private theorem pa_OFF_FOLDED_ROOT_val : ProverAspis.compact.OFF_FOLDED_ROOT = ok 7751#usize := by
  rw [eq_compact_OFF_FOLDED_ROOT_v]; exact Parser.offset_folded_root

private theorem pa_OFF_ROUND1_val : ProverAspis.compact.OFF_ROUND1 = ok 7783#usize := by
  rw [eq_compact_OFF_ROUND1_v]; exact Parser.offset_round1

private theorem pa_OFF_FINAL_val : ProverAspis.compact.OFF_FINAL = ok 8007#usize := by
  rw [eq_compact_OFF_FINAL_v]; exact Parser.offset_final

private theorem pa_OFF_OPENINGS_val : ProverAspis.compact.OFF_OPENINGS = ok 10055#usize := by
  rw [eq_compact_OFF_OPENINGS]; exact Parser.offset_openings

private theorem pa_OFF_NODES_val : ProverAspis.compact.OFF_NODES = ok 28359#usize := by
  rw [eq_compact_OFF_NODES]; exact Parser.packed_off_nodes

private theorem usize_add_ok_v (a b c : Usize) (h : a.val + b.val = c.val) (hc : c.val < 2 ^ 32) :
    a + b = ok c := by
  change UScalar.add a b = ok c
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hcb : UScalar.check_bounds UScalarTy.Usize (a.val + b.val) = true := by
    rw [h]
    rcases PlatformWord.numBits_eq with hnb | hnb <;>
      simp [UScalar.check_bounds, UScalar.cMax, UScalarTy.numBits, hnb] <;> omega
  rw [dite_eq_left hcb]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  simp [h]

private theorem pa_OPENING_val : ProverAspis.compact.OPENING = ok 832#usize := by
  unfold ProverAspis.compact.OPENING
  rw [usize_add_ok_v 480#usize 128#usize 608#usize rfl (by decide), bind_ok]
  rw [usize_add_ok_v 608#usize 32#usize 640#usize rfl (by decide), bind_ok]
  rw [usize_add_ok_v 640#usize 32#usize 672#usize rfl (by decide), bind_ok]
  rw [usize_add_ok_v 672#usize 128#usize 800#usize rfl (by decide), bind_ok]
  exact usize_add_ok_v 800#usize 32#usize 832#usize rfl (by decide)

/-- Any two byte slices of length `≥ 28359` agreeing on `[8, 28359)` return identical sub-slices
for every range `[a, b) ⊆ [8, 28359)`. -/
theorem slice_index_range_eq_of_front_eq (s1 s2 : Slice U8)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8)
    (a b : Usize) (ha : 8 ≤ a.val) (hab : a.val ≤ b.val) (hb : b.val ≤ 28359) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s1 { start := a, «end» := b } =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s2 { start := a, «end» := b } := by
  have hsp1 := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s1
    (by change a.val ≤ b.val; exact hab) (by simp [Slice.length]; omega)
  have hsp2 := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s2
    (by change a.val ≤ b.val; exact hab) (by simp [Slice.length]; omega)
  obtain ⟨r1, hr1, hr1v, _⟩ := wp_to_ok_l hsp1
  obtain ⟨r2, hr2, hr2v, _⟩ := wp_to_ok_l hsp2
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
  dsimp only
  rw [hr1, hr2]
  apply congrArg ok; apply Slice.ext
  rw [hr1v, hr2v]
  have hlen1 : (s1.val.slice a.val b.val).length = b.val - a.val := by
    simp [List.slice]; omega
  have hlen2 : (s2.val.slice a.val b.val).length = b.val - a.val := by
    simp [List.slice]; omega
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro i hi1 hi2
  have hi : i < b.val - a.val := hlen1 ▸ hi1
  have hget1 : (s1.val.slice a.val b.val)[i]'hi1 = s1.val[a.val + i]'(by omega) := by
    simp [List.slice]
  have hget2 : (s2.val.slice a.val b.val)[i]'hi2 = s2.val[a.val + i]'(by omega) := by
    simp [List.slice]
  rw [hget1, hget2]
  have hf_get := congrArg (fun l : List U8 => l[a.val + i - 8]?) hfront
  have hlt_f1 : a.val + i - 8 < ((s1.val.slice 0 28359).drop 8).length := by
    simp [List.slice]; omega
  have hlt_f2 : a.val + i - 8 < ((s2.val.slice 0 28359).drop 8).length := by
    simp [List.slice]; omega
  rw [List.getElem?_eq_getElem hlt_f1, List.getElem?_eq_getElem hlt_f2] at hf_get
  have hval := Option.some.inj hf_get
  have he1 : ((s1.val.slice 0 28359).drop 8)[a.val + i - 8]'hlt_f1 = s1.val[a.val + i]'(by omega) := by
    simp only [List.slice, List.getElem_drop, List.getElem_take, List.drop_zero]
    congr 1; omega
  have he2 : ((s2.val.slice 0 28359).drop 8)[a.val + i - 8]'hlt_f2 = s2.val[a.val + i]'(by omega) := by
    simp only [List.slice, List.getElem_drop, List.getElem_take, List.drop_zero]
    congr 1; omega
  rw [← he1, ← he2, hval]

theorem pa_wide_view_eq_of_front_eq (s1 s2 sem y1 : Slice U8)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8) :
    ProverAspis.verifier.candidate.wide_view s1 sem y1 =
    ProverAspis.verifier.candidate.wide_view s2 sem y1 := by
  unfold ProverAspis.verifier.candidate.wide_view
  rw [pa_OFF_INACTIVE_val, pa_OFF_ROUND0_val, pa_OFF_FOLDED_ROOT_val,
    pa_OFF_ROUND1_val, pa_OFF_FINAL_val, pa_OFF_OPENINGS_val]
  simp only [bind_ok]
  rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7495#usize 7527#usize (by decide) (by decide) (by decide)]
  congr 1; funext s
  congr 1; funext o
  cases o with
  | none => rfl
  | some v =>
    dsimp only
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7527#usize 7751#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl1
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7751#usize 7783#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl2
    congr 1; funext r
    congr 1; funext a
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7783#usize 8007#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl3
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 8007#usize 10055#usize (by decide) (by decide) (by decide)]

theorem pa_prepare_packed_eq_of_front_eq {H : Type}
    (d : ProverAspis.aspis_core.digest.Digest32 H)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (s1 s2 : Slice U8) (h : H) (hook : ProverAspis.verifier.candidate.one_tx.Hook)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8) :
    ProverAspis.verifier.candidate.one_tx.prepare_packed d pub s1 h hook g =
    ProverAspis.verifier.candidate.one_tx.prepare_packed d pub s2 h hook g := by
  unfold ProverAspis.verifier.candidate.one_tx.prepare_packed
  congr 1; funext i
  congr 1; funext i1
  simp only [Aeneas.Std.lift, bind_ok]
  congr 1; funext r
  congr 1; funext r1
  congr 1; funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    dsimp only
    congr 1; funext s_dm deref_mut_back
    congr 1; funext sp
    rcases sp with ⟨⟨sem, y1⟩, sp_back⟩
    change Aeneas.Std.bind ProverAspis.compact.OFF_Y1 _ = Aeneas.Std.bind ProverAspis.compact.OFF_Y1 _
    rw [pa_OFF_Y1_val, pa_OFF_SEMANTIC_val, bind_ok, bind_ok]
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 16#usize 7031#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl1
    congr 1; funext ex1
    rcases ex1 with ⟨r2, sem1⟩
    change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2) _ =
      Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r2) _
    congr 1; funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue _ =>
      change Aeneas.Std.bind ProverAspis.compact.OFF_INACTIVE _ =
        Aeneas.Std.bind ProverAspis.compact.OFF_INACTIVE _
      rw [pa_OFF_INACTIVE_val, bind_ok, bind_ok]
      rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7031#usize 7495#usize (by decide) (by decide) (by decide)]
      congr 1; funext sl2
      congr 1; funext ex2
      rcases ex2 with ⟨r3, y11⟩
      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r3) _ =
        Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r3) _
      congr 1; funext cf2
      cases cf2 with
      | Break residual => rfl
      | Continue _ =>
        change Aeneas.Std.bind (alloc.vec.Vec.index _ _ _) _ =
          Aeneas.Std.bind (alloc.vec.Vec.index _ _ _) _
        congr 1; funext s4
        congr 1; funext s5
        rw [pa_wide_view_eq_of_front_eq s1 s2 s4 s5 h1 h2 hfront]

theorem pa_relation_view_eq_of_front_eq (s1 s2 : Slice U8)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8) :
    ProverAspis.verifier.candidate.one_tx.relation_view s1 =
    ProverAspis.verifier.candidate.one_tx.relation_view s2 := by
  unfold ProverAspis.verifier.candidate.one_tx.relation_view
  rw [pa_OFF_INACTIVE_val, pa_OFF_ROUND0_val, pa_OFF_FOLDED_ROOT_val,
    pa_OFF_ROUND1_val, pa_OFF_FINAL_val, pa_OFF_OPENINGS_val]
  simp only [bind_ok]
  rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7495#usize 7527#usize (by decide) (by decide) (by decide)]
  congr 1; funext s
  congr 1; funext o
  cases o with
  | none => rfl
  | some v =>
    dsimp only
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7527#usize 7751#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl1
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7783#usize 8007#usize (by decide) (by decide) (by decide)]
    congr 1; funext sl2
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 8007#usize 10055#usize (by decide) (by decide) (by decide)]

theorem pa_opening_eq_of_front_eq (s1 s2 : Slice U8) (idx : Usize) (hidx : idx.val < 22)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8) :
    ProverAspis.verifier.candidate.opening s1 idx =
    ProverAspis.verifier.candidate.opening s2 idx := by
  unfold ProverAspis.verifier.candidate.opening
  rw [pa_OPENING_val, pa_OFF_OPENINGS_val]
  simp only [Aeneas.Std.lift, bind_ok]
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
    have := PlatformWord.uscalar_usize_max_ge
    simp only [UScalar.size_def, UScalar.max_def] at *; omega
  have hmul : (Usize.wrapping_mul idx 832#usize).val = idx.val * 832 := by
    rw [Usize.wrapping_mul_val_eq, show (832#usize : Usize).val = 832 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hat : (Usize.wrapping_add 10055#usize (Usize.wrapping_mul idx 832#usize)).val = 10055 + idx.val * 832 := by
    rw [Usize.wrapping_add_val_eq, show (10055#usize : Usize).val = 10055 from rfl, hmul, Nat.mod_eq_of_lt (by omega)]
  have hend : (Usize.wrapping_add (Usize.wrapping_add 10055#usize (Usize.wrapping_mul idx 832#usize)) 832#usize).val =
      10055 + idx.val * 832 + 832 := by
    rw [Usize.wrapping_add_val_eq, hat, show (832#usize : Usize).val = 832 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront _ _ (by omega) (by omega) (by omega)

theorem pa_canonical_scan_eq_of_front_eq (s1 s2 : Slice U8)
    (h1 : 28359 ≤ s1.val.length) (h2 : 28359 ≤ s2.val.length)
    (hfront : (s1.val.slice 0 28359).drop 8 = (s2.val.slice 0 28359).drop 8) :
    ProverAspis.verifier.candidate.canonical_scan s1 =
    ProverAspis.verifier.candidate.canonical_scan s2 := by
  have hloop_clean : ∀ (n : Usize) (hn : n.val = 22) (rem : Nat) (k : Usize), k.val + rem = 22 →
      ProverAspis.verifier.candidate.canonical_scan_loop { start := k, «end» := n } s1 =
      ProverAspis.verifier.candidate.canonical_scan_loop { start := k, «end» := n } s2 := by
    intro n hn rem
    induction rem with
    | zero =>
      intro k hk
      have hk22 : k.val = 22 := by omega
      have hnext := range_next_none k n (by omega)
      have hbody1 : ProverAspis.verifier.candidate.canonical_scan_loop.body s1 { start := k, «end» := n } =
          ok (ControlFlow.done (core.result.Result.Ok ())) := by
        unfold ProverAspis.verifier.candidate.canonical_scan_loop.body; rw [hnext, bind_ok]; rfl
      have hbody2 : ProverAspis.verifier.candidate.canonical_scan_loop.body s2 { start := k, «end» := n } =
          ok (ControlFlow.done (core.result.Result.Ok ())) := by
        unfold ProverAspis.verifier.candidate.canonical_scan_loop.body; rw [hnext, bind_ok]; rfl
      unfold ProverAspis.verifier.candidate.canonical_scan_loop
      rw [loop.eq_1, loop.eq_1, hbody1, hbody2, bind_ok, bind_ok]
    | succ r ih =>
      intro k hk
      have hk22 : k.val < 22 := by omega
      let k1 := mkUsize (k.val + 1) (by omega)
      have hnext := range_next_some k n (by omega) (by omega)
      have hstep (s : Slice U8) : ProverAspis.verifier.candidate.canonical_scan_loop.body s { start := k, «end» := n } =
          (do let sl ← ProverAspis.verifier.candidate.opening s k
              let r ← ProverAspis.verifier.candidate.scan_opening sl
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | .Continue _ => ok (ControlFlow.cont { start := k1, «end» := n })
              | .Break residual => do
                  let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                    (core.convert.FromSame ProverAspis.verifier.Error) residual
                  ok (ControlFlow.done r1)) := by
        unfold ProverAspis.verifier.candidate.canonical_scan_loop.body; rw [hnext, bind_ok]; rfl
      unfold ProverAspis.verifier.candidate.canonical_scan_loop
      rw [loop.eq_1, loop.eq_1, hstep s1, hstep s2, pa_opening_eq_of_front_eq s1 s2 k hk22 h1 h2 hfront]
      cases ProverAspis.verifier.candidate.opening s2 k with
      | div => simp only [Aeneas.Std.bind_div]
      | vis _ _ => simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact nomatch r
      | ret sl =>
        simp only [bind_ok]
        cases ProverAspis.verifier.candidate.scan_opening sl with
        | div => simp only [Aeneas.Std.bind_div]
        | vis _ _ => simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact nomatch r
        | ret r =>
          simp only [bind_ok]
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_ok]
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            exact ih k1 (by simp [k1, mkUsize_val]; omega)
  unfold ProverAspis.verifier.candidate.canonical_scan
  rw [pa_OFF_Y1_val, pa_OFF_INACTIVE_val, pa_OFF_ROUND0_val, pa_OFF_FOLDED_ROOT_val,
    pa_OFF_ROUND1_val, pa_OFF_OPENINGS_val]
  simp only [Aeneas.Std.lift, bind_ok]
  rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7031#usize 7495#usize (by decide) (by decide) (by decide)]
  congr 1; funext sl0
  congr 1; funext r0
  congr 1; funext cf0
  cases cf0 with
  | Break _ => rfl
  | Continue _ =>
    dsimp only
    have h7527 : (Usize.wrapping_add 7495#usize 32#usize).val = 7527 := by
      have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
        have := PlatformWord.uscalar_usize_max_ge
        simp only [UScalar.size_def, UScalar.max_def] at *; omega
      rw [Usize.wrapping_add_val_eq, show (7495#usize : Usize).val = 7495 from rfl,
        show (32#usize : Usize).val = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7495#usize (Usize.wrapping_add 7495#usize 32#usize)
      (by decide) (by rw [show (7495#usize : Usize).val = 7495 from rfl, h7527]; omega) (by rw [h7527]; omega)]
    congr 1; funext sl1
    congr 1; funext r1
    congr 1; funext cf1
    cases cf1 with
    | Break _ => rfl
    | Continue _ =>
      dsimp only
      rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7527#usize 7751#usize (by decide) (by decide) (by decide)]
      congr 1; funext sl2
      congr 1; funext r2
      congr 1; funext cf2
      cases cf2 with
      | Break _ => rfl
      | Continue _ =>
        dsimp only
        rw [slice_index_range_eq_of_front_eq s1 s2 h1 h2 hfront 7783#usize 10055#usize (by decide) (by decide) (by decide)]
        congr 1; funext sl3
        congr 1; funext r3
        congr 1; funext cf3
        cases cf3 with
        | Break _ => rfl
        | Continue _ => exact hloop_clean 22#usize rfl 22 0#usize rfl

/-! ## 2. `pa_final_sumcheck_vectors_of_model_accepts` -/

private theorem mapArray_repeat_zero_29_v :
    mapArray trWideExact (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
    Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
  rw [mapArray_repeat, trWideExact_zero_w]

private theorem slice_index_range_eq_byteSlice_v (proof openings : Slice U8)
    (a b : Usize) (ha : a.val = 10055) (hb : b.val = 28359)
    (hlen : proof.val.length = 55815)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
      { start := a, «end» := b } = ok openings) :
    openings = Parser.byteSlice proof 10055 18304 := by
  have hspec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } proof (by change a.val ≤ b.val; omega) (by simp [Slice.length, hb, hlen])
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice at h
  dsimp only at h
  rw [h] at hspec
  have hval : openings.val = proof.val.slice a.val b.val := ((Aeneas.Std.WP.spec_ok openings).mp hspec).1
  apply Slice.ext
  rw [hval, ha, hb]
  simp [Parser.byteSlice, Slice.from_val, List.slice]

/-- **Stage 24 Vectors Refinement (`pa_final_sumcheck_vectors_of_model_accepts`)**:
From `ProverAspis...verify_unobserved ... wire = ok (.Ok ())` (proved in `CpAlignStage24Pre`)
plus `ModelAccepts D H input` and `[8, 28359)` agreement between `compact` and `wire`,
emitted `ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors HostSha256 pubPA compact ()`
returns `ok (.Ok (p_pa, cl1_pa, rhs2_pa, f_pa, rel_pa, query_pa))` with full canonicality and
exact model alignment on all 6 outputs. -/
theorem pa_final_sumcheck_vectors_of_model_accepts
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (X : AspisR1.LiteralByteProtocol.Extractor)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (entryCtx : EntryContext)
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pubPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (wire compact : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (himg : InputImage (trPublic pubPA) wire input)
    (hnbad : ¬ Bad D X entryCtx H input)
    (hmodel : Transport.ModelAccepts D H input)
    (hx1_ver : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (AspisRefine.dig H) (trPublic pubPA) wire () = ok (.Ok ()))
    (hpa_ver : ProverAspis.verifier.candidate.one_tx.verify_unobserved
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA wire () = ok (.Ok ()))
    (hshape_c : ProverAspis.verifier.candidate.parse_shape compact = ok (.Ok ProverAspis.transport.Variant.S2))
    (hcompact_len : 28359 ≤ compact.val.length)
    (hfront : (compact.val.slice 0 28359).drop 8 = (wire.val.slice 0 28359).drop 8) :
    ∃ (mpub : Semantic.ModelPublic) (parsed : Parsed)
      (q : Fin 22 → Fin 262144) (i_src : AspisR1.RecordedBinaryExperimentBin.SourceInputs)
      (p_pa : ProverAspis.verifier.Prepared)
      (cl1_pa rhs2_pa : ProverAspis.aspis_core.field.wide_exact.WideExact)
      (f_pa rel_pa : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact)
      (query_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31),
      Semantic.absPublic (trPublic pubPA) = ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes wire) = some parsed ∧
      AspisR1.OraclePortSelectedDraft.queries
        (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes wire) parsed H 40)) = some q ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input parsed q
        (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes wire) parsed H 40)) = some i_src ∧
      ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA compact () =
        ok (.Ok (p_pa, cl1_pa, rhs2_pa, f_pa, rel_pa, query_pa)) ∧
      p_pa.queries.val.map UScalar.val = List.ofFn (fun j : Fin 22 => (q j).val) ∧
      CanonWide cl1_pa ∧ CanonWide rhs2_pa ∧
      f_pa.val.length = 64 ∧ rel_pa.val.length = 64 ∧ query_pa.val.length = 64 ∧
      AllCanonWide f_pa.val ∧ AllCanonWide rel_pa.val ∧ AllCanonQM31 query_pa.val ∧
      p_pa.state = AspisRefine.bytesOf i_src.state32 ∧
      absKQ p_pa.rho = AspisR1.SelectedChallengeMap.rhoOf i_src.rho ∧
      absEW cl1_pa = i_src.data.p1.eval i_src.data.alpha1 ∧
      absEW rhs2_pa = rhs2Of AspisR1.LiteralOpeningView.eK (absKQ p_pa.rho)
        (AspisR1.QueryResidualBridge.values i_src.data q) ∧
      (∀ j : Fin 64, absWideVec f_pa j.val = natVec i_src.data.f j.val) ∧
      (∀ j : Fin 64, absWideSlice (alloc.vec.Vec.deref rel_pa) j.val = natVec (relW i_src.data) j.val) ∧
      (∀ j : Fin 64, AspisR1.LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val) =
        qweight AspisR1.LiteralOpeningView.eK (absKQ p_pa.rho)
          (AspisAcceptance.basisE AspisR1.LiteralOpeningView.eK q) j.val) := by
  -- 0. Unpack ModelAccepts details
  obtain ⟨mpub, parsed, hpub, hp, _hguard, _hlen40, q, i_src, _hreached, hq, hmerkle, hi, hverifyS⟩ :=
    model_accepts_details D X (trPublic pubPA) wire H input himg hmodel
  have hclean : ¬ Collision.LeafDupColl H parsed q := by
    intro hcoll
    apply hnbad
    obtain ⟨mpub', parsed', hpub', hp', hstored, hstmt, _⟩ := himg
    have ep : mpub' = mpub := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
    have er : parsed' = parsed := Option.some.inj (hp'.symm.trans hp)
    exact ⟨parsed, q, by rw [hstored]; exact hp, by rw [hstored, hstmt, ep]; exact hq, hcoll⟩
  have hwire_len : wire.val.length = 55815 := by
    have hl := AspisOneTx.parsedSummed_length _ _ hp
    rw [(AspisOneTx.parseSummed_header _ _ hp).2] at hl
    simpa [codecModelBytes] using hl
  have hwire_ge : 28359 ≤ wire.val.length := by omega
  -- 1a. Extract `hprep_x1` from `hx1_ver` and lift to `ProverAspis` via `x1_prepare_packed_ok_implies_pa`
  have hx1_prep_ex : ∃ (p_pa0 : ProverAspis.verifier.Prepared)
      (g1_pa0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize),
      ProverAspis.verifier.candidate.one_tx.prepare_packed
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA wire ()
        ProverAspis.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok p_pa0, g1_pa0) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed
        (AspisRefine.dig H) (trPublic pubPA) wire ()
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
        (Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (.Ok (trPrepared p_pa0), mapArray trWideExact g1_pa0) ∧
      CanonPrepared p_pa0 ∧ HasCanon.canon g1_pa0 := by
    unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked at hx1_ver
    obtain ⟨xr0, _, hx1_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1_ver
    cases xr0 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hx1_ver
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1_ver
      obtain ⟨xr1, _, hx1_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1_ver
      cases xr1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hx1_ver
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hx1_ver
        obtain ⟨_, _, hx1_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1_ver
        obtain ⟨⟨xr2, xg1⟩, hxprep, hx1_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hx1_ver
        cases xr2 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hx1_ver
        | Ok xp =>
          have hxprep' : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed
              (AspisRefine.dig H) (trPublic pubPA) wire ()
              AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
              (mapArray trWideExact (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)) =
              ok (.Ok xp, xg1) := by
            rw [mapArray_repeat_zero_29_v]; exact hxprep
          obtain ⟨p_pa0, g1_pa0, hpp0, htr_p, htr_g, hcp0, hcg0⟩ :=
            x1_prepare_packed_ok_implies_pa hd hco htz hResPA ContractReserve hSmallPA hBufPA hBoxPA
              pubPA wire
              (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
              xp xg1 hxprep'
          exact ⟨p_pa0, g1_pa0, hpp0, by rw [htr_p, htr_g]; exact hxprep, hcp0, hcg0⟩
  obtain ⟨p_pa0, g1_pa0, hprep_pa0, hprep_x1_0, hp_canon0, hg1_canon0⟩ := hx1_prep_ex
  -- 1b. Unpack Stages 1..8 of `hpa_ver` on `wire`
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
    ProverAspis.verifier.candidate.one_tx.verify_hooked at hpa_ver
  obtain ⟨r0, _hp0, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hpa_ver
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
    obtain ⟨r1, hscan_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
    cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hpa_ver
    | Ok _ =>
      have hscan_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan wire = ok (.Ok ()) :=
        canonical_scan_ok_eq wire hscan_w
      obtain ⟨hBaseScan, hSecScan⟩ := firstBaseScan_of_canonical_scan wire hwire_len hscan_x1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
      obtain ⟨_, _, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
      obtain ⟨⟨r2, g1_pa⟩, hprep_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hpa_ver
      | Ok p_pa =>
        have hpair_eq := Result.ok_injective (hprep_w.symm.trans hprep_pa0)
        have hp_eq : p_pa = p_pa0 := core.result.Result.Ok.inj (congrArg Prod.fst hpair_eq)
        have hg_eq : g1_pa = g1_pa0 := congrArg Prod.snd hpair_eq
        have hprep_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed
            (AspisRefine.dig H) (trPublic pubPA) wire ()
            AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) =
            ok (.Ok (trPrepared p_pa), mapArray trWideExact g1_pa) := by
          rw [hp_eq, hg_eq]; exact hprep_x1_0
        have hp_canon : CanonPrepared p_pa := hp_eq ▸ hp_canon0
        have hg1_canon : HasCanon.canon g1_pa := hg_eq ▸ hg1_canon0
        obtain ⟨cf2, hcf2, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
        have hcf2_eq : cf2 = .Continue p_pa := Result.ok_injective hcf2.symm
        subst hcf2_eq
        obtain ⟨_, _, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
        obtain ⟨r3, hgeom_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
        cases r3 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hpa_ver
        | Ok geom_pa =>
          have hgeom_full : CanonQueryGeometryFull geom_pa :=
            pa_query_geometry_for_range_canon_full p_pa.queries geom_pa hgeom_w
          have hgeom_x1 : AspisX1.aspis_r1_cost_probe.verifier.QueryGeometry.for_range
              p_pa.queries 0#usize AspisX1.aspis_r1_cost_probe.compact.QUERIES =
              ok (.Ok (trQueryGeometry geom_pa)) := by
            rw [← eq_compact_QUERIES]
            exact queryGeometry_for_range_ok_eq p_pa.queries 0#usize ProverAspis.compact.QUERIES geom_pa hgeom_w
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
          obtain ⟨i0, hi0, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
          have hi0_eq : i0 = 10055#usize := Result.ok_injective (hi0.symm.trans pa_OFF_OPENINGS_val)
          subst hi0_eq
          obtain ⟨i1, hi1, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
          have hi1_eq : i1 = 28359#usize := Result.ok_injective (hi1.symm.trans pa_OFF_NODES_val)
          subst hi1_eq
          obtain ⟨openings, hopen_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
          have hop_eq : openings = Parser.byteSlice wire 10055 18304 :=
            slice_index_range_eq_byteSlice_v wire openings 10055#usize 28359#usize (by simp) (by simp) hwire_len hopen_w
          obtain ⟨r4, hfold_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
          cases r4 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hpa_ver
          | Ok sums_pa =>
            have hlen_op : 18304 ≤ openings.val.length := by
              rw [hop_eq]; simp [Parser.byteSlice, Slice.from_val, hwire_len]
            obtain ⟨hfold_x1, hrhs2_canon⟩ :=
              pa_fold_sums_ok_implies_x1 hResPA ContractReserve hSmallX1
                openings p_pa.queries p_pa.rho hp_canon.2.2.2.1 p_pa.alpha hp_canon.2.2.1
                g1_pa hg1_canon geom_pa hgeom_full hlen_op
                (hop_eq ▸ hBaseScan) (hop_eq ▸ hSecScan) sums_pa hfold_w
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
            obtain ⟨bne, _hne, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
            cases bne with
            | true => simp at hpa_ver
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hpa_ver
              obtain ⟨r5, hrel_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hpa_ver
              | Ok v_pa =>
                have hrel_x1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.relation_view wire =
                    ok (.Ok (trView v_pa)) := by
                  rw [relation_view_eq wire, hrel_w, mapRes_ok]; rfl
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
                obtain ⟨we0, hwe0, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
                obtain ⟨hwe0_x1, hwe0_c⟩ := LiftOk.array_index_usize p_pa.alpha 0#usize hp_canon.2.2.1 we0 hwe0
                obtain ⟨r6, hfr0_w, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
                cases r6 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at hpa_ver
                | Ok cl0_pa =>
                  obtain ⟨hfr0_x1, hcl0_c⟩ :=
                    (pa_finish_relation_round_iff_x1 v_pa.round0 we0 p_pa.claim cl0_pa 0#usize
                      hwe0_c hp_canon.2.2.2.2.2.2).1 hfr0_w
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hpa_ver
                  obtain ⟨we1, hwe1, hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
                  obtain ⟨hwe1_x1, hwe1_c⟩ := LiftOk.array_index_usize p_pa.alpha 1#usize hp_canon.2.2.1 we1 hwe1
                  obtain ⟨r7, hfr1_w, _hpa_ver⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_ver
                  cases r7 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at _hpa_ver
                  | Ok cl1_pa =>
                    obtain ⟨hfr1_x1, hcl1_c⟩ :=
                      (pa_finish_relation_round_iff_x1 v_pa.round1 we1 cl0_pa cl1_pa 1#usize
                        hwe1_c hcl0_c).1 hfr1_w
                    -- 2. Construct `Join.Context` directly from `hprep_x1`!
                    have ctx : Join.Context D X (trPublic pubPA) wire H mpub parsed
                        (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src :=
                      ⟨hpub, hp, hprep_x1, hq, hi⟩
                    -- 3. Extract all model facts from `ctx`
                    have hqId := Messages.DigFact_queryIdentity D X
                      (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    have hqVal := decoded_query_values (trPrepared p_pa).queries q hqId
                    have hqList : p_pa.queries.val.map UScalar.val = List.ofFn (fun j : Fin 22 => (q j).val) := by
                      apply List.ext_getElem (by simp)
                      intro k hk1 hk2
                      have hk22 : k < 22 := by simpa using hk2
                      simp only [List.getElem_map, List.getElem_ofFn]
                      have hv := hqVal ⟨k, hk22⟩
                      simpa [trPrepared, List.getD, List.getElem?_eq_getElem (by simp; omega : k < p_pa.queries.val.length)] using hv
                    obtain ⟨estate, er⟩ := Messages.context_saved_state_rho D X
                      (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    have can := weights_context_native_inputs D X (trPublic pubPA) wire H mpub parsed
                      (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    obtain ⟨_, view_w, hview_w⟩ := weights_context_readers D X (trPublic pubPA) wire H mpub parsed
                      (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    obtain ⟨csem, cz, _, _, _, _, _⟩ := Messages.DigFact_preparedAlignment
                      D X (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx view_w hview_w
                    have hwts := hweights_proved D X (trPublic pubPA) wire H mpub parsed
                      (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    have hvar_x1 : (trPrepared p_pa).variant = AspisX1.aspis_r1_cost_probe.transport.Variant.S2 := can.1
                    have hvar_pa : p_pa.variant = ProverAspis.transport.Variant.S2 := by
                      cases hv : p_pa.variant <;> simp [trPrepared, trVariant, hv] at hvar_x1 ⊢
                    -- 3a. `rhs2` model equality via `hsecond_oca_proved`
                    have hopen_x1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) wire
                        { start := 10055#usize, «end» := 28359#usize } = ok openings := hopen_w
                    have fc : FoldContext wire (trPrepared p_pa) (trQueryGeometry geom_pa) openings :=
                      ⟨hgeom_x1, 10055#usize, 28359#usize, Parser.offset_openings, Parser.packed_off_nodes, hopen_x1⟩
                    obtain ⟨_crhs2_x1, erhs2_x1⟩ := hsecond_oca_proved D X
                      (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                      (trQueryGeometry geom_pa) openings fc hmerkle hclean (trFoldSums sums_pa) hfold_x1
                    have erhs2_pa : absEW sums_pa.rhs2 = rhs2Of AspisR1.LiteralOpeningView.eK (absKQ p_pa.rho)
                        (AspisR1.QueryResidualBridge.values i_src.data q) := by
                      rw [← absE_trWideExact sums_pa.rhs2, absKQ_eq_absQM31_tr p_pa.rho,
                        show trWideExact sums_pa.rhs2 = (trFoldSums sums_pa).rhs2 from rfl,
                        show trQM31 p_pa.rho = (trPrepared p_pa).rho from rfl, er]
                      exact erhs2_x1
                    -- 3b. `cl1_pa` model equality via `source_relationInputs` + `relation_round_converse`
                    have boundaries := (AspisOneTx.verifyS_accepted _ _ hverifyS).2.1
                    obtain ⟨hbnd1, hbnd0⟩ := (Relation.boundaries_direct_eval i_src.data).mp boundaries
                    obtain ⟨source, sem, hsource, ha, hsem, hn⟩ := context_prepared_source D X
                      (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                    obtain ⟨hrel_in, _, _⟩ := Messages.source_relationInputs D X
                      (trPublic pubPA) wire H mpub parsed (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src
                      source sem hpub hp hsource ha hsem hn hq hi
                    have ha0_x1 : Array.index_usize (trPrepared p_pa).alpha 0#usize = ok (arrayAt (trPrepared p_pa).alpha ⟨0, by decide⟩) :=
                      Relation.array_index_at (trPrepared p_pa).alpha 0#usize (by decide)
                    have ha1_x1 : Array.index_usize (trPrepared p_pa).alpha 1#usize = ok (arrayAt (trPrepared p_pa).alpha ⟨1, by decide⟩) :=
                      Relation.array_index_at (trPrepared p_pa).alpha 1#usize (by decide)
                    obtain ⟨c0, c1, hb0, hb1, ca0, ca1, cc, dp0, dp1, da0, da1, dc⟩ :=
                      hrel_in (trView v_pa) (arrayAt (trPrepared p_pa).alpha ⟨0, by decide⟩)
                        (arrayAt (trPrepared p_pa).alpha ⟨1, by decide⟩) hrel_x1 ha0_x1 ha1_x1
                    have hwe0_eq : trWideExact we0 = arrayAt (trPrepared p_pa).alpha ⟨0, by decide⟩ :=
                      Result.ok_injective (hwe0_x1.symm.trans ha0_x1)
                    have hwe1_eq : trWideExact we1 = arrayAt (trPrepared p_pa).alpha ⟨1, by decide⟩ :=
                      Result.ok_injective (hwe1_x1.symm.trans ha1_x1)
                    obtain ⟨cl0_x1, hcl0_x1, _, ecl0_x1⟩ := relation_round_converse (trView v_pa).round0 c0 hb0
                      (arrayAt (trPrepared p_pa).alpha ⟨0, by decide⟩) (trPrepared p_pa).claim ca0 cc 0#usize
                      (by rw [← dp0, dc]; exact hbnd0)
                    have hcl0_same : trWideExact cl0_pa = cl0_x1 :=
                      core.result.Result.Ok.inj (Result.ok_injective (by
                        rw [hwe0_eq] at hfr0_x1; exact hfr0_x1.symm.trans hcl0_x1))
                    obtain ⟨cl1_x1, hcl1_x1, _, ecl1_x1⟩ := relation_round_converse (trView v_pa).round1 c1 hb1
                      (arrayAt (trPrepared p_pa).alpha ⟨1, by decide⟩) cl0_x1 ca1 (hcl0_same ▸ canonE_trWideExact cl0_pa hcl0_c) 1#usize
                      (by rw [← dp1, ecl0_x1, ← dp0, ← da0]; exact hbnd1)
                    have hcl1_same : trWideExact cl1_pa = cl1_x1 :=
                      core.result.Result.Ok.inj (Result.ok_injective (by
                        rw [hwe1_eq, hcl0_same] at hfr1_x1; exact hfr1_x1.symm.trans hcl1_x1))
                    have eclaim1_pa : absEW cl1_pa = i_src.data.p1.eval i_src.data.alpha1 := by
                      rw [← absE_trWideExact cl1_pa, hcl1_same]
                      have ev1 := ecl1_x1.trans (Relation.polynomial_eval_field_agrees
                        (AspisR1.OpeningPolynomialView.polynomial c1)
                        (absE (arrayAt (trPrepared p_pa).alpha ⟨1, by decide⟩))).symm
                      simpa only [dp1, da1] using ev1
                    -- 3c. `final_message` cells & canonicality
                    have hfm_cells := FinalRows.context_final_message_cells D X (trPublic pubPA) wire H mpub parsed
                      (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx (trView v_pa) hrel_x1
                    have hfm_canon : finalMessageCanonical (trView v_pa).final_message := by
                      have ev := FinalRows.relation_view_final wire (trView v_pa) hwire_len hrel_x1
                      have hd_fm := FinalRows.context_matching_read_final D X (trPublic pubPA) wire H mpub parsed
                        (trPrepared p_pa) (mapArray trWideExact g1_pa) q i_src ctx
                      obtain ⟨c, hc⟩ := Messages.erased_entry D X mpub (codecModelBytes wire) parsed H 33 31 (by omega)
                      rw [Messages.early_bytes D X mpub (codecModelBytes wire) parsed H
                        (Messages.parsed_row_bounds _ _ hp) 31 (by omega) (by omega)] at hc
                      rw [Messages.take33_transcript40] at hd_fm
                      have he : (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes wire) parsed H 33))[31]? =
                          some (.payload ⟨rowBytes (Messages.storedView (codecModelBytes wire) parsed) 31,
                            Messages.parsed_row_bounds _ _ hp 31 (by omega) (by omega)⟩, c) := by
                        simp only [typedRows, List.getElem?_mapIdx, hc, Option.map_some, restore]; rfl
                      simp only [AspisR1.LiteralOpeningStages.readAt, he, Option.bind_some, AspisR1.LiteralTranscript.valid,
                        ne_eq, show ¬(31 : Nat) = 0 by decide, show ¬(31 : Nat) = 2 by decide,
                        show ¬(31 : Nat) = 30 by decide, show (31 : Nat) < 33 by decide,
                        not_false_eq_true, true_and, ite_true, AspisR1.LiteralTranscript.erase] at hd_fm
                      have em : codecModelBytes (trView v_pa).final_message = slice (codecModelBytes wire) 8007 2048 := by
                        rw [ev]; exact Parser.modelBytes_byteSlice wire 8007 2048
                      have hd' : AspisR1.OpeningRecordCodec.decode .final (framed (codecModelBytes (trView v_pa).final_message)) = some i_src.data.f := by
                        simpa only [rowBytes, Messages.storedView, show ¬(31 : Nat) < 27 by decide,
                          show ¬(31 : Nat) = 27 by decide, show ¬(31 : Nat) = 28 by decide,
                          show ¬(31 : Nat) = 29 by decide, show ¬(31 : Nat) = 30 by decide,
                          ite_false, ite_true, framed, Messages.le32_public, AspisR1.LengthFrameCodec.frame, em] using hd_fm
                      have henc : AspisR1.SelectedFieldSequenceCodec.encodeWide i_src.data.f = codecModelBytes (trView v_pa).final_message :=
                        opening_payload_bytes .final _ i_src.data.f hd'
                      have hdw : AspisR1.SelectedFieldSequenceCodec.decodeWide 64 (codecModelBytes (trView v_pa).final_message) = some i_src.data.f := by
                        rw [← henc]; exact AspisR1.SelectedFieldSequenceCodec.decodeWide_encode i_src.data.f
                      have hcells := ((AspisR1.SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mp hdw).2
                      intro j
                      have hj : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell (trView v_pa).final_message j.val)) =
                          some (i_src.data.f j) := by
                        simpa only [codecModelBytes, finalMessageCell, Slice.from_val, List.slice, Nat.add_sub_cancel_left,
                          List.map_take, List.map_drop] using hcells j
                      rw [hj]; exact Option.some_ne_none _
                    -- 3d. `geom_pa` model geometry
                    have hqRange : ∀ v ∈ p_pa.queries.val.slice (0#usize).val (22#usize).val, v.val < 262144 := by
                      intro v hv
                      have hslice : p_pa.queries.val.slice 0 22 = p_pa.queries.val := by
                        simp [List.slice, p_pa.queries.property]
                      have hv' : v ∈ p_pa.queries.val := by
                        simpa only [show (0#usize).val = 0 from rfl, show (22#usize).val = 22 from rfl, hslice] using hv
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
                      have hj22 : j < 22 := by simpa using hj
                      have hqv := hqVal ⟨j, hj22⟩
                      have hgv : p_pa.queries.val[j]'hj = p_pa.queries.val.getD j 0#u32 := by
                        simp [List.getD, List.getElem?_eq_getElem hj]
                      rw [hgv, show p_pa.queries = (trPrepared p_pa).queries from rfl, hqv]
                      exact (q ⟨j, hj22⟩).isLt
                    obtain ⟨geom_m, hgeom_m, hgeom_start, _hgl_inv, hgl_lz, hgeom_all⟩ :=
                      geometry_for_range_model p_pa.queries 0#usize 22#usize (by decide) (by decide) hqRange
                    have hq_const : AspisX1.aspis_r1_cost_probe.compact.QUERIES = 22#usize := by
                      unfold AspisX1.aspis_r1_cost_probe.compact.QUERIES; rfl
                    rw [hq_const] at hgeom_x1
                    have hgeom_eq : trQueryGeometry geom_pa = geom_m :=
                      core.result.Result.Ok.inj (Result.ok_injective (hgeom_x1.symm.trans hgeom_m))
                    have hgs_pa : geom_pa.start = 0#usize := by
                      have h1 : (trQueryGeometry geom_pa).start = 0#usize := hgeom_eq ▸ hgeom_start
                      exact h1
                    have hgl_lz22 : geom_m.line_z.val.length = 22 := by
                      simpa only [show (22#usize : Usize).val = 22 from rfl,
                        show (0#usize : Usize).val = 0 from rfl] using hgl_lz
                    have hgl_pa : 22 ≤ geom_pa.line_z.val.length := by
                      have h1 : (trQueryGeometry geom_pa).line_z.val.length = 22 := by
                        rw [hgeom_eq]; exact hgl_lz22
                      have : geom_pa.line_z.val.length = 22 := h1
                      omega
                    have hgeom_linez : ∀ j : Fin 22,
                        PVQM31.CanonM31 (geom_pa.line_z.val[j.val]'(by have := j.isLt; omega)) ∧
                        AspisRefine.absM31 (geom_pa.line_z.val[j.val]'(by have := j.isLt; omega)) =
                          AspisRefine.modelGeometry (q j) ⟨4, by decide⟩ := by
                      intro j
                      have hj := j.isLt
                      let ju := mkUsize j.val (by omega)
                      have hju_val : ju.val = j.val := mkUsize_val j.val (by omega)
                      obtain ⟨_, u, hu_val, _, _, hc_lz, ha_lz⟩ := hgeom_all ju
                        ⟨by rw [hju_val]; simp, by rw [hju_val]; exact hj⟩
                      have hu_eq : u = q j := Fin.ext (hu_val.trans (by rw [hju_val]; exact hqVal j))
                      have hget : geom_pa.line_z.val[j.val]'(by omega) =
                          geom_m.line_z.val.getD (ju.val - (0#usize : Usize).val) AspisX1.aspis_core.field.M31.ZERO := by
                        have hlv : geom_pa.line_z.val = geom_m.line_z.val :=
                          congrArg (fun g => g.line_z.val) hgeom_eq
                        have h1 : geom_pa.line_z.val[j.val]'(by omega) = geom_m.line_z.val[j.val]'(by omega) := by
                          simp only [hlv]
                        rw [h1, hju_val, show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero,
                          List.getD, List.getElem?_eq_getElem (by omega : j.val < geom_m.line_z.val.length)]
                        rfl
                      rw [hget]
                      exact ⟨hc_lz, by rw [ha_lz, hu_eq]⟩
                    -- 4. Run Stage 24 vector refinements (`f`, `relation`, `query`)
                    obtain ⟨f_pa, hf_ok, hf_len, hf_c, hf_abs⟩ :=
                      pa_final_sumcheck_vectors_loop0_refines v_pa.final_message hfm_canon
                    obtain ⟨dw_pa, kp_pa, rel_pa, hdw_ok, hkp_ok, hrel_ok, hrel_len, hrel_c, hrel_abs⟩ :=
                      pa_final_sumcheck_vectors_loop1_refines p_pa i_src.data hvar_pa csem cz can.2.2 can.2.1 hwts
                    obtain ⟨a0_pa, bw0_pa, a1_pa, bw1_pa, s2_pa, ha0_ok, hbw0_ok, haccw_ok, hfin_ok, hs2_len, hs2_c, hs2_abs⟩ :=
                      pa_accumulate_weights_finish_refines hResPA hSmallPA p_pa geom_pa q hqVal hgs_pa hgl_pa hgeom_linez hp_canon.2.2.2.1
                    -- 5. Assemble `final_sumcheck_vectors HostSha256 pubPA compact ()`
                    have hscan_c : ProverAspis.verifier.candidate.canonical_scan compact = ok (.Ok ()) := by
                      rw [pa_canonical_scan_eq_of_front_eq compact wire hcompact_len hwire_ge hfront]; exact hscan_w
                    have hprep_c : ProverAspis.verifier.candidate.one_tx.prepare_packed
                        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA compact ()
                        ProverAspis.verifier.candidate.one_tx.Hook.NONE
                        (Array.repeat 29#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
                        ok (.Ok p_pa, g1_pa) := by
                      rw [pa_prepare_packed_eq_of_front_eq _ _ compact wire _ _ _ hcompact_len hwire_ge hfront]; exact hprep_w
                    have hopen_c : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) compact
                        { start := 10055#usize, «end» := 28359#usize } = ok openings := by
                      rw [slice_index_range_eq_of_front_eq compact wire hcompact_len hwire_ge hfront
                        10055#usize 28359#usize (by decide) (by decide) (by decide)]
                      exact hopen_w
                    have hrel_c_ok : ProverAspis.verifier.candidate.one_tx.relation_view compact = ok (.Ok v_pa) := by
                      rw [pa_relation_view_eq_of_front_eq compact wire hcompact_len hwire_ge hfront]; exact hrel_w
                    -- Build `query_pa` from `deref_mut` of `a1_pa.weights`
                    have hdm := alloc.vec.Vec.deref_mut a1_pa.weights
                    let query_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31 :=
                      (alloc.vec.Vec.deref_mut a1_pa.weights).2 s2_pa
                    have hdm1 : (alloc.vec.Vec.deref_mut a1_pa.weights).1 = alloc.vec.Vec.deref a1_pa.weights := by
                      apply Slice.ext
                      rw [alloc.vec.Vec.deref, Slice.from_val]
                      rfl
                    have hqpa_val : query_pa.val = s2_pa.val := rfl
                    have hvecs_ok : ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors
                        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 pubPA compact () =
                        ok (.Ok (p_pa, cl1_pa, sums_pa.rhs2, f_pa, rel_pa, query_pa)) := by
                      unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors
                      rw [hshape_c, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hscan_c, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hprep_c, bind_ok]
                      change Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok p_pa)) _ = _
                      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok p_pa) = ok (.Continue p_pa) from rfl, bind_ok]
                      change Aeneas.Std.bind (ProverAspis.verifier.QueryGeometry.for_range _ _ _) _ = _
                      rw [hgeom_w, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [pa_OFF_OPENINGS_val, bind_ok, pa_OFF_NODES_val, bind_ok, hopen_c, bind_ok]
                      rw [hfold_w, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hrel_c_ok, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hwe0, bind_ok, hfr0_w, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hwe1, bind_ok, hfr1_w, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hdw_ok, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hkp_ok, bind_ok, hf_ok, bind_ok, hrel_ok, bind_ok]
                      rw [ha0_ok, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [hbw0_ok, bind_ok]
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                      rw [haccw_ok, bind_ok]
                      simp only [Aeneas.Std.lift, bind_ok]
                      change Aeneas.Std.bind (bw1_pa.finish (alloc.vec.Vec.deref_mut a1_pa.weights).1)
                        (fun s2 => ok (core.result.Result.Ok (p_pa, cl1_pa, sums_pa.rhs2, f_pa, rel_pa,
                          (alloc.vec.Vec.deref_mut a1_pa.weights).2 s2))) = _
                      rw [hdm1, hfin_ok, bind_ok]
                    refine ⟨mpub, parsed, q, i_src, p_pa, cl1_pa, sums_pa.rhs2, f_pa, rel_pa, query_pa,
                      hpub, hp, hq, hi, hvecs_ok, hqList, hcl1_c, hrhs2_canon,
                      hf_len, hrel_len, by rw [hqpa_val, hs2_len], hf_c, hrel_c, by rw [hqpa_val]; exact hs2_c,
                      ?_, ?_, eclaim1_pa, erhs2_pa, ?_, ?_, ?_⟩
                    · -- `p_pa.state = bytesOf i_src.state32`
                      exact estate
                    · -- `absKQ p_pa.rho = rhoOf i_src.rho`
                      rw [absKQ_eq_absQM31_tr, show trQM31 p_pa.rho = (trPrepared p_pa).rho from rfl, er]
                    · -- `f_pa` pointwise
                      intro j
                      have h1 := hf_abs j
                      have h2 := hfm_cells j
                      rw [h1, show v_pa.final_message = (trView v_pa).final_message from rfl, h2]
                      simp [natVec, j.isLt]
                    · -- `rel_pa` pointwise
                      intro j
                      exact hrel_abs j
                    · -- `query_pa` pointwise
                      intro j
                      have h1 := hs2_abs j
                      have hdv : (alloc.vec.Vec.deref query_pa).val = s2_pa.val := by
                        rw [alloc.vec.Vec.deref, Slice.from_val]; exact hqpa_val
                      have hget : absQM31Slice (alloc.vec.Vec.deref query_pa) j.val =
                          absKQ (s2_pa.val[j.val]'(by omega)) := by
                        unfold absQM31Slice
                        simp only [hdv]
                        exact dif_pos (by omega)
                      rw [hget]
                      exact h1

/-! ## 3. 6-Round Stage-D Certificate Equality (`cert_eq_of_stageD_rounds`) -/

private theorem roundPoly_congr_lt (m : Nat) (f1 f2 u1 u2 : Nat → EW)
    (hf : ∀ j < 2 * m, f1 j = f2 j) (hu : ∀ j < 2 * m, u1 j = u2 j) :
    roundPoly m f1 u1 = roundPoly m f2 u2 := by
  unfold roundPoly
  apply Finset.sum_congr rfl; intro j hj
  have hjm : j < m := Finset.mem_range.mp hj
  rw [hf (2 * j) (by omega), hf (2 * j + 1) (by omega),
    hu (2 * j) (by omega), hu (2 * j + 1) (by omega)]

/-- `HonestFinalRowsW5.roundsFrom cs f u` depends only on `f` and `u` at indices `< 2 ^ cs.length`. -/
theorem roundsFrom_congr_lt (cs : List KQ) (f1 f2 u1 u2 : Nat → EW)
    (hf : ∀ j < 2 ^ cs.length, f1 j = f2 j) (hu : ∀ j < 2 ^ cs.length, u1 j = u2 j) :
    roundsFrom cs f1 u1 = roundsFrom cs f2 u2 := by
  induction cs generalizing f1 f2 u1 u2 with
  | nil => rfl
  | cons c rest ih =>
    have hpow : 2 ^ (c :: rest).length = 2 * 2 ^ rest.length := by
      simp [Nat.pow_succ, Nat.mul_comm]
    unfold roundsFrom
    have hrp := roundPoly_congr_lt (2 ^ rest.length) f1 f2 u1 u2
      (fun j hj => hf j (by omega)) (fun j hj => hu j (by omega))
    rw [hrp]
    congr 1
    apply ih
    · intro j hj
      unfold AspisFuture.StageD.fold
      rw [hf (2 * j) (by omega), hf (2 * j + 1) (by omega)]
    · intro j hj
      unfold AspisFuture.StageD.fold
      rw [hu (2 * j) (by omega), hu (2 * j + 1) (by omega)]

private theorem cert_chunk_map_codecByte (rounds : List (KQ × EW × EW)) (hR : rounds.length = 6)
    (cert : alloc.vec.Vec U8)
    (hcert_eq : cert.val.map AspisRefine.codecByte = HonestCertificate.certificate (roundsCertPairs rounds hR))
    (b : Fin 6) (s4 : Slice U8) (hs4 : s4.val = (cert.val.drop (64 * b.val)).take 64) :
    s4.val.map AspisRefine.codecByte =
      AspisR33.claimsPayload (roundsCertPairs rounds hR b).1 (roundsCertPairs rounds hR b).2 := by
  rw [hs4, List.map_take, List.map_drop, hcert_eq]
  have hch := HonestStoredSlices.ofFn_chunk (HonestCertificate.payload (roundsCertPairs rounds hR)) 64
    (fun j => AspisR33.claimsPayload_length _ _) b []
  simpa only [List.append_nil, slice, HonestCertificate.certificate, HonestCertificate.payload, Nat.mul_comm] using hch

private theorem pa_scalar_k_agrees_duplex
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (s : State) (t t' : ProverAspis.transcript.Transcript Unit) (row : U8) (hrow : row.val < 96)
    (payload : Slice U8) (q : ProverAspis.aspis_core.field.QM31)
    (ht : t.state = AspisRefine.bytesOf s)
    (hsk : ProverAspis.transcript.Transcript.scalar_k
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 t row payload = ok (q, t')) :
    absKQ q = R0P.SemSource.qm31Sample (finalRoundDuplex H s row payload).1 ∧
    t'.state = AspisRefine.bytesOf (finalRoundDuplex H s row payload).2 := by
  have hl := transcript_scalar_k_lift ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
    (AspisRefine.dig H) () () hd t rfl row payload (q, t') hsk
  obtain ⟨hx1, _, _⟩ := hl
  have htr_t : trTranscript () t = ⟨AspisRefine.bytesOf s, ()⟩ := by
    cases t; simp only [trTranscript] at ht ⊢; subst ht; rfl
  rw [htr_t] at hx1
  obtain ⟨qx, hqx, _, eqx⟩ := final_round_scalar_refines H s row hrow payload
  have hpair := Result.ok_injective (hx1.symm.trans hqx)
  have hq_eq : trQM31 q = qx := congrArg Prod.fst hpair
  have ht'_eq : trTranscript () t' = ⟨AspisRefine.bytesOf (finalRoundDuplex H s row payload).2, ()⟩ :=
    congrArg Prod.snd hpair
  refine ⟨by rw [absKQ_eq_absQM31_tr, hq_eq, eqx], ?_⟩
  have hst := congrArg AspisX1.aspis_r1_cost_probe.transcript.Transcript.state ht'_eq
  exact hst

/-- **Stage-D 6-Round Certificate Equality (`cert_eq_of_stageD_rounds`)**:
Given the emitted `one_tx.pack` Stage-D outputs `(cert, cb, lambda, t1, cs, ts, rounds, hR)` and
matching G32 causal transcript challenges/states `(lam_g32, cs_g32, st_g32)` + `pairs`, proves
exact byte-for-byte equality `cert.val.map codecByte = HonestCertificate.certificate pairs`! -/
theorem cert_eq_of_stageD_rounds
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (s32 : State)
    (p_state : Array U8 32#usize) (hs32 : p_state = AspisRefine.bytesOf s32)
    (F : Nat → EW) (U : KQ → Nat → EW)
    (f_pa rel_pa : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact)
    (query_pa : alloc.vec.Vec ProverAspis.aspis_core.field.QM31)
    (hf_eq : ∀ j : Fin 64, absWideVec f_pa j.val = F j.val)
    (hu_eq : ∀ (lam : KQ) (j : Fin 64),
      absWideSlice (alloc.vec.Vec.deref rel_pa) j.val +
        AspisR1.LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j.val * lam) = U lam j.val)
    (cert : alloc.vec.Vec U8)
    (cb : Array U8 64#usize)
    (lambda : ProverAspis.aspis_core.field.QM31)
    (t1 : ProverAspis.transcript.Transcript Unit)
    (cs : Fin 6 → ProverAspis.aspis_core.field.QM31)
    (ts : Fin 7 → ProverAspis.transcript.Transcript Unit)
    (rounds : List (KQ × EW × EW)) (hR : rounds.length = 6)
    (hsk33 : ProverAspis.transcript.Transcript.scalar_k
      ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      { state := p_state, hash := () } 33#u8 (Array.to_slice cb) = ok (lambda, t1))
    (hts0 : ts 0 = t1)
    (hsk_all : ∀ i : Fin 6, ∃ s4 : Slice U8,
      s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
      ProverAspis.transcript.Transcript.scalar_k
        ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (ts i.castSucc)
        (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
        ok (cs i, ts i.succ))
    (hrounds_eq : rounds = roundsFrom (List.ofFn (fun i : Fin 6 => absKQ (cs i)))
      (absWideVec f_pa)
      (fun j => absWideSlice (alloc.vec.Vec.deref rel_pa) j +
        AspisR1.LiteralOpeningView.eK (absQM31Slice (alloc.vec.Vec.deref query_pa) j * absKQ lambda)))
    (hcert_eq : cert.val.map AspisRefine.codecByte = HonestCertificate.certificate (roundsCertPairs rounds hR))
    (lam_g32 : KQ) (cs_g32 : Fin 6 → KQ) (st_g32 : Fin 7 → State)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (hrow33 : lam_g32 = R0P.SemSource.qm31Sample (finalRoundDuplex H s32 33#u8 (Array.to_slice cb)).1 ∧
      st_g32 0 = (finalRoundDuplex H s32 33#u8 (Array.to_slice cb)).2)
    (hrow_b : ∀ (b : Fin 6) (s4 : Slice U8),
      s4.val.map AspisRefine.codecByte = AspisR33.claimsPayload (pairs b).1 (pairs b).2 →
      cs_g32 b = R0P.SemSource.qm31Sample (finalRoundDuplex H (st_g32 b.castSucc)
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).1 ∧
      st_g32 b.succ = (finalRoundDuplex H (st_g32 b.castSucc)
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega)) s4).2)
    (hpairs_g32 : ∀ b : Fin 6,
      pairs b = (((roundsFrom (List.ofFn cs_g32) F (U lam_g32))[b.val]?).map Prod.snd).getD (0, 0)) :
    cert.val.map AspisRefine.codecByte = HonestCertificate.certificate pairs := by
  -- 1. Row 33: `absKQ lambda = lam_g32` and `(ts 0).state = bytesOf (st_g32 0)`
  obtain ⟨hlam_eq, ht1_st⟩ := pa_scalar_k_agrees_duplex H hd s32 { state := p_state, hash := () } t1
    33#u8 (by decide) (Array.to_slice cb) lambda hs32 hsk33
  have hlam : absKQ lambda = lam_g32 := hlam_eq.trans hrow33.1.symm
  have hst0 : (ts 0).state = AspisRefine.bytesOf (st_g32 0) := by
    rw [hts0, ht1_st, hrow33.2]
  -- 2. Rewrite `rounds` to `roundsFrom (List.ofFn (fun i => absKQ (cs i))) F (U lam_g32)`
  have hrounds_FU : rounds = roundsFrom (List.ofFn (fun i : Fin 6 => absKQ (cs i))) F (U lam_g32) := by
    rw [hrounds_eq]
    apply roundsFrom_congr_lt
    · intro j hj
      have hj64 : j < 64 := by simpa using hj
      exact hf_eq ⟨j, hj64⟩
    · intro j hj
      have hj64 : j < 64 := by simpa using hj
      rw [hlam]; exact hu_eq lam_g32 ⟨j, hj64⟩
  -- 3. 6-round induction on `k ≤ 6`: challenges `< k` and states `≤ k` match!
  have hind : ∀ k ≤ 6,
      (∀ j : Fin 6, j.val < k → absKQ (cs j) = cs_g32 j) ∧
      (∀ j : Fin 7, j.val ≤ k → (ts j).state = AspisRefine.bytesOf (st_g32 j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j hj => by omega, fun j hj => ?_⟩
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0; exact hst0
    | succ k ih =>
      intro hk6
      obtain ⟨ihc, ihs⟩ := ih (by omega)
      let b : Fin 6 := ⟨k, by omega⟩
      have htake : (List.ofFn (fun i : Fin 6 => absKQ (cs i))).take k = (List.ofFn cs_g32).take k := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hjk : j < k := by simp at hj1; omega
        simp only [List.getElem_take, List.getElem_ofFn]
        exact ihc ⟨j, by omega⟩ hjk
      have hpair_eq : roundsCertPairs rounds hR b = pairs b := by
        have hpt := roundsFrom_pair_take (List.ofFn (fun i : Fin 6 => absKQ (cs i)))
          (List.ofFn cs_g32) (by simp) k htake F (U lam_g32)
        have hb_len : k < rounds.length := by omega
        have h1 : (rounds[k]'hb_len).2 = ((rounds[k]?).map Prod.snd).getD (0, 0) := by
          rw [List.getElem?_eq_getElem hb_len]; rfl
        have h2 : roundsCertPairs rounds hR b = (rounds[k]'hb_len).2 := rfl
        rw [h2, h1, hrounds_FU, hpt, hpairs_g32 b]
      obtain ⟨s4, hs4_val, hsk_b⟩ := hsk_all b
      have hs4_bytes : s4.val.map AspisRefine.codecByte = AspisR33.claimsPayload (pairs b).1 (pairs b).2 := by
        rw [← hpair_eq]
        exact cert_chunk_map_codecByte rounds hR cert hcert_eq b s4 hs4_val
      have hst_b : (ts b.castSucc).state = AspisRefine.bytesOf (st_g32 b.castSucc) :=
        ihs b.castSucc (by change k ≤ k; exact le_refl _)
      obtain ⟨hcs_b, hts_b1⟩ := pa_scalar_k_agrees_duplex H hd (st_g32 b.castSucc) (ts b.castSucc) (ts b.succ)
        (U8.ofNatCore (34 + b.val) (by change 34 + b.val < 2 ^ 8; omega))
        (by change (34 + b.val) < 96; omega) s4 (cs b) hst_b hsk_b
      obtain ⟨hgb_c, hgb_s⟩ := hrow_b b s4 hs4_bytes
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hlt : j.val < k
        · exact ihc j hlt
        · have hjb : j = b := Fin.ext (by change j.val = k; omega)
          subst hjb; exact hcs_b.trans hgb_c.symm
      · by_cases hle : j.val ≤ k
        · exact ihs j hle
        · have hjb : j = b.succ := Fin.ext (by change j.val = k + 1; omega)
          subst hjb; rw [hts_b1, hgb_s]
  -- 4. Conclude `roundsCertPairs rounds hR = pairs`
  have hall_c := (hind 6 (le_refl _)).1
  have hcs_list : List.ofFn (fun i : Fin 6 => absKQ (cs i)) = List.ofFn cs_g32 := by
    apply congrArg List.ofFn; funext i; exact hall_c i i.isLt
  have hpairs_eq : roundsCertPairs rounds hR = pairs := by
    funext b
    have hb_len : b.val < rounds.length := by omega
    have h1 : roundsCertPairs rounds hR b = ((rounds[b.val]?).map Prod.snd).getD (0, 0) := by
      rw [List.getElem?_eq_getElem hb_len]; rfl
    rw [h1, hrounds_FU, hcs_list, hpairs_g32 b]
  rw [hcert_eq, hpairs_eq]

#print axioms pa_canonical_scan_eq_of_front_eq
#print axioms pa_prepare_packed_eq_of_front_eq
#print axioms pa_relation_view_eq_of_front_eq
#print axioms pa_final_sumcheck_vectors_of_model_accepts
#print axioms cert_eq_of_stageD_rounds

end CpAlign
end
