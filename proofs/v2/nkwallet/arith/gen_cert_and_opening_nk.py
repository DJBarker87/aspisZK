#!/usr/bin/env python3
"""Split OpeningProverNK into two fast, low-memory modules:
1. CertProverNK.lean: VerifierReplaySpecNK, build_certificate_and_hints_f5_nk_refines,
   append_paths_nk_refines (imports ONLY PointWeightsProverNK + WireAssemblyPart1).
2. OpeningProverNK.lean: ReplayAtNK, prove_opening_nk_refines (imports CertProverNK,
   CheckpointsNK, HidingRankProverNK, RankGuardsProverNK; does NOT import WireAssemblyRefine).

Rewrites each `ProverLeafNK` `eq_*` lemma at the exact head step right before `bind_ok`
(ZERO multi-lemma `rw` or `simp only` traversals over large nested `do`-blocks).
"""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
WA_SRC = ROOT / "prover-refine5" / "WireAssemblyRefine.lean"
OUT_CERT = Path(__file__).resolve().parent / "CertProverNK.lean"
OUT_OPEN = Path(__file__).resolve().parent / "OpeningProverNK.lean"

CERT_HEADER = """import nkwallet.arith.PointWeightsProverNK
import WireAssemblyPart1

/-!
# V2-PIN-8 Certificate and Path-Assembly Prover Refinement (`CertProverNK`)

Refines `AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5` (under
`VerifierReplaySpecNK` and `PointWeightsProverNK.point_weights_dual_raw_g_nk_refines`) and
`AspisV2ProverPin8.f5w24_prover.append_paths`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open V2.NKWallet.Arith.ProverLeaf
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace dualRawWeightGNK rawWeightFNK combinedWeightFNK inactiveBoolNK

/-- V2-PIN-8 verifier front-end replay specification on the assembled prefix with 900 zero bytes,
calling `AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof`. -/
structure VerifierReplaySpecNK {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hash : H) (prefix_with_nodes : Slice U8)
    (alpha_pt : Array Quintic 10#usize)
    (z_pts : Array QuinticCirclePoint 3#usize) (kappa rho : Quintic)
    (alpha_g : Array Decic 2#usize) (queries : Array U32 21#usize)
    (state_after35 : Block) (rel_claim query_claim : Decic) : Prop where
  from_proof_ok : ∀ (buf2 : alloc.vec.Vec U8),
    buf2.val = prefix_with_nodes.val ++ List.replicate 900 0#u8 →
    ∃ (val : AspisV2Prover.f5w24_verify.PreparedF5W24) (g1 : Array Decic 30#usize),
      AspisV2ProverPin8.f5w24_verify.PreparedF5W24.from_proof inst pub (alloc.vec.Vec.deref buf2) hash
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (core.result.Result.Ok val, g1) ∧
      val.queries = queries ∧ val.rho = rho ∧ val.alpha = alpha_g ∧
      val.point_alpha = alpha_pt ∧ val.z = z_pts ∧ val.kappa = kappa ∧
      val.state = state_after35 ∧ CanonG val.claim ∧
      ∀ (hints : alloc.vec.Vec U8),
        AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5 queries = Result.ok (core.result.Result.Ok hints) →
        ∃ (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5) (proj : AspisV2Prover.f5w24_one_tx.ProjectedF5)
          (merged : Array Decic 4#usize) (lhs1 rhs1 : Decic) (w : Array Quintic 21#usize)
          (openings : Slice U8) (r0_sl r1_sl : Slice U8) (c_mid : Decic),
          AspisV2Prover.f5w24_one_tx.checked_geometry_f5 queries (alloc.vec.Vec.deref hints) = Result.ok (core.result.Result.Ok geo) ∧
          (∃ hlz : geo.line_z.val.length = 21,
            (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt))) ∧
            (∀ i : Fin 21,
              absM31 (geo.line_z.val[i.val]'(by rw [hlz]; exact i.isLt)) =
                replayLineZ (queries.val[i.val]'(by rw [queries.property]; exact i.isLt)).val)) ∧
          AspisV2Prover.f5w24_weights.powers_f 21#usize rho = Result.ok w ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 32440 (usize_lt_pow_big _ (by decide)) } = Result.ok openings ∧
          AspisV2Prover.f5w24_one_tx.projected_f5 w geo = Result.ok (core.result.Result.Ok proj) ∧
          AspisV2Prover.f5w24_one_tx.joint_base_g openings g1 proj.circle = Result.ok (core.result.Result.Ok merged) ∧
          AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w (alloc.vec.Vec.deref proj.line)
            alpha_g merged = Result.ok (lhs1, rhs1, query_claim) ∧
          core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1 = Result.ok false ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 9880 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10120 (usize_lt_pow_big _ (by decide)) } = Result.ok r0_sl ∧
          AspisV2Prover.f5w24_one_tx.finish_relation_round_g r0_sl (alpha_g.val[0]'(by rw [alpha_g.property]; decide)) val.claim =
            Result.ok (core.result.Result.Ok c_mid) ∧
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2
            { start := UScalar.ofNatCore 10152 (usize_lt_pow_big _ (by decide)),
              «end» := UScalar.ofNatCore 10392 (usize_lt_pow_big _ (by decide)) } = Result.ok r1_sl ∧
          AspisV2Prover.f5w24_one_tx.finish_relation_round_g r1_sl (alpha_g.val[1]'(by rw [alpha_g.property]; decide)) c_mid =
            Result.ok (core.result.Result.Ok rel_claim)
"""

OPEN_HEADER = """import nkwallet.arith.CertProverNK
import nkwallet.arith.CheckpointsNK
import nkwallet.arith.HidingRankProverNK
import nkwallet.arith.RankGuardsProverNK

/-!
# V2-PIN-8 Opening Prover Refinement (`OpeningProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.prove_opening` under the V2-PIN-8 `809`-inactive-row
weights (`PointWeightsProverNK`), hiding-rank guard (`HidingRankProverNK`,
`fourNK (blocksNK (toPoints5 p))`), trace-rank guard (`RankGuardsProverNK`,
`freeColTraceRankNK` / `fullBalancedTraceRankNK`), and `CertProverNK` (`ReplayAtNK`).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ZK3.Honest.Trial
open V2.ZK3.Concrete (Points)
open V2.NKWallet.Arith.ProverLeaf
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace dualRawWeightGNK rawWeightFNK combinedWeightFNK inactiveBoolNK

private theorem magic_s2_header_eq_wire_headerBytes_nk :
    ProverRefine2.bytes MAGIC.val ++ [2] ++ List.replicate 7 0 =
      V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes AspisV2Prover.f5w24_format.MAGIC
  simp [ProverRefine2.bytes, ProverRefine2.byte, List.replicate]
  rfl
"""


def qualify_common(body: str) -> str:
    body = body.replace("VerifierReplaySpec ", "VerifierReplaySpecNK ")
    body = body.replace("SingleOracle ", "OraclePair ")
    body = body.replace("dualRawWeightG ", "dualRawWeightGNK ")
    body = body.replace("point_weights_dual_raw_g_refines", "point_weights_dual_raw_g_nk_refines")
    body = body.replace("inactive_sum_g_refines", "inactive_sum_g_nk_refines")
    body = body.replace("point_weights_materialize_refines", "point_weights_materialize_nk_refines")
    body = body.replace("ranks_joint_g_refines", "ranks_joint_g_nk_refines")
    body = body.replace("hiding_rank_f5_refines", "hiding_rank_f5_nk_refines")
    body = body.replace("trace_guard_w24_refines", "trace_guard_w24_nk_refines")
    body = body.replace("V2.ZK3.StrictRank.four (V2.ZK3.Concrete.blocks p)",
                        "fourNK (V2Model.NK.Rank.blocksNK (toPoints5 p))")
    body = body.replace("freeColTraceRank ", "freeColTraceRankNK ")
    body = body.replace("fullBalancedTraceRank ", "fullBalancedTraceRankNK ")
    body = body.replace("build_certificate_and_hints_f5_refines",
                        "build_certificate_and_hints_f5_nk_refines")
    body = body.replace("append_paths_refines", "append_paths_nk_refines")
    body = body.replace("def ReplayAt ", "def ReplayAtNK ")
    body = body.replace("theorem ReplayAt.at_call", "theorem ReplayAtNK.at_call")
    body = body.replace("unfold ReplayAt ", "unfold ReplayAtNK ")
    body = body.replace("[ReplayAt,", "[ReplayAtNK,")
    body = body.replace("ReplayAt ", "ReplayAtNK ")
    body = body.replace("prove_opening_refines", "prove_opening_nk_refines")
    body = body.replace("beforeReplay ", "AspisV2ProverPin8.beforeReplayNK ")
    body = body.replace("unfold beforeReplay", "unfold AspisV2ProverPin8.beforeReplayNK")

    pin8_one_tx = {
        "build_certificate_and_hints_f5",
        "build_certificate_and_hints_f5_loop1",
        "build_certificate_and_hints_f5_loop1.body",
        "build_certificate_and_hints_f5_loop1_loop0",
        "build_certificate_and_hints_f5_loop1_loop0.body",
    }
    pin8_prover = {
        "append_paths",
        "prove_opening",
        "inactive_sum_g",
    }
    pin8_rank = {
        "ranks_joint_g",
        "hiding_rank_f5",
        "trace_guard_w24",
    }
    pin8_weights = {
        "PointWeightsF5W24.dual_raw_g",
        "PointWeightsF5W24.materialize",
    }

    def repl_mod(mod: str, pin8_set: set[str]):
        def fn(m: re.Match) -> str:
            tail = m.group(1)
            if tail in pin8_set:
                return f"AspisV2ProverPin8.{mod}.{tail}"
            return f"AspisV2Prover.{mod}.{tail}"
        return fn

    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_one_tx\.([A-Za-z0-9_.]+)", repl_mod("f5w24_one_tx", pin8_one_tx), body)
    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_prover\.([A-Za-z0-9_.]+)", repl_mod("f5w24_prover", pin8_prover), body)
    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_rank\.([A-Za-z0-9_.]+)", repl_mod("f5w24_rank", pin8_rank), body)
    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_weights\.([A-Za-z0-9_.]+)", repl_mod("f5w24_weights", pin8_weights), body)
    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_verify\.", "AspisV2Prover.f5w24_verify.", body)
    body = re.sub(r"(?<![A-Za-z0-9_.])f5w24_format\.", "AspisV2Prover.f5w24_format.", body)
    body = re.sub(r"(?<![A-Za-z0-9_.])aspis_core\.", "AspisV2Prover.aspis_core.", body)
    body = re.sub(r"(?<![A-Za-z0-9_.])aspis_statement\.", "AspisV2Prover.aspis_statement.", body)
    body = re.sub(r"(?<![A-Za-z0-9_.])transport\.", "AspisV2Prover.transport.", body)
    body = re.sub(r"(?<![A-Za-z0-9_.])verifier\.", "AspisV2Prover.verifier.", body)
    return body


def must_replace(s: str, old: str, new: str, label: str) -> str:
    assert old in s, f"missing {label}"
    return s.replace(old, new, 1)


def main() -> None:
    txt = WA_SRC.read_text()
    s_cert = txt.index("theorem build_certificate_and_hints_f5_refines")
    s_split = txt.index("/-! ### 8. Headline `f5w24_prover.prove_opening` refinement")
    e_all = txt.index("#print axioms powers_f_refines")

    # ================================================================
    # 1. CertProverNK.lean
    # ================================================================
    cert_body = qualify_common(txt[s_cert:s_split].strip())

    # Inside loop1_loop0 succ branch: prove hbody separately so `loop`'s continuation lambda is NEVER unfolded or rewritten!
    cert_body = must_replace(
        cert_body,
        """          · unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
            unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only; rw [hd_ok, bind_ok, hgk, bind_ok, hd1_ok, bind_ok, ha1_ok, bind_ok, bind_ok]
            exact hrest""",
        """          · have hbody : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body alpha_g pw kp j { start := k, «end» := 8#usize } acc =
                Result.ok (ControlFlow.cont ({ start := k1, «end» := 8#usize }, acc1)) := by
              unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0.body
              rw [hnext, prod_bind_ok]; dsimp only
              rw [hd_ok, bind_ok, hgk, bind_ok, eq_aspis_core_field_decic_Decic_mul_f, hd1_ok, bind_ok, eq_aspis_core_field_decic_Decic_add, ha1_ok, bind_ok]
            unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1_loop0; rw [loop]; dsimp only
            rw [hbody, bind_ok]
            exact hrest""",
        "loop1_loop0 succ"
    )
    # Inside loop1 succ branch: prove hbody separately so `loop`'s continuation lambda is NEVER unfolded or rewritten!
    cert_body = must_replace(
        cert_body,
        """        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hv_ok, bind_ok, hp1, bind_ok, bind_ok]; exact hrest""",
        """        have hbody : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body alpha_g pw kp { start := j, «end» := 64#usize } acc =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 64#usize }, acc1)) := by
          unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [eq_aspis_core_field_decic_Decic_ZERO, hv_ok, bind_ok, hp1, bind_ok]
        unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest""",
        "loop1 succ"
    )
    # Inside build_certificate_and_hints_f5: step-by-step head rewrites!
    old_cert_tail = """    unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5
    rw [fmt_off_certificate, bind_ok, hne_len]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fmt_proof_bytes, bind_ok]
    dsimp only [buf0, pb] at hext_b1 hres_b2
    rw [hext_b1, bind_ok, hres_b2, bind_ok, hfp_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvq, hhints_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hgeo_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvr, hw21_ok, bind_ok, fmt_off_openings, bind_ok, fmt_off_nodes, bind_ok, hop_ok, bind_ok]
    rw [hproj_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hjb_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hva, hls_ok, prod_bind_ok]
    have hq_tail : ∀ (x y : Decic), x = rhs1 → y = query_claim →
        (let (rhs1, rhs2) := (x, y)
         do let b ← core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1
            if b = true then Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Query)
            else do
              let i5 ← OFF_ROUND0; let i6 ← OFF_FOLDED_ROOT
              let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i5, «end» := i6 }
              let d ← alpha_g.index_usize 0#usize
              let r5 ← AspisV2Prover.f5w24_one_tx.finish_relation_round_g s3 d val.claim
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 => do
                let i7 ← OFF_ROUND1; let i8 ← OFF_FINAL
                let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i7, «end» := i8 }
                let d1 ← alpha_g.index_usize 1#usize
                let r6 ← AspisV2Prover.f5w24_one_tx.finish_relation_round_g s4 d1 val5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val6 => do
                  let r7 ← AspisV2Prover.f5w24_weights.PointWeightsF5W24.new val.point_alpha val.z
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val7 => do
                    let kp ← AspisV2Prover.f5w24_weights.powers_f 8#usize val.kappa
                    let final_msg ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i8, «end» := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)) }
                    let f1_ ← AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } final_msg (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let relation1 ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g val7 kp (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let query ← alloc.vec.from_elem Quintic.Insts.CoreCloneClone Quintic.ZERO 64#usize
                    let query1 ← AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := QUERIES } geo w21 query
                    let t ← AspisV2Prover.f5w24_verify.TranscriptF5.resume inst hash val.state
                    let a ← AspisV2Prover.f5w24_one_tx.claims_bytes_g val6 rhs2
                    let s5 ← lift a.to_slice
                    let (lambda, t1) ← TranscriptF5.scalar_f inst t AspisV2Prover.f5w24_one_tx.ROW_CLAIMS s5 false
                    let u1_ ← AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } relation1 query1 lambda (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let i9 ← lift (U32.wrapping_shl 1#u32 30#u32)
                    let i10 ← CERTIFICATE_BYTES
                    let cert1_ ← AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst { start := 0#usize, «end» := 6#usize } f1_ t1 u1_ i9 (alloc.vec.Vec.with_capacity U8 i10)
                    let i11 ← OFF_GEOMETRY
                    let (s6_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)), «end» := i11 }
                    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6_ cert1_.deref
                    let (s9_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (index_mut_back s8) { start := i11 }
                    let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9_ hints.deref
                    Result.ok (core.result.Result.Ok (index_mut_back1 s11))
                  | core.ops.control_flow.ControlFlow.Break res_err =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
                | core.ops.control_flow.ControlFlow.Break res_err =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err) =
        Result.ok (core.result.Result.Ok buf4) := by
      rintro x y rfl rfl
      dsimp only
      rw [hne_ok, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [fmt_off_round0, bind_ok, fmt_off_folded_root, bind_ok, hr0_ok, bind_ok,
          arr_idx_w alpha_g 0#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr0_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [fmt_off_round1, bind_ok, fmt_off_final, bind_ok, hr1_ok, bind_ok,
          arr_idx_w alpha_g 1#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr1_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvpa, hvz, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvk, hkp_ok, bind_ok, hfm_sl_ok, bind_ok,
          hf1_ok, bind_ok, hrel1_ok, bind_ok, hfe_q, bind_ok, hqry1_ok, bind_ok,
          hvs, AspisV2Prover.f5w24_verify.TranscriptF5.resume, bind_ok, hcl_ok, bind_ok, bind_lift,
          hlam_ok, prod_bind_ok, hst_cl_eq, hu1_ok, bind_ok, bind_lift,
          fmt_certificate_bytes, bind_ok, hcert1_ok, bind_ok,
          fmt_off_geometry, bind_ok, hs6_ok, prod_bind_ok, hcp_c, bind_ok]
      dsimp only [buf3] at hs9_ok
      rw [hs9_ok, prod_bind_ok, hcp_h, bind_ok]
    exact hq_tail rhs1 query_claim rfl rfl"""

    new_cert_tail = """    unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5
    rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok, hne_len]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_f5w24_format_PROOF_BYTES, fmt_proof_bytes, bind_ok]
    dsimp only [buf0, pb] at hext_b1 hres_b2
    rw [hext_b1, bind_ok, hres_b2, bind_ok, eq_aspis_core_field_decic_Decic_ZERO, hfp_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvq, eq_f5w24_one_tx_compute_geometry_hints_f5, hhints_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_one_tx_checked_geometry_f5, hgeo_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hvr, eq_f5w24_weights_powers_f, hw21_ok, bind_ok, eq_f5w24_format_OFF_OPENINGS, fmt_off_openings, bind_ok,
        eq_f5w24_format_OFF_NODES, fmt_off_nodes, bind_ok, hop_ok, bind_ok]
    rw [eq_f5w24_one_tx_projected_f5, hproj_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_one_tx_joint_base_g, hjb_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hva, eq_f5w24_one_tx_line_sums_and_cubic_g, hls_ok, prod_bind_ok]
    have hq_tail : ∀ (x y : Decic), x = rhs1 → y = query_claim →
        (let (rhs1, rhs2) := (x, y)
         do let b ← core.cmp.PartialEq.ne.trait_default AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic lhs1 rhs1
            if b = true then Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Query)
            else do
              let i5 ← AspisV2ProverPin8.f5w24_format.OFF_ROUND0; let i6 ← AspisV2ProverPin8.f5w24_format.OFF_FOLDED_ROOT
              let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i5, «end» := i6 }
              let d ← alpha_g.index_usize 0#usize
              let r5 ← AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g s3 d val.claim
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 => do
                let i7 ← AspisV2ProverPin8.f5w24_format.OFF_ROUND1; let i8 ← AspisV2ProverPin8.f5w24_format.OFF_FINAL
                let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i7, «end» := i8 }
                let d1 ← alpha_g.index_usize 1#usize
                let r6 ← AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g s4 d1 val5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val6 => do
                  let r7 ← AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new val.point_alpha val.z
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val7 => do
                    let kp ← AspisV2Prover.f5w24_weights.powers_f 8#usize val.kappa
                    let final_msg ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := i8, «end» := UScalar.ofNatCore 12952 (usize_lt_pow_big _ (by decide)) }
                    let f1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0 { start := 0#usize, «end» := 64#usize } final_msg (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let relation1 ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop1 { start := 0#usize, «end» := 64#usize } alpha_g val7 kp (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let query ← alloc.vec.from_elem AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO 64#usize
                    let query1 ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2 { start := 0#usize, «end» := AspisV2ProverPin8.f5w24_format.QUERIES } geo w21 query
                    let t ← AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume inst hash val.state
                    let a ← AspisV2ProverPin8.f5w24_one_tx.claims_bytes_g val6 rhs2
                    let s5 ← lift a.to_slice
                    let (lambda, t1) ← AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f inst t AspisV2ProverPin8.f5w24_one_tx.ROW_CLAIMS s5 false
                    let u1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3 { start := 0#usize, «end» := 64#usize } relation1 query1 lambda (alloc.vec.Vec.with_capacity Decic 64#usize)
                    let i9 ← lift (U32.wrapping_shl 1#u32 30#u32)
                    let i10 ← AspisV2ProverPin8.f5w24_format.CERTIFICATE_BYTES
                    let cert1_ ← AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst { start := 0#usize, «end» := 6#usize } f1_ t1 u1_ i9 (alloc.vec.Vec.with_capacity U8 i10)
                    let i11 ← AspisV2ProverPin8.f5w24_format.OFF_GEOMETRY
                    let (s6_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf2 { start := UScalar.ofNatCore 64472 (usize_lt_pow_big _ (by decide)), «end» := i11 }
                    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6_ cert1_.deref
                    let (s9_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (index_mut_back s8) { start := i11 }
                    let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9_ hints.deref
                    Result.ok (core.result.Result.Ok (index_mut_back1 s11))
                  | core.ops.control_flow.ControlFlow.Break res_err =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
                | core.ops.control_flow.ControlFlow.Break res_err =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err
              | core.ops.control_flow.ControlFlow.Break res_err =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec U8) (core.convert.FromSame AspisV2Prover.verifier.Error) res_err) =
        Result.ok (core.result.Result.Ok buf4) := by
      rintro x y rfl rfl
      dsimp only
      rw [eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic, hne_ok, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eq_f5w24_format_OFF_ROUND0, fmt_off_round0, bind_ok, eq_f5w24_format_OFF_FOLDED_ROOT, fmt_off_folded_root, bind_ok, hr0_ok, bind_ok,
          arr_idx_w alpha_g 0#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [eq_f5w24_one_tx_finish_relation_round_g, hfr0_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [eq_f5w24_format_OFF_ROUND1, fmt_off_round1, bind_ok, eq_f5w24_format_OFF_FINAL, fmt_off_final, bind_ok, hr1_ok, bind_ok,
          arr_idx_w alpha_g 1#usize (by rw [alpha_g.property]; decide), bind_ok]
      simp only [UScalar.ofNatCore_val_eq]
      rw [hfr1_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvpa, hvz, eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
      rw [hvk, hkp_ok, bind_ok, hfm_sl_ok, bind_ok,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop0, hf1_ok, bind_ok, hrel1_ok, bind_ok,
          eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone, eq_aspis_core_field_quintic_Quintic_ZERO, hfe_q, bind_ok,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2, eq_f5w24_format_QUERIES, hqry1_ok, bind_ok,
          hvs, eq_f5w24_verify_TranscriptF5_resume, AspisV2Prover.f5w24_verify.TranscriptF5.resume, bind_ok,
          eq_f5w24_one_tx_claims_bytes_g, hcl_ok, bind_ok, bind_lift,
          eq_f5w24_verify_TranscriptF5_scalar_f, eq_f5w24_one_tx_ROW_CLAIMS, hlam_ok, prod_bind_ok, hst_cl_eq,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop3, hu1_ok, bind_ok, bind_lift,
          eq_f5w24_format_CERTIFICATE_BYTES, fmt_certificate_bytes, bind_ok,
          eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4, hcert1_ok, bind_ok,
          eq_f5w24_format_OFF_GEOMETRY, fmt_off_geometry, bind_ok, hs6_ok, prod_bind_ok, hcp_c, bind_ok]
      dsimp only [buf3] at hs9_ok
      rw [hs9_ok, prod_bind_ok, hcp_h, bind_ok]
    exact hq_tail rhs1 query_claim rfl rfl"""
    cert_body = must_replace(cert_body, old_cert_tail, new_cert_tail, "cert_tail")

    # Inside append_paths: step-by-step head rewrites!
    old_ap = """    unfold AspisV2ProverPin8.f5w24_prover.append_paths
    rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
    rw [hmp0_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hmp1_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hmp2_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [hsl0, bind_ok, hs0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl1, bind_ok, hs1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl2, bind_ok, hs2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hcert_ok, bind_ok, hbr_ok, bind_ok]"""
    new_ap = """    unfold AspisV2ProverPin8.f5w24_prover.append_paths
    rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp0_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp1_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
        eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
        hmp2_ok, bind_ok]; dsimp only; rw [hdrop, bind_ok]
    rw [eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
        hsl0, bind_ok, hs0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl1, bind_ok, hs1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hsl2, bind_ok, hs2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hcert_ok, bind_ok, hbr_ok, bind_ok]"""
    cert_body = must_replace(cert_body, old_ap, new_ap, "append_paths")

    cert_footer = """
#print axioms build_certificate_and_hints_f5_nk_refines
#print axioms append_paths_nk_refines

end V2.NKWallet.Arith
"""
    OUT_CERT.write_text(CERT_HEADER + "\n" + cert_body + "\n" + cert_footer)
    print(f"Wrote {OUT_CERT} ({OUT_CERT.stat().st_size} bytes)")

    # ================================================================
    # 2. OpeningProverNK.lean
    # ================================================================
    open_raw = txt[s_split:e_all].strip()
    m_start = open_raw.index("/-- Exact 16-byte wire header matching")
    m_end = open_raw.index("/-- Replay is required only when")
    open_raw = open_raw[:m_start] + open_raw[m_end:]

    open_body = qualify_common(open_raw)
    open_body = open_body.replace("magic_s2_header_eq_wire_headerBytes",
                                  "magic_s2_header_eq_wire_headerBytes_nk")

    old_hwt = """    have hwt_dual : ∀ j : Fin 1024,
        algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[j.val]'(by rw [vec_deref_val_w, hwt_l]; exact j.isLt))) =
          V2.ZK3.Concrete.dualWeight p j.val := fun j => by
      simpa only [vec_deref_val_w] using (by
        rw [hwt_v j, combinedWeightF, map_sum]
        unfold V2.ZK3.Concrete.dualWeight
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun k _ => by
          rw [map_mul, map_pow, rawWeightF_eq_concrete_W p zsf hzsf_param k.val j.val k.isLt j.isLt,
              mul_comm, map_mul, map_pow]))"""
    new_hwt = """    have hwt_dual : ∀ j : Fin 1024,
        algebraMap F G (absF ((alloc.vec.Vec.deref weights).val[j.val]'(by rw [vec_deref_val_w, hwt_l]; exact j.isLt))) =
          V2Model.NK.Rank.dualWeight_NK (toPoints5 p) j.val := fun j => by
      simpa only [vec_deref_val_w] using (by
        rw [hwt_v j.val (by rw [hwt_l]; exact j.isLt), combinedWeightFNK, map_sum]
        unfold V2Model.NK.Rank.dualWeight_NK
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun k _ => by
          have hpx : alphaf = (toPoints5 p).x := rfl
          have hpk : absF kappa = (toPoints5 p).kappa := rfl
          rw [map_mul, map_pow, hpx, hpk, rawWeightFNK_eq_W_NK (toPoints5 p) zsf hzsf_param k.val j.val k.isLt j.isLt,
              mul_comm, map_mul, map_pow]))"""
    open_body = must_replace(open_body, old_hwt, new_hwt, "hwt_dual")

    # Step-by-step head rewrites inside hprefix_to_cf2 (and matching Pin8 tail in hprefix_to_cf2)!
    old_hpref_rhs = """          let _ ← TranscriptF5.scalar_f inst t5 35#u8 s25 false
          let s26 := alloc.vec.Vec.deref weights
          let d12 ← Array.index_usize gp 27#usize
          let d13 ← Array.index_usize gp 28#usize
          let d14 ← Array.index_usize gp 29#usize
          let s27 ← lift (Array.to_slice val2)
          let ranks ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g pw s26 (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s27
          let b ← AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 ranks d12 d13
          if b then
            let s28 ← lift (Array.to_slice val2)
            let r3 ← AspisV2ProverPin8.f5w24_rank.trace_guard_w24 pw s28 3#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ← OFF_CERTIFICATE
              let pref := alloc.vec.Vec.with_capacity U8 i3
              let s29 ← lift (Array.to_slice MAGIC)
              let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
              let i4 ← AspisV2Prover.transport.Variant.tag AspisV2Prover.transport.Variant.S2
              let pref2 ← alloc.vec.Vec.push pref1 i4
              let a := Array.repeat 7#usize 0#u8
              let s30 ← lift (Array.to_slice a)
              let pref3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref2 s30
              let s31 := alloc.vec.Vec.deref sem_bytes
              let pref4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref3 s31
              let s32 := alloc.vec.Vec.deref ob3
              let pref5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref4 s32
              let s33 ← lift (Array.to_slice inact_b)
              let pref6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref5 s33
              let s34 := alloc.vec.Vec.deref c0_b
              let pref7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref6 s34
              let s35 ← lift (Array.to_slice folded_root)
              let pref8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref7 s35
              let s36 := alloc.vec.Vec.deref c1_b
              let pref9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref8 s36
              let s37 := alloc.vec.Vec.deref fm_b
              let pref10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref9 s37
              let s38 := alloc.vec.Vec.deref q1
              let (r4, pref11) ← AspisV2Prover.f5w24_prover.append_openings inst hash pref10 val2 base_coeffs h1_coeffs h2_coeffs d_coeffs s38 c1_salt_seed c2_salt_seed folded_salt_seed"""

    new_hpref_rhs = """          let _ ← TranscriptF5.scalar_f inst t5 35#u8 s25 false
          let s26 := alloc.vec.Vec.deref weights
          let d12 ← Array.index_usize gp 27#usize
          let d13 ← Array.index_usize gp 28#usize
          let d14 ← Array.index_usize gp 29#usize
          let s27 ← lift (Array.to_slice val2)
          let ranks ← AspisV2ProverPin8.f5w24_rank.ranks_joint_g pw s26 (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s27
          let b ← AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 ranks d12 d13
          if b then
            let s28 ← lift (Array.to_slice val2)
            let r3 ← AspisV2ProverPin8.f5w24_rank.trace_guard_w24 pw s28 3#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ← AspisV2ProverPin8.f5w24_format.OFF_CERTIFICATE
              let pref := alloc.vec.Vec.with_capacity U8 i3
              let s29 ← lift (Array.to_slice AspisV2ProverPin8.f5w24_format.MAGIC)
              let pref1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref s29
              let i4 ← AspisV2ProverPin8.transport.Variant.tag AspisV2Prover.transport.Variant.S2
              let pref2 ← alloc.vec.Vec.push pref1 i4
              let a := Array.repeat 7#usize 0#u8
              let s30 ← lift (Array.to_slice a)
              let pref3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref2 s30
              let s31 := alloc.vec.Vec.deref sem_bytes
              let pref4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref3 s31
              let s32 := alloc.vec.Vec.deref ob3
              let pref5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref4 s32
              let s33 ← lift (Array.to_slice inact_b)
              let pref6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref5 s33
              let s34 := alloc.vec.Vec.deref c0_b
              let pref7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref6 s34
              let s35 ← lift (Array.to_slice folded_root)
              let pref8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref7 s35
              let s36 := alloc.vec.Vec.deref c1_b
              let pref9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref8 s36
              let s37 := alloc.vec.Vec.deref fm_b
              let pref10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pref9 s37
              let s38 := alloc.vec.Vec.deref q1
              let (r4, pref11) ← AspisV2ProverPin8.f5w24_prover.append_openings inst hash pref10 val2 base_coeffs h1_coeffs h2_coeffs d_coeffs s38 c1_salt_seed c2_salt_seed folded_salt_seed"""
    open_body = must_replace(open_body, old_hpref_rhs, new_hpref_rhs, "hpref_rhs")

    old_hpref_pf = """    unfold AspisV2ProverPin8.f5w24_prover.prove_opening
    rw [hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok, fmt_ood_endpoints_bytes, bind_ok,
        bind_lift, hv0_ok, bind_ok]
    dsimp only [ob0] at hob1_ext
    simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
    rw [ht0, bind_ok]; dsimp only [t0] at hgp_ok
    rw [hgp_ok, prod_bind_ok, hq_ok, bind_ok]
    dsimp only [z_arr] at hpw_ok
    rw [hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hinact_ok, bind_ok, hinact_b_ok, bind_ok]
    dsimp only [t1] at hkap_ok
    rw [hkap_ok, prod_bind_ok, hwt_ok, bind_ok, hc0_ok, bind_ok,
        arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c0_6] at hc0_b_ok; rw [hc0_b_ok, bind_ok]
    dsimp only [t2] at ha0_ok; rw [ha0_ok, prod_bind_ok]
    rw [hq1_ok, bind_ok, hw1_ok, bind_ok, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hfr_ok, bind_ok,
        hdrop, bind_ok, hc1_ok, bind_ok, hdrop, bind_ok,
        arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
    dsimp only [p33_0] at hp33_1_ext
    rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
    dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
    rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
    dsimp only [t4] at hq_scan_ok; rw [hq_scan_ok, prod_bind_ok]"""

    new_hpref_pf = """    unfold AspisV2ProverPin8.f5w24_prover.prove_opening
    rw [eq_f5w24_prover_eval_at_ood, hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok,
        eq_f5w24_format_OOD_ENDPOINTS_BYTES, fmt_ood_endpoints_bytes, bind_ok,
        bind_lift, eq_f5w24_prover_encode_f_slice, hv0_ok, bind_ok]
    dsimp only [ob0] at hob1_ext
    simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
    rw [eq_f5w24_verify_TranscriptF5_new, ht0, bind_ok]; dsimp only [t0] at hgp_ok
    rw [eq_f5w24_verify_TranscriptF5_sample_affine_g, hgp_ok, prod_bind_ok,
        eq_f5w24_prover_combine, hq_ok, bind_ok]
    dsimp only [z_arr] at hpw_ok
    rw [eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [hinact_ok, bind_ok, eq_aspis_core_field_decic_Decic_to_le_bytes, hinact_b_ok, bind_ok]
    dsimp only [t1] at hkap_ok
    rw [eq_f5w24_verify_TranscriptF5_scalar_f, hkap_ok, prod_bind_ok, hwt_ok, bind_ok,
        eq_f5w24_prover_round_poly_gf, hc0_ok, bind_ok,
        arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
        arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c0_6] at hc0_b_ok; rw [eq_f5w24_prover_encode_g_slice, hc0_b_ok, bind_ok]
    dsimp only [t2] at ha0_ok; rw [eq_f5w24_verify_TranscriptF5_scalar_g, ha0_ok, prod_bind_ok]
    rw [eq_f5w24_rank_fold_g, hq1_ok, bind_ok, eq_f5w24_rank_fold_f_to_g_dual, hw1_ok, bind_ok,
        eq_f5w24_prover_commit_folded_g, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
    rw [eq_f5w24_prover_PrunedArityTree_root, hfr_ok, bind_ok,
        hdrop, bind_ok, eq_f5w24_prover_round_poly_gg, hc1_ok, bind_ok, hdrop, bind_ok,
        arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
        arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
    simp only [UScalar.ofNatCore_val_eq]
    dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
    dsimp only [p33_0] at hp33_1_ext
    rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
    dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
    rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
    dsimp only [t4] at hq_scan_ok; rw [eq_f5w24_verify_TranscriptF5_queries, hq_scan_ok, prod_bind_ok]"""
    open_body = must_replace(open_body, old_hpref_pf, new_hpref_pf, "hpref_pf")

    # Step-by-step head rewrites inside hbefore_replay AND final Branch 2b proof!
    old_hbr_pf = """          unfold AspisV2ProverPin8.beforeReplayNK
          rw [hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok, fmt_ood_endpoints_bytes, bind_ok,
              bind_lift, hv0_ok, bind_ok]
          dsimp only [ob0] at hob1_ext
          simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
          rw [ht0, bind_ok]; dsimp only [t0] at hgp_ok
          rw [hgp_ok, prod_bind_ok, hq_ok, bind_ok]
          dsimp only [z_arr] at hpw_ok
          rw [hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only; rw [hinact_ok, bind_ok, hinact_b_ok, bind_ok]
          dsimp only [t1] at hkap_ok
          rw [hkap_ok, prod_bind_ok, hwt_ok, bind_ok, hc0_ok, bind_ok,
              arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c0_6] at hc0_b_ok; rw [hc0_b_ok, bind_ok]
          dsimp only [t2] at ha0_ok; rw [ha0_ok, prod_bind_ok]
          rw [hq1_ok, bind_ok, hw1_ok, bind_ok, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hfr_ok, bind_ok,
              hdrop, bind_ok, hc1_ok, bind_ok, hdrop, bind_ok,
              arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
          dsimp only [p33_0] at hp33_1_ext
          rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
          dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
          rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
          dsimp only [t4] at hq_scan_ok; rw [hq_scan_ok, prod_bind_ok]
          rw [hqr, hbr_ok, bind_ok]; dsimp only; rw [hrho_ok, bind_ok,
              arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
          rw [decide_eq_true hh, ite_eq_left rfl, htg_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [fmt_off_certificate, bind_ok]
          dsimp only [pref0] at hp1_e
          rw [hp1_e, bind_ok, htag2, bind_ok, hp2_p, bind_ok, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, hp6_e, bind_ok, hp7_e, bind_ok,
              hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold beforeCert
          rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]"""

    new_hbr_pf = """          unfold AspisV2ProverPin8.beforeReplayNK
          rw [eq_f5w24_prover_eval_at_ood, hep0_ok, bind_ok, hep1_ok, bind_ok, hep2_ok, bind_ok,
              eq_f5w24_format_OOD_ENDPOINTS_BYTES, fmt_ood_endpoints_bytes, bind_ok,
              bind_lift, eq_f5w24_prover_encode_f_slice, hv0_ok, bind_ok]
          dsimp only [ob0] at hob1_ext
          simp only [hob1_ext, bind_ok, bind_lift, hv1_ok, hob2_ext, hv2_ok, hob3_ext]
          rw [eq_f5w24_verify_TranscriptF5_new, ht0, bind_ok]; dsimp only [t0] at hgp_ok
          rw [eq_f5w24_verify_TranscriptF5_sample_affine_g, hgp_ok, prod_bind_ok,
              eq_f5w24_prover_combine, hq_ok, bind_ok]
          dsimp only [z_arr] at hpw_ok
          rw [eq_f5w24_weights_PointWeightsF5W24_new, hpw_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hinact_ok, bind_ok, eq_aspis_core_field_decic_Decic_to_le_bytes, hinact_b_ok, bind_ok]
          dsimp only [t1] at hkap_ok
          rw [eq_f5w24_verify_TranscriptF5_scalar_f, hkap_ok, prod_bind_ok, hwt_ok, bind_ok,
              eq_f5w24_prover_round_poly_gf, hc0_ok, bind_ok,
              arr_idx_w c0 0#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 1#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 2#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 3#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 5#usize (by rw [c0.property]; decide), bind_ok,
              arr_idx_w c0 6#usize (by rw [c0.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c0_6] at hc0_b_ok; rw [eq_f5w24_prover_encode_g_slice, hc0_b_ok, bind_ok]
          dsimp only [t2] at ha0_ok; rw [eq_f5w24_verify_TranscriptF5_scalar_g, ha0_ok, prod_bind_ok]
          rw [eq_f5w24_rank_fold_g, hq1_ok, bind_ok, eq_f5w24_rank_fold_f_to_g_dual, hw1_ok, bind_ok,
              eq_f5w24_prover_commit_folded_g, hft_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_root, hfr_ok, bind_ok,
              hdrop, bind_ok, eq_f5w24_prover_round_poly_gg, hc1_ok, bind_ok, hdrop, bind_ok,
              arr_idx_w c1 0#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 1#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 2#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 3#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 5#usize (by rw [c1.property]; decide), bind_ok,
              arr_idx_w c1 6#usize (by rw [c1.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [c1_6] at hc1_b_ok; rw [hc1_b_ok, bind_ok]
          dsimp only [p33_0] at hp33_1_ext
          rw [hp33_1_ext, bind_ok, hp33_2_ext, bind_ok]
          dsimp only [t3] at ha1_ok; rw [ha1_ok, prod_bind_ok]
          rw [hfm_ok, bind_ok, hfm_b_ok, bind_ok]
          dsimp only [t4] at hq_scan_ok; rw [eq_f5w24_verify_TranscriptF5_queries, hq_scan_ok, prod_bind_ok]
          rw [hqr, hbr_ok, bind_ok]; dsimp only; rw [hrho_ok, bind_ok,
              arr_idx_w gp 27#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 28#usize (by rw [gp.property]; decide), bind_ok,
              arr_idx_w gp 29#usize (by rw [gp.property]; decide), bind_ok]
          simp only [UScalar.ofNatCore_val_eq]
          dsimp only [g_ext, a_pair] at hrk_ok; rw [hrk_ok, bind_ok, hhide_ok, bind_ok]
          rw [decide_eq_true hh, ite_eq_left rfl, htg_ok, bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok]
          dsimp only [pref0] at hp1_e
          rw [eq_f5w24_format_MAGIC, hp1_e, bind_ok, eq_transport_Variant_tag, htag2, bind_ok, hp2_p, bind_ok, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, hp6_e, bind_ok, hp7_e, bind_ok,
              hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              eq_f5w24_prover_append_openings, hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold AspisV2ProverPin8.beforeCertNK
          rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]"""
    open_body = must_replace(open_body, old_hbr_pf, new_hbr_pf, "hbefore_replay")

    old_b2b = """          rw [fmt_off_certificate, bind_ok, bind_lift]
          dsimp only [pref0] at hp1_e
          rw [hp1_e, bind_ok, htag2, bind_ok, hp2_p, bind_ok, bind_lift, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, bind_lift, hp6_e, bind_ok, hp7_e, bind_ok,
              bind_lift, hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold AspisV2ProverPin8.f5w24_prover.append_paths
          rw [hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only"""

    new_b2b = """          rw [eq_f5w24_format_OFF_CERTIFICATE, fmt_off_certificate, bind_ok, bind_lift]
          dsimp only [pref0] at hp1_e
          rw [eq_f5w24_format_MAGIC, hp1_e, bind_ok, eq_transport_Variant_tag, htag2, bind_ok, hp2_p, bind_ok, bind_lift, hp3_e, bind_ok,
              hp4_e, bind_ok, hp5_e, bind_ok, bind_lift, hp6_e, bind_ok, hp7_e, bind_ok,
              bind_lift, hp8_e, bind_ok, hp9_e, bind_ok, hp10_e, bind_ok,
              eq_f5w24_prover_append_openings, hap_op_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          unfold AspisV2ProverPin8.f5w24_prover.append_paths
          rw [eq_f5w24_prover_distinct_sorted, hc_idx_ok, bind_ok, hf_idx_ok, bind_ok]; dsimp only
          rw [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp0_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp1_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok,
              eq_f5w24_prover_PrunedArityTree_multiproof_recomputed,
              eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error,
              hmp2_ok, bind_ok]; dsimp only
          rw [hdrop, bind_ok, eq_f5w24_format_SLOT_NODES, eq_f5w24_prover_append_paths_append_slot,
              hsl0, bind_ok, hps0_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl1, bind_ok, hps1_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only
          rw [hsl2, bind_ok, hps2_ok, prod_bind_ok, hbr_ok, bind_ok]; dsimp only"""
    open_body = must_replace(open_body, old_b2b, new_b2b, "branch_2b")

    # Also copy the 4 tiny private helpers from WireAssemblyRefine
    s_priv = txt.index("private theorem siblings_length_bound_347")
    e_priv = txt.index("theorem append_paths_refines")
    priv_helpers = qualify_common(txt[s_priv:e_priv].strip())
    if "/-- **Headline `append_paths`" in priv_helpers:
        i1 = priv_helpers.index("/-- **Headline `append_paths`")
        i2 = priv_helpers.index("private theorem list_eq_fullMerkleRow")
        priv_helpers = priv_helpers[:i1] + priv_helpers[i2:]

    open_footer = """
#print axioms prove_opening_nk_refines

end V2.NKWallet.Arith
"""
    OUT_OPEN.write_text(OPEN_HEADER + "\n" + priv_helpers + "\n\n" + open_body + "\n" + open_footer)
    print(f"Wrote {OUT_OPEN} ({OUT_OPEN.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
