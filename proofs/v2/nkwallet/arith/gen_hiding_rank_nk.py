#!/usr/bin/env python3
"""Generate HidingRankProverNK.lean: refines AspisV2ProverPin8.f5w24_rank.ranks_joint_g
(na = 215#i32, 809 inactive rows, V2Model.NK.Rank.blocksNK) and hiding_rank_f5 onto
V2Model.NK.Rank.{jointMatrixNK, blocksNK, fourNK}."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
ELIM_SRC = ROOT / "prover-refine5" / "HidingElimRefine.lean"
LOOP6_SRC = ROOT / "prover-refine5" / "HidingRankLoop6.lean"
REFINE_SRC = ROOT / "prover-refine5" / "HidingRankRefine.lean"
OUT = Path(__file__).resolve().parent / "HidingRankProverNK.lean"

HEADER = """import nkwallet.arith.PointWeightsProverNK
import HidingRankRefine

/-!
# V2-PIN-8 Joint Hiding-Rank Guard Refinement (`HidingRankProverNK`)

Refines `AspisV2ProverPin8.f5w24_rank.ranks_joint_g` (`massert (na = 215#i32)`,
`massert (ns = 280#i32)`, `809` inactive rows via `PointWeightsF5W24.raw`) and
`AspisV2ProverPin8.f5w24_rank.hiding_rank_f5` onto `V2Model.NK.Rank.{W_NK,
dualWeight_NK, dual_NK, L_NK, jointMatrixNK, blocksNK}` (`2362`-spare, `280`-selected,
`430`-active partition).

All unchanged inner loops (`ranks_joint_g_loop1`, `loop3..7`, `push_batch_f`,
`push_batch_g`, `push_indiv`, `fold_f_to_g_dual`, `eliminate_groups_flat_f5`,
`hiding_rank_f5`) are transported from `AspisV2ProverPin8` to `AspisV2Prover` via
`V2.NKWallet.Arith.ProverLeaf`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK3.Concrete V2.ZK3.StrictRank
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Convert `V2.ZK3.Concrete.Points` to `V2.ZK5.Concrete.Points` (identical fields). -/
def toPoints5 (p : V2.ZK3.Concrete.Points) : V2.ZK5.Concrete.Points :=
  { x := p.x, t := p.t, kappa := p.kappa, alpha := p.alpha, beta := p.beta, g := p.g, node := p.node }

/-- Projection onto the `1,618 = 2 × 809` inactive helper coordinates of `BlocksNK`. -/
def helpersNK : (Fin 2362 → F) →ₗ[F] (Fin 1618 → F) :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.val, by omega⟩

/-- Spare `D`-only subspace of `BlocksNK` (`744` unselected columns of `D`). -/
def spareDNK (B : V2Model.NK.Rank.BlocksNK F) : Submodule F (Fin 600 → F) :=
  LinearMap.range (B.spare.domRestrict (LinearMap.ker helpersNK))

/-- Full `D` subspace (`744` spare + `280` selected columns of `D`). -/
def allDNK (B : V2Model.NK.Rank.BlocksNK F) : Submodule F (Fin 600 → F) :=
  spareDNK B ⊔ LinearMap.range B.selected

/-- Exact four-rank strictness predicate on `BlocksNK` (matching `hiding_rank_f5`). -/
def fourNK (B : V2Model.NK.Rank.BlocksNK F) : Prop :=
  Module.finrank F (allDNK B) = Module.finrank F (spareDNK B) + 1 ∧
  Module.finrank F (LinearMap.range B.whole) = Module.finrank F (LinearMap.range B.random)

private theorem bind_ok' {α β : Type} (x : α) (f : α → Result β) :
    (do let a ← Result.ok x; f a) = f x := bind_ok x f

private theorem let_triple_eq {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem let_pair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem array_to_slice_mut_val {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice_mut a).1.val = a.val := by
  simp [Array.to_slice_mut]

private theorem array_to_slice_mut_back_val {α : Type} {n : Usize} (a : Array α n) (sl : Slice α)
    (h : sl.val.length = n.val) :
    ((Array.to_slice_mut a).2 sl).val = sl.val := by
  simp [Array.to_slice_mut, Array.from_slice, h]

private theorem zk5_selected_eq_zk3 (j : ℕ) :
    V2.ZK5.Concrete.selected j = V2.ZK3.Concrete.selected j := rfl

private theorem zk5_column_eq_zk3 (keep : ℕ → Bool) (k : ℕ) :
    V2.ZK5.Concrete.column keep k = V2.ZK3.Concrete.column keep k := rfl

private theorem zk5_maskCol_eq_zk3 (k : Fin 280) :
    V2.ZK5.Concrete.maskCol k = V2.ZK3.Concrete.maskCol k := rfl

private theorem zk5_line_eq_zk3 (x : M) (i k : ℕ) :
    V2.ZK5.Concrete.line x i k = V2.ZK3.Concrete.line x i k := rfl

private theorem zk5_leaf_eq_zk3 (p : V2.ZK3.Concrete.Points) (r j : ℕ) :
    V2.ZK5.Concrete.leaf (toPoints5 p) r j = V2.ZK3.Concrete.leaf p r j := rfl

private theorem zk5_coord_eq_zk3 (h : quadratic F ≠ 0) (x : G) (i : ℕ) :
    V2.ZK5.Concrete.coord h x i = V2.ZK3.Concrete.coord h x i := rfl

private theorem toPoints5_alpha (p : V2.ZK3.Concrete.Points) : (toPoints5 p).alpha = p.alpha := rfl
private theorem toPoints5_beta (p : V2.ZK3.Concrete.Points) : (toPoints5 p).beta = p.beta := rfl
private theorem toPoints5_g (p : V2.ZK3.Concrete.Points) : (toPoints5 p).g = p.g := rfl
private theorem toPoints5_node (p : V2.ZK3.Concrete.Points) : (toPoints5 p).node = p.node := rfl

private theorem W_NK_ge8 (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr : ¬ r < 8) :
    W_NK (toPoints5 p) r j = algebraMap M F (V2.ZK3.Concrete.leaf p (r - 8) j) := by
  unfold W_NK
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte, hr, zk5_leaf_eq_zk3]

private theorem L_NK_lt64 (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr : r < 64) :
    L_NK (toPoints5 p) r j = V2.ZK3.Concrete.L p r j := by
  unfold L_NK V2.ZK3.Concrete.L; simp [hr, toPoints5]

private theorem L_NK_mid (p : V2.ZK3.Concrete.Points) (r j : ℕ) (hr1 : ¬ r < 64) (hr2 : r < 148) :
    L_NK (toPoints5 p) r j = V2.ZK3.Concrete.L p r j := by
  unfold L_NK V2.ZK3.Concrete.L; simp [hr1, hr2, toPoints5, zk5_line_eq_zk3]
"""


def transform_col_classes(text: str) -> str:
    s = text.index("theorem concrete_joint_col_classes (p : Points) :")
    e = text.index("#print axioms coord_absG_eq")
    chunk = text[s:e].strip()
    chunk = chunk.replace("theorem concrete_joint_col_classes (p : Points) :",
                          "theorem concrete_joint_col_classes_nk (p : V2.ZK3.Concrete.Points) :")
    chunk = chunk.replace("V2.ZK3.StrictRank.spareD (blocks p)", "spareDNK (blocksNK (toPoints5 p))")
    chunk = chunk.replace("V2.ZK3.StrictRank.allD (blocks p)", "allDNK (blocksNK (toPoints5 p))")
    chunk = chunk.replace("V2.ZK3.StrictRank.allD", "allDNK")
    chunk = chunk.replace("V2.ZK3.StrictRank.helpers", "helpersNK")
    chunk = chunk.replace("V2.ZK3.Blocks.random", "V2Model.NK.Rank.BlocksNK.random")
    chunk = chunk.replace("V2.ZK3.Blocks.whole", "V2Model.NK.Rank.BlocksNK.whole")
    chunk = chunk.replace("blocks p", "blocksNK (toPoints5 p)")
    chunk = chunk.replace("jointMatrix p", "jointMatrixNK (toPoints5 p)")
    chunk = chunk.replace("restrictCols p", "restrictColsNK (toPoints5 p)")
    chunk = chunk.replace("spareCol", "spareColNK")
    chunk = chunk.replace("activeCol", "activeColNK")
    chunk = chunk.replace("concrete_inactive_count_active", "V2Model.NK.Rank.activeCountNK")
    chunk = chunk.replace("V2.ZK3.Concrete.unselected", "V2.ZK5.Concrete.unselected")
    chunk = chunk.replace("V2.ZK3.Concrete.selected", "V2.ZK5.Concrete.selected")
    chunk = chunk.replace("maskCol", "V2.ZK5.Concrete.maskCol")
    chunk = chunk.replace("maskIndex", "V2.ZK5.Concrete.maskIndex")
    chunk = chunk.replace("unfold column;", "unfold V2.ZK5.Concrete.column;")
    chunk = chunk.replace("column ", "V2.ZK5.Concrete.column ")
    chunk = re.sub(r"\binactive\b", "inactiveBoolNK", chunk)
    chunk = chunk.replace("1622", "1618")
    chunk = chunk.replace("2366", "2362")
    chunk = chunk.replace("811", "809")
    chunk = chunk.replace("213", "215")
    chunk = chunk.replace("concrete_selected_count", "by decide")
    return chunk


def transform_loop6(text: str) -> str:
    s = text.index("theorem ranks_joint_g_loop6_refines")
    e = text.index("\nend\n", s)
    chunk = text[s:e].strip()
    chunk = chunk.replace("theorem ranks_joint_g_loop6_refines (p : Points)",
                          "theorem ranks_joint_g_loop6_nk_refines (p : V2.ZK3.Concrete.Points)")
    chunk = chunk.replace("dualWeight p", "dualWeight_NK (toPoints5 p)")
    chunk = chunk.replace("dual p", "dual_NK (toPoints5 p)")
    chunk = chunk.replace("jointMatrix p", "jointMatrixNK (toPoints5 p)")
    chunk = re.sub(r"\bL p\b", "L_NK (toPoints5 p)", chunk)
    chunk = chunk.replace("f5w24_rank.", "AspisV2Prover.f5w24_rank.")
    chunk = chunk.replace("weights.PERM", "AspisV2Prover.weights.PERM")
    chunk = re.sub(r"\bjointMatrix\b", "jointMatrixNK", chunk)
    chunk = chunk.replace("unfold L\n", "unfold L_NK\n")
    chunk = chunk.replace("unfold L;", "unfold L_NK;")
    chunk = chunk.replace("dsimp only [L]", "dsimp only [L_NK]")
    chunk = chunk.replace("simp only [L,", "simp only [L_NK,")
    chunk = chunk.replace("dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]",
                          "dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]")
    chunk = chunk.replace("unfold L_NK; simp only [", "unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta, ")
    chunk = chunk.replace("unfold L_NK\n", "unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta]\n")
    chunk = chunk.replace("unfold L_NK;", "unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta];")
    return chunk


def transform_refine(text: str) -> str:
    s = text.index("theorem ranks_joint_g_refines")
    e = text.index("#print axioms ranks_joint_g_refines")
    chunk = text[s:e].strip()
    chunk = chunk.replace("theorem ranks_joint_g_refines",
                          "theorem ranks_joint_g_nk_refines")
    chunk = chunk.replace("theorem hiding_rank_f5_refines",
                          "theorem hiding_rank_f5_nk_refines")
    # Single-pass replacement of prover function prefixes
    chunk = re.sub(
        r"\bf5w24_weights\.PointWeightsF5W24\.raw\b",
        "AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw",
        chunk,
    )
    chunk = re.sub(
        r"\b(?<!AspisV2ProverPin8\.)f5w24_weights\.",
        "AspisV2Prover.f5w24_weights.",
        chunk,
    )
    chunk = re.sub(r"\bf5w24_format\.QUERIES\b", "AspisV2Prover.f5w24_format.QUERIES", chunk)
    chunk = re.sub(r"\baspis_core\.r0\.domain\.FibreIndex\b", "AspisV2Prover.aspis_core.r0.domain.FibreIndex", chunk)
    chunk = re.sub(r"\baspis_core\.r0\.Error\.Insts\.CoreFmtDebug\b", "AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug", chunk)
    chunk = re.sub(r"\bfibre_index_new_ok\b", "V2.ProverRefine4.fibre_index_new_ok", chunk)

    pin8_set = {
        "ranks_joint_g_loop0.body",
        "ranks_joint_g_loop0",
        "ranks_joint_g_loop2_loop0.body",
        "ranks_joint_g_loop2_loop0",
        "ranks_joint_g_loop2.body",
        "ranks_joint_g_loop2",
        "ranks_joint_g",
        "hiding_rank_f5",
    }
    def repl_rank(m: re.Match) -> str:
        tail = m.group(1)
        if tail in pin8_set:
            return "AspisV2ProverPin8.f5w24_rank." + tail
        return "AspisV2Prover.f5w24_rank." + tail
    chunk = re.sub(r"\bf5w24_rank\.([A-Za-z0-9_.]+)", repl_rank, chunk)

    # Replace mathematical model objects with NK counterparts
    chunk = chunk.replace("V2.ZK3.StrictRank.spareD (blocks p)", "spareDNK (blocksNK (toPoints5 p))")
    chunk = chunk.replace("V2.ZK3.StrictRank.allD (blocks p)", "allDNK (blocksNK (toPoints5 p))")
    chunk = chunk.replace("V2.ZK3.StrictRank.four (blocks p)", "fourNK (blocksNK (toPoints5 p))")
    chunk = chunk.replace("V2.ZK3.StrictRank.four", "fourNK")
    chunk = chunk.replace("blocks p", "blocksNK (toPoints5 p)")
    chunk = chunk.replace("jointMatrix p", "jointMatrixNK (toPoints5 p)")
    chunk = chunk.replace("dualWeight p", "dualWeight_NK (toPoints5 p)")
    chunk = chunk.replace("dual p", "dual_NK (toPoints5 p)")
    chunk = re.sub(r"\bW p\b", "W_NK (toPoints5 p)", chunk)
    chunk = re.sub(r"\bL p\b", "L_NK (toPoints5 p)", chunk)
    chunk = re.sub(r"\binactive\b", "inactiveBoolNK", chunk)
    chunk = chunk.replace("concrete_inactive_count_active", "V2Model.NK.Rank.activeCountNK")
    chunk = chunk.replace("213#i32", "215#i32")
    chunk = chunk.replace("(213 : ℤ)", "(215 : ℤ)")
    chunk = chunk.replace("concrete_joint_col_classes p", "concrete_joint_col_classes_nk p")
    chunk = chunk.replace("ranks_joint_g_loop6_refines p", "ranks_joint_g_loop6_nk_refines p")
    chunk = chunk.replace("unfold L;", "unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta, toPoints5_node, zk5_line_eq_zk3];")
    chunk = chunk.replace("unfold L\n", "unfold L_NK; simp only [toPoints5_alpha, toPoints5_beta, toPoints5_node, zk5_line_eq_zk3]\n")
    chunk = chunk.replace("unfold W;", "unfold W_NK; simp only [zk5_leaf_eq_zk3];")
    chunk = chunk.replace("unfold W\n", "unfold W_NK; simp only [zk5_leaf_eq_zk3]\n")
    chunk = chunk.replace("unfold foldGVal dual", "unfold foldGVal dual_NK; simp only [toPoints5_alpha]")

    old_hw_raw = """    obtain ⟨q, hok, cq, aq⟩ := point_weights_raw_refines p.x zs w hw k j hk hj
    refine ⟨q, hok, cq, aq.trans (rawWeightF_eq_concrete_W p zs hzs k.val j.val hk hj)⟩"""
    new_hw_raw = """    obtain ⟨q, hok, cq, aq⟩ := point_weights_raw_nk_refines p.x zs w hw k j hk hj
    refine ⟨q, hok, cq, aq.trans (rawWeightFNK_eq_W_NK (toPoints5 p) zs hzs k.val j.val hk hj)⟩"""
    assert old_hw_raw in chunk, "missing hw_raw block"
    chunk = chunk.replace(old_hw_raw, new_hw_raw)

    chunk = chunk.replace("unfold W; simp only [↓reduceIte]", "unfold W_NK; simp only [↓reduceIte]")

    old_disj = """          have hin : inactiveBoolNK j.val = true := by
            have := concrete_selected_disjoint_active j.val hjlt hse; simpa using this"""
    new_disj = """          have hin : inactiveBoolNK j.val = true :=
            V2Model.NK.Rank.selected_inactiveNK ⟨j.val, hjlt⟩ hse"""
    assert old_disj in chunk, "missing disj block"
    chunk = chunk.replace(old_disj, new_disj)

    chunk = chunk.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop0.body; "
        "simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_f5w24_rank_selected]"
    )
    chunk = chunk.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body; dsimp only;",
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body; simp only [eq_f5w24_rank_ranks_joint_g_push_indiv];"
    )
    chunk = chunk.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body\n",
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop2.body; simp only [eq_f5w24_rank_ranks_joint_g_push_indiv]\n"
    )
    chunk = chunk.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g\n",
        "unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g\n"
        "  simp only [eq_f5w24_format_QUERIES, eq_f5w24_rank_ranks_joint_g_loop1,\n"
        "    eq_f5w24_rank_ranks_joint_g_ROWS, eq_f5w24_rank_ranks_joint_g_NCOLS,\n"
        "    eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_decic_Decic_ZERO,\n"
        "    eq_f5w24_weights_powers_g, eq_f5w24_rank_ranks_joint_g_loop3,\n"
        "    eq_f5w24_rank_ranks_joint_g_loop4, eq_f5w24_rank_ranks_joint_g_loop5,\n"
        "    eq_f5w24_rank_fold_f_to_g_dual, eq_f5w24_rank_ranks_joint_g_loop6,\n"
        "    eq_f5w24_rank_ranks_joint_g_loop7, eq_f5w24_rank_eliminate_groups_flat_f5]\n"
    )
    chunk = chunk.replace(
        "  dsimp only [total_u] at hm0_ok\n  dsimp only\n",
        "  dsimp only [total_u] at hm0_ok\n"
    )
    chunk = chunk.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.hiding_rank_f5",
        "rw [eq_f5w24_rank_hiding_rank_f5]\n  unfold AspisV2Prover.f5w24_rank.hiding_rank_f5"
    )
    chunk = chunk.replace(
        "dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrix]",
        "dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrixNK]; try simp only [toPoints5_g, toPoints5_alpha, toPoints5_beta, zk5_coord_eq_zk3]"
    )
    chunk = chunk.replace("V2.ZK3.Concrete.W p", "W_NK (toPoints5 p)")
    return chunk


def main() -> None:
    elim_txt = ELIM_SRC.read_text()
    loop6_txt = LOOP6_SRC.read_text()
    refine_txt = REFINE_SRC.read_text()

    col_classes = transform_col_classes(elim_txt)
    loop6 = transform_loop6(loop6_txt)
    refine = transform_refine(refine_txt)

    footer = """
#print axioms concrete_joint_col_classes_nk
#print axioms ranks_joint_g_loop6_nk_refines
#print axioms ranks_joint_g_nk_refines
#print axioms hiding_rank_f5_nk_refines

end V2.NKWallet.Arith
"""
    OUT.write_text(HEADER + "\n" + col_classes + "\n\n" + loop6 + "\n\n" + refine + "\n" + footer)
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
