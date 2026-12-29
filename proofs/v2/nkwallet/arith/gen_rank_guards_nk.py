#!/usr/bin/env python3
"""Generate RankGuardsProverNK.lean: refines AspisV2ProverPin8.f5w24_rank.trace_guard_w24
onto freeColTraceRankNK, fullBalancedTraceRankNK, and freeMapNK (809 inactive rows,
ACTIVE_ROW_MASKS_24 from AspisV2ProverPin8)."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
RG_SRC = ROOT / "prover-refine5" / "RankGuardsRefine.lean"
OUT = Path(__file__).resolve().parent / "RankGuardsProverNK.lean"

HEADER = """import nkwallet.arith.PointWeightsProverNK
import nkwallet.arith.ArithNoiseNK
import RankGuardsRefine

/-!
# V2-PIN-8 Trace-Guard Refinement (`RankGuardsProverNK`)

Refines `AspisV2ProverPin8.f5w24_rank.trace_guard_w24` onto the V2-PIN-8 balanced
trace-rank predicates `freeColTraceRankNK` and `fullBalancedTraceRankNK` (using
`V2Model.NK.Rank.inactiveBoolNK` and `V2.NKWallet.Arith.freeMapNK`).

All unchanged inner loops (`trace_guard_w24_loop0_loop0_loop0`, `loop1`, `loop2_loop0`,
`loop3`, `m31_rank_subset`, `basis_m31`, `phi_inverse`) are transported from
`AspisV2ProverPin8` to `AspisV2Prover` via `V2.NKWallet.Arith.ProverLeaf`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK3.Concrete
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

attribute [local irreducible] V2.ZK3.Concrete.freeMap

/-- Single free-draw basis vector balanced at row `1023` over the `809` NKSPLIT inactive rows. -/
def dirNK (x : V2.ZK3.Concrete.Free) : V2.Sound.IOP.Witness M :=
  V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) -
    if inactiveBoolNK (V2.ZK3.Concrete.coeff x).val then
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024)
    else 0

private theorem swapDigits_1023_rg :
    V2.Sound.IOP.Payment.swapDigits (1023 : Fin 1024) = (1023 : Fin 1024) := by
  decide

private theorem swapDigits_invol_rg (r : Fin 1024) :
    V2.Sound.IOP.Payment.swapDigits (V2.Sound.IOP.Payment.swapDigits r) = r := by
  exact (show ∀ x : Fin 1024, V2.Sound.IOP.Payment.swapDigits (V2.Sound.IOP.Payment.swapDigits x) = x by decide) r

private theorem rowOrder_eq_number_symm_swapDigits (r : Fin 1024) :
    V2.Sound.IOP.Payment.rowOrder r =
      V2.Sound.IOP.Payment.number.symm (V2.Sound.IOP.Payment.swapDigits r) := by
  simp [V2.Sound.IOP.Payment.rowOrder, V2.Sound.IOP.Payment.perm]

private theorem isActiveMask24NK_eq_not_inactiveNK (j : ℕ) (hj : j < 1024) :
    isActiveMask24NK (V2.ZK3.Concrete.row j) = !inactiveBoolNK j := by
  have h1 := inactivePhysNK_eq_not_active (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩)
  have h2 : inactivePhysNK (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩) = inactiveBoolNK j := by
    unfold inactivePhysNK; rw [swapDigits_invol_rg]
  have h3 : (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩).val = V2.ZK3.Concrete.row j :=
    (V2.ProverRefine3.tauRowNat_eq_swapDigits ⟨j, hj⟩).symm.trans (tauRowNat_eq_row j hj)
  rw [h2, h3] at h1
  cases hin : inactiveBoolNK j <;> cases ha : isActiveMask24NK (V2.ZK3.Concrete.row j) <;>
    simp_all

private theorem free_row_lt1023 (x : V2.ZK3.Concrete.Free) :
    (finProdFinEquiv x.1).val < 1023 := by
  have hne : (finProdFinEquiv x.1).val ≠ 1023 := by
    intro h1023
    have h63 : x.1 = (⟨63, by decide⟩, ⟨15, by decide⟩) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      simpa [finProdFinEquiv] using h1023
    have hw0 : V2.ZK3.Concrete.width x.1.1.val x.1.2.val = 0 := by rw [h63]; decide
    have hlt := x.2.isLt; omega
  have := (finProdFinEquiv x.1).isLt; omega

private theorem coeff_eq_swapDigits (x : V2.ZK3.Concrete.Free) :
    V2.ZK3.Concrete.coeff x = V2.Sound.IOP.Payment.swapDigits (finProdFinEquiv x.1) := rfl

private theorem rebalNK_dir (x : V2.ZK3.Concrete.Free) :
    rebalNK (V2.ZK3.Concrete.dir x) = dirNK x := by
  funext c j
  let r0 : Fin 1023 := ⟨(finProdFinEquiv x.1).val, free_row_lt1023 x⟩
  have hr0_eq : r0.castSucc = finProdFinEquiv x.1 := Fin.ext rfl
  have hunit_at : ∀ (k r : Fin 1024),
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) k c (V2.Sound.IOP.Payment.rowOrder r) =
        if c = V2.ZK3.Concrete.col x ∧ V2.Sound.IOP.Payment.swapDigits r = k then 1 else 0 := by
    intro k r
    unfold V2.ZK3.Concrete.unit
    rw [rowOrder_eq_number_symm_swapDigits]
    by_cases hc : c = V2.ZK3.Concrete.col x
    · subst hc
      simp only [true_and, ↓reduceIte, Equiv.apply_eq_iff_eq]
      by_cases hk : V2.Sound.IOP.Payment.swapDigits r = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · simp [hc, Ne.symm hc]
  have hlast_zero : ∀ (r : Fin 1023),
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024) c (V2.Sound.IOP.Payment.rowOrder r.castSucc) = 0 := by
    intro r
    rw [hunit_at]
    have hne : V2.Sound.IOP.Payment.swapDigits r.castSucc ≠ (1023 : Fin 1024) := by
      intro h
      have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
      rw [swapDigits_invol_rg, swapDigits_1023_rg] at h1
      have hval : r.castSucc.val = (1023 : Fin 1024).val := congrArg Fin.val h1
      have h1023v : (1023 : Fin 1024).val = 1023 := rfl
      have hrlt := r.isLt
      simp only [Fin.val_castSucc, h1023v] at hval; omega
    simp [hne]
  have hdir_lt : ∀ (r : Fin 1023),
      V2.ZK3.Concrete.dir x c (V2.Sound.IOP.Payment.rowOrder r.castSucc) =
        V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) c (V2.Sound.IOP.Payment.rowOrder r.castSucc) := by
    intro r
    unfold V2.ZK3.Concrete.dir
    simp only [Pi.sub_apply]
    split_ifs <;> simp [hlast_zero r]
  let rj := V2.Sound.IOP.Payment.rowOrder.symm j
  have hj_eq : j = V2.Sound.IOP.Payment.rowOrder rj := (Equiv.apply_symm_apply _ _).symm
  rw [hj_eq]
  unfold rebalNK
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  by_cases hlt : rj.val < 1023
  · rw [ite_eq_left hlt]
    let rj' : Fin 1023 := ⟨rj.val, hlt⟩
    have hrj_eq : rj = rj'.castSucc := Fin.ext rfl
    rw [hrj_eq, hdir_lt rj']
    unfold dirNK
    simp only [Pi.sub_apply]
    split_ifs <;> simp [hlast_zero rj']
  · rw [ite_eq_right hlt]
    have hrj_last : rj = (1023 : Fin 1024) := Fin.ext (by
      have := rj.isLt; change rj.val = 1023; omega)
    rw [hrj_last]
    have hsum : (∑ i : Fin 1023, if inactivePhysNK i.castSucc then V2.ZK3.Concrete.dir x c (V2.Sound.IOP.Payment.rowOrder i.castSucc) else 0) =
        if c = V2.ZK3.Concrete.col x ∧ inactivePhysNK r0.castSucc then 1 else 0 := by
      rw [Finset.sum_eq_single r0]
      · rw [hdir_lt r0, hunit_at, hr0_eq, coeff_eq_swapDigits]
        by_cases hc : c = V2.ZK3.Concrete.col x <;> by_cases hi : inactivePhysNK (finProdFinEquiv x.1) <;> simp [hc, hi]
      · intro i _ hne
        rw [hdir_lt i, hunit_at, coeff_eq_swapDigits]
        have hneq : V2.Sound.IOP.Payment.swapDigits i.castSucc ≠ V2.Sound.IOP.Payment.swapDigits (finProdFinEquiv x.1) := by
          intro h
          apply hne; apply Fin.ext
          have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
          rw [swapDigits_invol_rg, swapDigits_invol_rg] at h1
          have hval : i.castSucc.val = (finProdFinEquiv x.1).val := congrArg Fin.val h1
          exact hval
        simp [hneq]
      · intro h; exact (h (Finset.mem_univ r0)).elim
    rw [hsum]
    have hin_eq : inactivePhysNK r0.castSucc = inactiveBoolNK (V2.ZK3.Concrete.coeff x).val := by
      rw [hr0_eq, coeff_eq_swapDigits]; rfl
    rw [hin_eq]
    unfold dirNK
    simp only [Pi.sub_apply]
    have hcoeff_ne : V2.Sound.IOP.Payment.swapDigits (1023 : Fin 1024) ≠ V2.ZK3.Concrete.coeff x := by
      rw [swapDigits_1023_rg, coeff_eq_swapDigits]
      intro h
      have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
      rw [swapDigits_1023_rg, swapDigits_invol_rg] at h1
      have hval : (1023 : Fin 1024).val = (finProdFinEquiv x.1).val := congrArg Fin.val h1
      have h1023v : (1023 : Fin 1024).val = 1023 := rfl
      have hltx := free_row_lt1023 x
      omega
    have h0_first : V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) c (V2.Sound.IOP.Payment.rowOrder (1023 : Fin 1024)) = 0 := by
      rw [hunit_at]; simp [hcoeff_ne]
    have h1_last : V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024) c (V2.Sound.IOP.Payment.rowOrder (1023 : Fin 1024)) =
        if c = V2.ZK3.Concrete.col x then 1 else 0 := by
      rw [hunit_at, swapDigits_1023_rg]; simp
    rw [h0_first]
    by_cases hi : inactiveBoolNK (V2.ZK3.Concrete.coeff x).val = true
    · simp only [hi, ite_true, and_true, h1_last]
      by_cases hc : c = V2.ZK3.Concrete.col x <;> simp [hc]
    · simp [hi]

theorem freeMapNK_eq_sum_dirNK (z : V2.ZK.V M 8246) :
    freeMapNK z = ∑ x : V2.ZK3.Concrete.Free, z (V2.ZK3.Concrete.source x) • dirNK x := by
  change rebalNK (V2.ZK3.Concrete.freeMap z) = _
  rw [V2.ZK3.Concrete.freeMap, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.proj_apply, map_smul, rebalNK_dir]

theorem basisFreeNK (x : V2.ZK3.Concrete.Free) :
    freeMapNK (Pi.single (V2.ZK3.Concrete.source x) 1) = dirNK x := by
  change rebalNK (V2.ZK3.Concrete.freeMap (Pi.single (V2.ZK3.Concrete.source x) 1)) = dirNK x
  rw [V2.ZK3.Concrete.basisFree, rebalNK_dir]

/-- Per-column balanced trace rank on all free rows of column `col` under `inactiveBoolNK`. -/
def freeColTraceRankNK (p : Points) (col : Fin 27) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col.val ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

/-- Full balanced trace rank on all 1,023 balanced vectors under `inactiveBoolNK`. -/
def fullBalancedTraceRankNK (p : Points) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

private theorem vec_deref_val_rg {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
private theorem vec_deref_mut_val_rg {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl

private theorem quintic_limb_eq_coord (q : Quintic) (_hq : CanonF q) (l : Fin 5) :
    absM31 (q.val[l.val]'(by rw [q.property]; exact l.isLt)) =
      V2.ZK3.Concrete.coord V2.Sound.quintic_irreducible.ne_zero (absF q) l.val := by
  have hdim : (AdjoinRoot.powerBasis V2.Sound.quintic_irreducible.ne_zero).dim = 5 :=
    (AdjoinRoot.powerBasis_dim _).trans V2.Sound.degree_f
  unfold V2.ZK3.Concrete.coord
  rw [dite_eq_left (by rw [hdim]; exact l.isLt)]
  have hl_eq : q.val[l.val]'(by rw [q.property]; exact l.isLt) = limb q l.val := by
    unfold limb; rw [List.getElem?_eq_getElem (by rw [q.property]; exact l.isLt)]; rfl
  rw [hl_eq]
  let pb := AdjoinRoot.powerBasis V2.Sound.quintic_irreducible.ne_zero
  have hrepr : pb.basis.repr (absF q) =
      Finsupp.equivFunOnFinite.symm (fun k : Fin pb.dim => absM31 (limb q k.val)) := by
    apply pb.basis.repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun _ => by rw [zero_smul])]
    have hsum : ∑ i : Fin pb.dim, absM31 (limb q i.val) • pb.basis i =
        ∑ i : Fin 5, absM31 (limb q i.val) • pb.basis (finCongr hdim.symm i) :=
      (Equiv.sum_comp (finCongr hdim.symm) _).symm
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hsum]
    simp only [PowerBasis.basis_eq_pow, finCongr_apply, Algebra.smul_def,
      Fin.sum_univ_five, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      pow_zero, mul_one, pow_one, absF, eval5, pb, AdjoinRoot.powerBasis_gen]
  rw [hrepr]; simp
"""


def main() -> None:
    txt = RG_SRC.read_text()

    # Extract exact verified helper block from RankGuardsRefine (lines 36..354)
    s_help = txt.index("private theorem rbind_ok")
    e_help = txt.index("private theorem slice_range_index_mut_ok")
    helpers = txt[s_help:e_help].strip()
    helpers = helpers.replace("aspis_core.", "AspisV2Prover.aspis_core.")
    helpers = helpers.replace("(x : Decic)", "(x : AspisV2Prover.aspis_core.field.decic.Decic)")

    # Extract trace_rank_decomposition .. end of file (minus #print axioms)
    s_decomp = txt.index("theorem trace_rank_decomposition (p : Points) :")
    e_decomp = txt.index("private theorem array_from_fn_4_m31")
    decomp = txt[s_decomp:e_decomp].strip()

    decomp = decomp.replace("theorem trace_rank_decomposition (p : Points) :",
                            "theorem trace_rank_decomposition_nk (p : Points) :")
    decomp = decomp.replace("theorem trace_guard_iff_strict_trace (p : Points) :",
                            "theorem trace_guard_iff_strict_trace_nk (p : Points) :")
    decomp = decomp.replace("trace_rank_decomposition p", "trace_rank_decomposition_nk p")
    decomp = decomp.replace("freeColTraceRank", "freeColTraceRankNK")
    decomp = decomp.replace("fullBalancedTraceRank", "fullBalancedTraceRankNK")
    decomp = decomp.replace("V2.ZK3.Concrete.inactive", "inactiveBoolNK")
    decomp = decomp.replace("V2.ZK3.Concrete.freeMap", "freeMapNK")
    decomp = decomp.replace("V2.ZK3.Concrete.dir", "dirNK")
    decomp = decomp.replace("V2.ZK3.Concrete.basisFree", "basisFreeNK")
    decomp = decomp.replace(
        "rw [freeMapNK, LinearMap.sum_apply, map_sum, Finset.sum_apply]",
        "rw [freeMapNK_eq_sum_dirNK, map_sum, Finset.sum_apply]"
    )
    decomp = decomp.replace(
        "rw [LinearMap.smulRight_apply, map_smul]",
        "rw [map_smul]"
    )

    s_tg = txt.index("private theorem array_from_fn_4_m31")
    e_tg = txt.index("#print axioms selected_refines")
    tg = txt[s_tg:e_tg].strip()

    tg = tg.replace("theorem trace_guard_w24_refines", "theorem trace_guard_w24_nk_refines")
    tg = tg.replace("freeColTraceRank", "freeColTraceRankNK")
    tg = tg.replace("fullBalancedTraceRank", "fullBalancedTraceRankNK")
    tg = tg.replace("trace_rank_decomposition p", "trace_rank_decomposition_nk p")
    tg = tg.replace("V2.ZK3.Concrete.inactive", "inactiveBoolNK")
    tg = tg.replace("isActiveMask24_eq_not_inactive", "isActiveMask24NK_eq_not_inactiveNK")
    tg = tg.replace("isActiveMask24 ", "isActiveMask24NK ")
    tg = tg.replace("unfold isActiveMask24;", "unfold isActiveMask24NK;")
    tg = re.sub(r"\bfibre_index_new_ok\b", "V2.ProverRefine4.fibre_index_new_ok", tg)

    pin8_rank = {
        "trace_guard_w24_loop0_loop0.body",
        "trace_guard_w24_loop0_loop0",
        "trace_guard_w24_loop0.body",
        "trace_guard_w24_loop0",
        "trace_guard_w24_loop2.body",
        "trace_guard_w24_loop2",
        "trace_guard_w24",
    }
    def repl_rank(m: re.Match) -> str:
        tail = m.group(1)
        if tail in pin8_rank:
            return "AspisV2ProverPin8.f5w24_rank." + tail
        return "AspisV2Prover.f5w24_rank." + tail
    tg = re.sub(r"\bf5w24_rank\.([A-Za-z0-9_.]+)", repl_rank, tg)

    tg = re.sub(r"\bf5w24_weights\.PointWeightsF5W24\.raw\b",
                "AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw", tg)
    tg = re.sub(r"\b(?<!AspisV2ProverPin8\.)f5w24_weights\.",
                "AspisV2Prover.f5w24_weights.", tg)
    tg = re.sub(r"\baspis_statement\.pool_v1\.f5w24_copy\.ACTIVE_ROW_MASKS_24\b",
                "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24", tg)
    tg = re.sub(r"\btransport\.Variant\.", "AspisV2Prover.transport.Variant.", tg)
    tg = re.sub(r"\bf5w24_format\.QUERIES\b", "AspisV2Prover.f5w24_format.QUERIES", tg)
    tg = re.sub(r"\baspis_core\.", "AspisV2Prover.aspis_core.", tg)
    tg = re.sub(r"\bverifier\.Error\.", "AspisV2Prover.verifier.Error.", tg)

    tg = tg.replace(
        "obtain ⟨val, hraw_ok, cval, aval⟩ := point_weights_raw_refines p.x zs w hw kind j (by omega) hj",
        "obtain ⟨val, hraw_ok, cval, aval⟩ := point_weights_raw_nk_refines p.x zs w hw kind j (by omega) hj\n"
        "    have aval : absF val = rawWeightF p.x zs kind.val j.val := by\n"
        "      rw [aval]; unfold rawWeightFNK; rw [ite_eq_right (by omega)]"
    )

    tg = tg.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body; "
        "simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0]"
    )
    tg = tg.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0.body",
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0.body; "
        "simp only [eq_transport_Variant_row]"
    )
    tg = tg.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body",
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body; "
        "simp only [eq_f5w24_rank_trace_guard_w24_loop2_loop0]"
    )
    tg = tg.replace(
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24\n",
        "unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24\n"
        "    simp only [eq_f5w24_format_QUERIES, eq_aspis_core_field_M31_ZERO,\n"
        "      eq_aspis_core_field_M31_Insts_CoreCloneClone,\n"
        "      eq_f5w24_rank_trace_guard_w24_loop1, eq_f5w24_rank_trace_guard_w24_loop3]\n"
    )
    tg = tg.replace("    dsimp only; rw [hm_q, bind_ok", "    rw [hm_q, bind_ok")

    footer = """
#print axioms freeMapNK_eq_sum_dirNK
#print axioms trace_rank_decomposition_nk
#print axioms trace_guard_iff_strict_trace_nk
#print axioms trace_guard_w24_nk_refines

end V2.NKWallet.Arith
"""
    OUT.write_text(HEADER + "\n" + helpers + "\n\n" + decomp + "\n\n" + tg + "\n" + footer)
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
