#!/usr/bin/env python3
"""Generate `CopyHelperProverNK.lean` porting `prover-refine5/CopyHelperRefine5.lean`
to `AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24`
(139 links, `Payment.edgesNK`, `isActiveMask24NK`, `freeMapNK`)."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "prover-refine5" / "CopyHelperRefine5.lean"
OUT = Path(__file__).resolve().parent / "CopyHelperProverNK.lean"

lines = SRC.read_text().splitlines()
core = "\n".join(lines[44:913])

core = core.replace(
    "private theorem len_138 {T : Type} (a : Array T 138#usize) : a.val.length = 138 := a.property",
    "private theorem len_139 {T : Type} (a : Array T 139#usize) : a.val.length = 139 := a.property",
)
core = core.replace("len_138", "len_139")
core = re.sub(
    r"\bCOPY_LINKS_24_COUNT\b",
    "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT",
    core,
)
core = re.sub(
    r"\bCOPY_LINKS_24\b",
    "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24",
    core,
)
core = core.replace("Payment.Pin3.edges", "Payment.edgesNK")
core = core.replace("Payment.Pin3.edge", "Payment.edgeNK")
core = core.replace("Payment.Pin3.enabled", "Payment.enabledNK")
core = core.replace("Payment.Pin3.tag", "Payment.tagNK")
core = core.replace("Payment.Pin3.pattern", "Payment.patternNK")
core = core.replace("Payment.Pin3.length_edges", "Payment.countNK")
core = core.replace("Link3", "LinkNK")
core = core.replace("138", "139")
core = core.replace("rustSkipTerm", "rustSkipTermNK")
core = core.replace("rustSkipInv", "V2.Helper3.rustSkipInv")
core = core.replace("rustHelperRowPrefix", "rustHelperRowPrefixNK")
core = core.replace("rustHelperRow", "rustHelperRowNK")
core = core.replace(
    "build_copy_helper_f5w24_loop1",
    "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop1",
)
core = core.replace(
    "theorem build_copy_helper_f5w24_refines",
    "theorem build_copy_helper_f5w24_nk_refines",
)
core = core.replace(
    "build_copy_helper_f5w24 trace_state",
    "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24 trace_state",
)
core = core.replace(
    "unfold build_copy_helper_f5w24\n  simp only [hpow_eq, bind_ok, hloop]",
    "unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24\n"
    "  rw [eq_aspis_core_field_quintic_Quintic_ZERO,\n"
    "      eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_loop0]\n"
    "  simp only [hpow_eq, bind_ok, hloop]",
)
core = core.replace(
    "        unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop1.body\n"
    "        rw [ite_eq_left hlt_c, hidx_lk, bind_ok]",
    "        unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop1.body\n"
    "        rw [ite_eq_left hlt_c, hidx_lk, bind_ok,\n"
    "          eq_aspis_statement_pool_v1_f5w24_copy_link_weight_24,\n"
    "          eq_aspis_core_field_quintic_Quintic_from_m31,\n"
    "          eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum,\n"
    "          eq_aspis_core_field_quintic_Quintic_mul_m31,\n"
    "          eq_aspis_core_field_quintic_Quintic_add,\n"
    "          eq_aspis_core_field_quintic_Quintic_sub,\n"
    "          eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,\n"
    "          eq_aspis_core_field_quintic_Quintic_ZERO,\n"
    "          eq_aspis_core_field_quintic_Quintic_try_inv]",
)

header = """import nkwallet.arith.ArithNoiseNK
import nkmodel.Copy
import CopyHelperRefine5

/-!
# V2-PIN-8 139-Link Copy-Helper Prover Refinement (`CopyHelperProverNK`)

Refines `AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24`
(raw SHA-256 `4c82b27d`, `139` copy links including link `138` copying `row 59[0..9]`
to `row 0[10..19]`) against `Payment.edgesNK`, `Payment.enabledNK`, `Payment.tagNK`,
and `Payment.patternNK`:

1. `copy_links_24_all_match_edges`: all `139` entries of `AspisV2ProverPin8`'s
   `COPY_LINKS_24` match `Payment.edgesNK`.
2. `build_copy_helper_f5w24_nk_refines`: exact row-by-row refinement to `rustHelperRowNK`
   on all `1,024` logical rows, including denominator poles (`V2.Helper3.rustSkipInv`).
3. `rustHelperRowNK_inactive_zero`: `rustHelperRowNK` vanishes on all `809` inactive rows
   (`isActiveMask24NK r = false`).
4. `rustHelperRowNK_indep_freeMapNK`: all `139` copy endpoints lie in constrained cells
   (`r < 1023`, `col < 27 - width`), so `rustHelperRowNK` on `t + freeMapNK x` is
   independent of the `8,246` trace hiding noise draws `x`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine5 V2.Helper3
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] V2.ZK3.Concrete.freeMap

/-- Single-endpoint LogUp skip term for a `LinkNK` (`Fin 139`). -/
def rustSkipTermNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (i : LinkNK) (side : Payment.Edge → Payment.Endpoint) : F :=
  if Payment.enabledNK s i = true then
    V2.Helper3.rustSkipInv (z.2 - (Payment.patternNK a i (side (Payment.edgeNK i))).eval z.1)
  else 0

private theorem rustSkipTermNK_pole_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (i : LinkNK) (side : Payment.Edge → Payment.Endpoint)
    (hpole : z.2 - (Payment.patternNK a i (side (Payment.edgeNK i))).eval z.1 = 0) :
    rustSkipTermNK s a z i side = 0 := by
  unfold rustSkipTermNK V2.Helper3.rustSkipInv
  simp [hpole]

/-- Exact logical-row value computed by `AspisV2ProverPin8.build_copy_helper_f5w24` over all `139` links. -/
def rustHelperRowNK (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F) (r : ℕ) : F :=
  (∑ i : LinkNK, if (Payment.Edge.src (Payment.edgeNK i)).r = r then
      rustSkipTermNK s a z i Payment.Edge.src else 0) -
  (∑ i : LinkNK, if (Payment.Edge.dst (Payment.edgeNK i)).r = r then
      rustSkipTermNK s a z i Payment.Edge.dst else 0)

"""

footer = """

private theorem all_edges_active_nk :
    Payment.edgesNK.all (fun e => isActiveMask24NK e.src.r && isActiveMask24NK e.dst.r) = true := by
  decide +kernel

/-- `rustHelperRowNK` vanishes on every inactive logical row (`809` rows of `isActiveMask24NK`). -/
theorem rustHelperRowNK_inactive_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) (hinact : isActiveMask24NK r = false) :
    rustHelperRowNK s a z r = 0 := by
  unfold rustHelperRowNK
  have hedge : ∀ i : LinkNK,
      isActiveMask24NK (Payment.edgeNK i).src.r = true ∧
      isActiveMask24NK (Payment.edgeNK i).dst.r = true := by
    intro i
    have hmem : Payment.edgeNK i ∈ Payment.edgesNK := List.getElem_mem _
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_edges_active_nk (Payment.edgeNK i) hmem)
  have h1 : ∀ i : LinkNK, (Payment.edgeNK i).src.r ≠ r := by
    intro i h; have := (hedge i).1; rw [h, hinact] at this; cases this
  have h2 : ∀ i : LinkNK, (Payment.edgeNK i).dst.r ≠ r := by
    intro i h; have := (hedge i).2; rw [h, hinact] at this; cases this
  have hs1 : (∑ i : LinkNK,
      if (Payment.edgeNK i).src.r = r then rustSkipTermNK s a z i Payment.Edge.src else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (h1 i)
  have hs2 : (∑ i : LinkNK,
      if (Payment.edgeNK i).dst.r = r then rustSkipTermNK s a z i Payment.Edge.dst else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (h2 i)
  rw [hs1, hs2, sub_self]

private theorem all_copy_edges_constrained_nk :
    Payment.edgesNK.all (fun e =>
      (decide (e.src.r < 1023) &&
        (List.range e.src.width).all fun k =>
          decide (e.src.start + k < 27 ∧
            e.src.start + k < 27 - V2.ZK3.Concrete.width (e.src.r / 16) (e.src.r % 16))) &&
      (decide (e.dst.r < 1023) &&
        (List.range e.dst.width).all fun k =>
          decide (e.dst.start + k < 27 ∧
            e.dst.start + k < 27 - V2.ZK3.Concrete.width (e.dst.r / 16) (e.dst.r % 16)))) = true := by
  decide +kernel

/-- Lift a `27 × 1024` witness over `M` to a `Payment.BaseTrace` over `F`. -/
def witnessBaseTrace (w : IOP.Witness M) : Payment.BaseTrace :=
  fun c i => algebraMap M F (w c i)

/-- All `139` copy endpoints of `Payment.edgesNK` lie strictly in constrained cells (`r < 1023`),
so `rustHelperRowNK` on `t + freeMapNK x` is completely independent of the `8,246` noise draws `x`. -/
theorem rustHelperRowNK_indep_freeMapNK
    (s : Payment.Statement) (t : IOP.Witness M) (x : V2.ZK.V M 8246)
    (z : F × F) (r : ℕ) :
    rustHelperRowNK s (witnessBaseTrace (t + freeMapNK x)) z r =
      rustHelperRowNK s (witnessBaseTrace t) z r := by
  have hcell : ∀ (row col : ℕ), row < 1023 → col < 27 →
      col < 27 - V2.ZK3.Concrete.width (row / 16) (row % 16) →
      Payment.cell (witnessBaseTrace (t + freeMapNK x)) row col =
      Payment.cell (witnessBaseTrace t) row col := by
    intro row col hrow hcol hcon
    have hlt1023 : freeMapNK x ⟨col, hcol⟩ (Payment.rowOrder ⟨row, by omega⟩) =
        V2.ZK3.Concrete.freeMap x ⟨col, hcol⟩ (Payment.rowOrder ⟨row, by omega⟩) :=
      freeMapNK_lt1023 x ⟨col, hcol⟩ ⟨row, hrow⟩
    have hzero := V2.ZK3.P15.realTrace_cell_eq t x 0 0 row col hrow hcol hcon
    have hro : Payment.rowOrder ⟨row, by omega⟩ = Payment.perm (Payment.number.symm ⟨row, by omega⟩) := rfl
    have heq_base : Payment.cell (witnessBaseTrace (t + freeMapNK x)) row col =
        Payment.cell (Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)) row col := by
      unfold Payment.cell Payment.base witnessBaseTrace V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace
      simp only [Nat.mod_eq_of_lt hcol, Nat.mod_eq_of_lt (by omega : row < 1024)]
      have hbc : (V2.Sound.IOP.baseCol ⟨col, hcol⟩).val = col := rfl
      rw [dite_eq_left (by rw [hbc]; exact hcol)]
      apply congrArg (algebraMap M F)
      simp only [Pi.add_apply]
      rw [← hro, hlt1023]
      exact add_comm _ _
    have heq_t : Payment.cell (Payment.base (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace t 0 0)) row col =
        Payment.cell (witnessBaseTrace t) row col := by
      unfold Payment.cell Payment.base witnessBaseTrace V2.ZK3.Campaign.Seeded.Online.Wire.Joint.realTrace
      simp only [Nat.mod_eq_of_lt hcol, Nat.mod_eq_of_lt (by omega : row < 1024), map_zero]
      have hbc : (V2.Sound.IOP.baseCol ⟨col, hcol⟩).val = col := rfl
      rw [dite_eq_left (by rw [hbc]; exact hcol)]
      simp only [Pi.add_apply, Pi.zero_apply, zero_add]
      rfl
    exact heq_base.trans (hzero.trans heq_t)
  have hterm : ∀ (i : LinkNK) (side : Payment.Edge → Payment.Endpoint)
      (hs : side = Payment.Edge.src ∨ side = Payment.Edge.dst),
      rustSkipTermNK s (witnessBaseTrace (t + freeMapNK x)) z i side =
      rustSkipTermNK s (witnessBaseTrace t) z i side := by
    intro i side hs
    unfold rustSkipTermNK
    have hpat : Payment.patternNK (witnessBaseTrace (t + freeMapNK x)) i (side (Payment.edgeNK i)) =
        Payment.patternNK (witnessBaseTrace t) i (side (Payment.edgeNK i)) := by
      have hm := List.all_eq_true.mp all_copy_edges_constrained_nk (Payment.edgeNK i) (List.getElem_mem _)
      have hside : (decide ((side (Payment.edgeNK i)).r < 1023) &&
          (List.range (side (Payment.edgeNK i)).width).all fun k =>
            decide ((side (Payment.edgeNK i)).start + k < 27 ∧
              (side (Payment.edgeNK i)).start + k <
                27 - V2.ZK3.Concrete.width ((side (Payment.edgeNK i)).r / 16)
                  ((side (Payment.edgeNK i)).r % 16))) = true := by
        rcases hs with rfl | rfl
        · exact (Bool.and_eq_true_iff.mp hm).1
        · exact (Bool.and_eq_true_iff.mp hm).2
      obtain ⟨hr, hk⟩ := Bool.and_eq_true_iff.mp hside
      unfold Payment.patternNK
      apply congrArg (_ + Polynomial.X * ·)
      apply Finset.sum_congr rfl
      intro k hkm
      have hmk := of_decide_eq_true (List.all_eq_true.mp hk k (List.mem_range.mpr (Finset.mem_range.mp hkm)))
      rw [hcell _ _ (of_decide_eq_true hr) hmk.1 hmk.2]
    rw [hpat]
  unfold rustHelperRowNK
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun i _ => by rw [hterm i Payment.Edge.src (.inl rfl)])
    (Finset.sum_congr rfl fun i _ => by rw [hterm i Payment.Edge.dst (.inr rfl)])

#print axioms copy_links_24_all_match_edges
#print axioms build_copy_helper_f5w24_nk_refines
#print axioms rustHelperRowNK_inactive_zero
#print axioms rustHelperRowNK_indep_freeMapNK

end V2.NKWallet.Arith
"""

OUT.write_text(header + core + footer)
print("Wrote CopyHelperProverNK.lean:", len((header + core + footer).splitlines()), "lines")
