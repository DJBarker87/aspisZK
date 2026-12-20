import F2AverageSourceRecord

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot

open Classical F2Fac
variable (avail : Nat → Fin 16 → Bool) {n : Nat} (i : Ready avail n)
local notation "cs" => (entries avail i)

def blocked (k : Key) := ∃ j : Fin (cs).length, traceInputKey cs[j].compiled = k ∧ high cs[j]

theorem fallback (k : Key) (fb : PreparedWalletPlan) :
    forestPlan cs (pos avail i) (bank avail i) k fb =
      if blocked avail i k then fb else
        ⟨traceMaskSalts cs,mask cs (pos avail i) (traceMaskIndex cs k)⟩ := by
  by_cases h : blocked avail i k
  · rw [ite_eq_left h]
    obtain ⟨j,hk,hi⟩ := h
    let attempts := fun j : Fin (cs).length => Provider.row cs[j] (bank avail i j) k j.val
    have hc := success avail i j
    have hm : (attempts j).2 = none := by
      simp only [attempts,Provider.row,ite_eq_left hk,dite_eq_left hc,
        full_execute _ cs[j] hi,Option.map_none]
    have hn : ¬ ∀ j, (attempts j).2.isSome := fun all => by
      have hh := all j
      rw [hm] at hh
      contradiction
    have ha : assemblePlan (pos avail i) attempts = none := by
      rw [assemblePlan,dite_eq_right hn]
    change ((assemblePlan (pos avail i) attempts).map _).getD fb = _
    rw [ha]
    rfl
  · rw [ite_eq_right h]
    exact forest_eq _ _ _ _ _ (success avail i) fun j hj hf =>
      h ⟨j,hj,(bank_fault avail i j).mp hf⟩

theorem slot_blocked (hlen : (cs).length ≤ 2^20) :
    (∃ u, blocked avail i (scheduleTraceKey (entries avail) (pos avail) i u)) ↔
    ∃ j : Fin (cs).length, high cs[j] := by
  constructor
  · rintro ⟨u,j,_,hj⟩
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hlen⟩,j,?_,hj⟩
    have he : ManySpend.RrFix.fixedEntry (cs).length (pos avail i) j.val = j := by
      apply Fin.ext
      change min j.val ((cs).length - 1) = j.val
      exact Nat.min_eq_left (by have := j.isLt; omega)
    simp only [scheduleTraceKey,he]

variable (fb : Fin (2^20) → PreparedWalletPlan)

theorem plan_gap (u : Fin (2^20)) :
    candidate (entries avail) (pos avail) (bank avail) fb u i ≠ plansOf avail fb u i ↔
      blocked avail i (scheduleTraceKey (entries avail) (pos avail) i u) ∧
        fb u ≠ plansOf avail fb u i := by
  rw [candidate,fallback,restored]
  split
  · rename_i h
    exact ⟨fun hn => ⟨h,hn⟩,And.right⟩
  · rename_i h
    exact ⟨fun hn => (hn rfl).elim,fun hh => (h hh.1).elim⟩

#print axioms fallback
#print axioms slot_blocked
#print axioms plan_gap
end AspisE2E.F2Average.Source
