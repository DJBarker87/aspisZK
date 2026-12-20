import F2MorningHeadlineHonest
import F2FacReduction

/-! A trace-key challenge can name several rows. Restore every row
with that key using the salt at its actual row ordinal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Classical HonestCall
open AspisE2E.F2Fac
open AspisE2E.F2Law
open AspisE2E.F2Night (traceInputKey traceInputSalt trace_matches)
open AspisE2E.F2Reduction (RedData)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.Multi (CompiledPayment)
open PTOP.R2L

def traceMaskSalts (cs : List CompiledPayment) : List Key :=
  cs.map fun c => traceInputSalt c.compiled

/-- Select rows by actual key equality. Row ordinals retain repeated
keys and repeated salts without deduplication. -/
def traceMaskIndex (cs : List CompiledPayment) (key : Key) (row : Fin cs.length) : Option Nat :=
  if traceInputKey cs[row].compiled = key then some row.val else none

theorem traceMask_matches (cs : List CompiledPayment) (key : Key)
    (hReturn : ∀ row : Fin cs.length, I3.CompileReturn32 cs[row].payment cs[row].compiled)
    (row : Fin cs.length) :
    Matches (traceMaskSalts cs) key (typed cs[row]) (traceMaskIndex cs key row) := by
  unfold traceMaskIndex
  split
  · rename_i he
    apply trace_matches cs[row] (hReturn row) key (traceMaskSalts cs) row.val he
    rw [traceMaskSalts, List.getElem?_map, List.getElem?_eq_getElem row.isLt]
    rfl
  · trivial

theorem traceMask_scheduleTrace_render {I : Type} (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (i : I) (u : Fin (2 ^ 20))
    (hReturn : ∀ row : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[row].payment (sched i)[row].compiled) :
    let key := scheduleTraceKey sched hn i u
    (mask (sched i) (hn i) (traceMaskIndex (sched i) key)).render
      ((traceMaskSalts (sched i)).map (R0P.nullifierHash key)) = routed (sched i) (hn i) :=
  render_mask (sched i) (hn i) _ _ _ (traceMask_matches (sched i) _ hReturn)

variable {I Aux Tbl J : Type} {D : I → Type}

/-- Exact hFac is equality of the public answer function at every request.
Equal auxiliary/challenge inputs force the same entire routed table,
including its entries that the campaign never requests. -/
theorem same_challenge_routed_of_hFac (law : Law (Σ i, D i)) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (u : Fin (2 ^ 20))
    (aux : (Σ i, D i) → Aux) (R : RedData Aux Query Tbl J)
    (hFac : ∀ ω ∈ law.weights.map Prod.fst,
      answer (routed (sched ω.1) (hn ω.1)) =
        R.ans (aux ω) (R.table (aux ω) (scheduleTraceKey sched hn ω.1 u)))
    (ω ω' : Σ i, D i) (hω : ω ∈ law.weights.map Prod.fst)
    (hω' : ω' ∈ law.weights.map Prod.fst)
    (haux : aux ω = aux ω')
    (hOwner : R0P.ownerKey (scheduleTraceKey sched hn ω.1 u) =
      R0P.ownerKey (scheduleTraceKey sched hn ω'.1 u))
    (hNf : (R.salts (aux ω)).map (R0P.nullifierHash (scheduleTraceKey sched hn ω.1 u)) =
      (R.salts (aux ω')).map (R0P.nullifierHash (scheduleTraceKey sched hn ω'.1 u))) :
    routed (sched ω.1) (hn ω.1) = routed (sched ω'.1) (hn ω'.1) := by
  apply answer_injective
  rw [hFac ω hω, hFac ω' hω']
  unfold RedData.table
  rw [hOwner, hNf, haux]

#print axioms traceMask_matches
#print axioms traceMask_scheduleTrace_render
#print axioms same_challenge_routed_of_hFac
end AspisE2E.F2Morning
