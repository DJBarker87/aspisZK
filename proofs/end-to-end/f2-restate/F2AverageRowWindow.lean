import F2AverageReadyAdmission
import F2NightRosterTrace

/-! An exact finite test for equality of all public answers. The plan
can be a fallback, have a different size, or reuse salt indices. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Night F2Morning WitnessHardnessN1
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFix (fixedEntry)
open PTOP.R2L

variable (cs : List CompiledPayment) (hn : 0 < cs.length)
    (p : PreparedWalletPlan) (k : Key)

def mismatch := ∃ n : Fin (max cs.length p.plan.size),
  routed cs hn n ≠ render p k n

theorem mismatch_iff :
    mismatch cs hn p k ↔ answer (routed cs hn) ≠ answer (render p k) := by
  constructor
  · rintro ⟨n,h⟩ he
    exact h (congrFun (answer_injective he) n)
  · intro h
    by_contra he
    apply h
    apply congrArg answer
    funext n
    let j := fixedEntry (max cs.length p.plan.size) (by omega) n
    have ha : fixedEntry cs.length hn n = fixedEntry cs.length hn j := by
      apply Fin.ext
      simp only [j,fixedEntry]
      omega
    have hb : fixedEntry p.plan.size p.plan.pos n = fixedEntry p.plan.size p.plan.pos j := by
      apply Fin.ext
      simp only [j,fixedEntry]
      omega
    have eq : routed cs hn j = render p k j := by
      by_contra hne
      exact he ⟨j,hne⟩
    refine (congrArg (fun i : Fin cs.length => serial cs[i]) ha).trans ?_
    unfold render Plan.render
    rw [hb]
    exact eq

def correctCell (c : CompiledPayment) (r : ManySpend.RrFix.TypedPublic × Option Nat)
    (salts : List Key) (key : Key) :=
  F2Fac.erase r.1 r.2 = F2Fac.erase (typed c) r.2 ∧
    ∀ j, r.2 = some j → traceInputKey c.compiled = key ∧
      salts[j]? = some (traceInputSalt c.compiled)

theorem cell_eq (c : CompiledPayment) (hc : I3.CompileReturn32 c.payment c.compiled)
    (r : ManySpend.RrFix.TypedPublic × Option Nat) (salts : List Key)
    (h : correctCell c r salts k) :
    F2Fac.fill (salts.map (R0P.nullifierHash k)) r.1 r.2 = typed c := by
  have hm : Matches salts k (typed c) r.2 := by
    cases hr : r.2 with
    | none => trivial
    | some j => exact trace_matches c hc k salts j (h.2 j hr).1 (h.2 j hr).2
  have changeCell : F2Fac.fill (salts.map (R0P.nullifierHash k)) r.1 r.2 =
      F2Fac.fill (salts.map (R0P.nullifierHash k)) (F2Fac.erase r.1 r.2) r.2 := by
    rcases r with ⟨x,_|j⟩ <;> cases x <;> rfl
  rw [changeCell,h.1]
  exact fill_erase _ _ _ _ hm

theorem bad_cell (hc : ∀ i : Fin cs.length, I3.CompileReturn32 cs[i].payment cs[i].compiled)
    (h : mismatch cs hn p k) :
    ∃ n : Fin (max cs.length p.plan.size),
      ¬ correctCell cs[fixedEntry cs.length hn n]
        (p.plan.row (fixedEntry p.plan.size p.plan.pos n)) p.salts k := by
  obtain ⟨n,he⟩ := h
  exact ⟨n,fun ha => he (congrArg Compile.sourcePublic
    (cell_eq k _ (hc (fixedEntry cs.length hn n)) _ _ ha).symm)⟩

#print axioms mismatch_iff
#print axioms cell_eq
#print axioms bad_cell
end AspisE2E.F2Average.Routing
