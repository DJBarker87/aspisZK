import AspisPublicationAcceptance
import AspisPublicationPublicInstall
import HonestCallProgrammedComposition

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open HonestCall.Rev2
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Install
variable {Q A : Type} [DecidableEq Q]

theorem classified_installed (s : OracleState Q A) (q : Q)
    (h : classify s q = .installed) : findPatch s.patches q = none := by
  unfold classify at h
  cases hr : findReader s.reads q <;> simp only [hr] at h
  · cases hp : findPatch s.patches q <;> simp_all
  · contradiction

/-- A previously installed answer survives every later install, including
read-before and patch-before outcomes. The interpreter never overwrites it. -/
theorem lookup_preserved (owner : Nat) (points : List (Q × A))
    (s : OracleState Q A) (q : Q) (answer : A × Nat)
    (hit : findPatch s.patches q = some answer) :
    findPatch (install owner points s).1.patches q = some answer := by
  induction points generalizing s with
  | nil => exact hit
  | cons p rest ih =>
    cases outcome : classify s p.1 with
    | installed =>
      have different : p.1 ≠ q := by
        intro eq
        have absent := classified_installed s p.1 outcome
        rw [eq,hit] at absent
        contradiction
      have next : findPatch ((p.1,p.2,owner) :: s.patches) q = some answer := by
        simp only [findPatch,if_neg different,hit]
      simpa only [install,outcome] using ih {s with patches := (p.1,p.2,owner) :: s.patches} next
    | readBefore reader => simpa only [install,outcome] using ih s hit
    | patchedBefore earlier => simpa only [install,outcome] using ih s hit

/-- No dropped own patch in the ACTUAL install journal implies that every
requested pair is present with its owner in the resulting patch table. -/
theorem successful (owner : Nat) (points : List (Q × A)) (s : OracleState Q A)
    (clean : ∀ q a outcome, Aux.patch owner q a outcome ∈ (install owner points s).2 →
      outcome = .installed) :
    ∀ e ∈ points, findPatch (install owner points s).1.patches e.1 = some (e.2,owner) := by
  induction points generalizing s with
  | nil => intro e he; cases he
  | cons p rest ih =>
    have first : classify s p.1 = .installed := clean p.1 p.2 (classify s p.1) (by
      change _ ∈ _ :: _; exact List.mem_cons_self)
    let next : OracleState Q A := {s with patches := (p.1,p.2,owner) :: s.patches}
    have tail : ∀ q a outcome, Aux.patch owner q a outcome ∈ (install owner rest next).2 →
        outcome = .installed := by
      intro q a outcome hm
      apply clean q a outcome
      simpa only [install,first,List.mem_cons] using Or.inr hm
    intro e he
    rcases List.mem_cons.mp he with eq | he
    · rw [eq]
      have h := lookup_preserved owner rest next p.1 (p.2,owner) (by
        simp only [next,findPatch,ite_true])
      simpa only [install,first] using h
    · simpa only [install,first] using ih next tail e he

theorem no_drop_of_no_bad (owner : Nat) (localAux allAux : List (Aux Q A))
    (included : ∀ e ∈ localAux, e ∈ allAux)
    (good : ¬ ProgrammingBad owner allAux) :
    ∀ q a outcome, Aux.patch owner q a outcome ∈ localAux → outcome = .installed := by
  intro q a outcome hm
  by_contra dropped
  apply good
  exact Or.inl ⟨owner,q,a,outcome,included _ hm,dropped,Or.inl rfl⟩

theorem findPatch_none (ps : List (Q × A × Nat)) (q : Q)
    (absent : ∀ p ∈ ps, p.1 ≠ q) : findPatch ps q = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [findPatch,if_neg (absent p List.mem_cons_self)]
    exact ih (fun e he => absent e (List.mem_cons_of_mem _ he))
end Install

/-- Discharges Installed from absence of the actual revision-2 bad event,
not from an intended programming list. The local journal must be included
in the campaign's chronological auxiliary log. -/
theorem installed_of_no_programmingBad (owner : Nat) (anchor : Bytes)
    (rs : List (Bytes × State)) (s : OracleState Bytes State)
    (allAux : List (Aux Bytes State))
    (included : ∀ e ∈ (install owner (patches anchor rs) s).2, e ∈ allAux)
    (good : ¬ ProgrammingBad owner allAux) :
    Installed (install owner (patches anchor rs) s).1.patches owner anchor rs := by
  intro e he away
  exact Install.successful owner (patches anchor rs) s
    (Install.no_drop_of_no_bad owner _ allAux included good) e
    ((patches_mem anchor rs e).mpr ⟨he,away⟩)

/-- Acceptance transport with the installation premises discharged by the
real interpreter and its journal. Full-verifier support and native acceptance
remain explicit and separate; no source/parser refinement is inferred. -/
theorem acceptance_after_install (H base : Bytes → State) (V : Program Bytes State Bool)
    (owner : Nat) (anchor : Bytes) (rs : List (Bytes × State))
    (s : OracleState Bytes State) (allAux : List (Aux Bytes State))
    (support : ReadSupport H V anchor rs) (accepted : (eval H V).2 = true)
    (faithful : ∀ e ∈ rs, H e.1 = e.2)
    (included : ∀ e ∈ (install owner (patches anchor rs) s).2, e ∈ allAux)
    (good : ¬ ProgrammingBad owner allAux)
    (anchorPublic : PublicShape anchor) (prior : ∀ e ∈ s.patches, ¬ PublicShape e.1)
    (safe : ∀ e ∈ patches anchor rs, ¬ PublicShape e.1)
    (publicAnswer : H anchor = base anchor) :
    eval (effective (install owner (patches anchor rs) s).1.patches base) V = eval H V ∧
      (eval (effective (install owner (patches anchor rs) s).1.patches base) V).2 = true := by
  apply acceptance_on_effective H base V anchor rs _ owner support accepted faithful
    (installed_of_no_programmingBad owner anchor rs s allAux included good) _ publicAnswer
  apply Install.findPatch_none
  intro e he eq
  exact install_no_public owner (patches anchor rs) s prior safe e he (eq ▸ anchorPublic)

#print axioms Install.classified_installed
#print axioms Install.lookup_preserved
#print axioms Install.successful
#print axioms Install.no_drop_of_no_bad
#print axioms Install.findPatch_none
#print axioms installed_of_no_programmingBad
#print axioms acceptance_after_install
end ManySpend2.AspisPublication
