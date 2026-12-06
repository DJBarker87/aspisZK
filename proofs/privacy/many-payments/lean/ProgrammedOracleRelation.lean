import ProgrammedCoalesceCore

/-! A selected call may add private reader history or own patches. Outside
those selected-owner differences, the two oracle states retain the same lookup
metadata and answer every address equally under their respective base tables. -/
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Q A : Type} [DecidableEq Q]

structure Related (k : Nat) (H H' : Q → A) (s t : OracleState Q A) : Prop where
  answers : ∀ q, effective s.patches H q = effective t.patches H' q
  readers : ∀ q, findReader s.reads q = findReader t.reads q ∨
    ∃ o, findReader s.reads q = some o ∧ phaseOrdinal o = some k
  patches : ∀ q, findPatch s.patches q = findPatch t.patches q ∨
    ∃ a, findPatch s.patches q = some (a,k)

def Nonincident (k : Nat) (out : PatchOutcome) : Prop :=
  (∀ o, out = .readBefore o → phaseOrdinal o ≠ some k) ∧ out ≠ .patchedBefore k

 theorem classify_eq {k : Nat} {H H' : Q → A} {s t : OracleState Q A}
    (h : Related k H H' s t) (q : Q) (safe : Nonincident k (classify s q)) :
    classify s q = classify t q := by
  unfold classify
  cases hr : findReader s.reads q with
  | some o =>
    have ht : findReader t.reads q = some o := by
      rcases h.readers q with eq | ⟨u,hu,hk⟩
      · exact eq ▸ hr
      · have uo : u = o := Option.some.inj (hu.symm.trans hr)
        subst u
        exact False.elim (safe.1 o (by simp only [classify,hr]) hk)
    rw [ht]
  | none =>
    have ht : findReader t.reads q = none := by
      rcases h.readers q with eq | ⟨u,hu,_⟩
      · exact eq ▸ hr
      · rw [hr] at hu; contradiction
    rw [ht]
    cases hp : findPatch s.patches q with
    | none =>
      rcases h.patches q with eq | ⟨a,ha⟩
      · rw [← eq,hp]
      · rw [hp] at ha; contradiction
    | some p =>
      rcases h.patches q with eq | ⟨a,ha⟩
      · rw [← eq,hp]
      · have ep : p = (a,k) := Option.some.inj (hp.symm.trans ha)
        exact False.elim (safe.2 (by simp only [classify,hr,hp,ep]))

 theorem read {k : Nat} {H H' : Q → A} {s t : OracleState Q A}
    (h : Related k H H' s t) (q : Q) (o : Origin) :
    Related k H H' {s with reads := (q,o)::s.reads} {t with reads := (q,o)::t.reads} := by
  refine ⟨h.answers,?_,h.patches⟩
  intro v
  by_cases eq : q = v
  · exact Or.inl (by simp only [findReader,if_pos eq])
  · simpa only [findReader,if_neg eq] using h.readers v

 theorem patch {k : Nat} {H H' : Q → A} {s t : OracleState Q A}
    (h : Related k H H' s t) (q : Q) (a : A) (owner : Nat) :
    Related k H H' {s with patches := (q,a,owner)::s.patches}
      {t with patches := (q,a,owner)::t.patches} := by
  refine ⟨?_,h.readers,?_⟩
  · intro v
    by_cases eq : q = v
    · simp only [effective,findPatch,if_pos eq]
    · simpa only [effective,findPatch,if_neg eq] using h.answers v
  · intro v
    by_cases eq : q = v
    · exact Or.inl (by simp only [findPatch,if_pos eq])
    · simpa only [findPatch,if_neg eq] using h.patches v

 theorem step_related {k : Nat} {H H' : Q → A} {s t : OracleState Q A}
    (h : Related k H H' s t) (owner : Nat) (z : Q × A)
    (safe : Nonincident k (classify s z.1)) :
    Related k H H' (step owner z s) (step owner z t) := by
  have hc := classify_eq h z.1 safe
  unfold step
  rw [← hc]
  cases classify s z.1 with
  | installed => exact patch h z.1 z.2 owner
  | readBefore _ => exact h
  | patchedBefore _ => exact h
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.classify_eq
#print axioms ManySpend.OracleRelation.read
#print axioms ManySpend.OracleRelation.patch
#print axioms ManySpend.OracleRelation.step_related
