import ProgrammedDuplicateLists

/-! With internally unique addresses, installation failures come ONLY from
prior reads or prior patches. This removes self-duplicate rarity from the
remaining refined ProgrammingBad charge. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Q A : Type} [DecidableEq Q]

theorem install_clean_journal (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (unique : (points.map Prod.fst).Nodup)
    (fresh : ∀ z ∈ points, findReader s.reads z.1 = none ∧ findPatch s.patches z.1 = none) :
    (install owner points s).2 = points.map (fun z => Aux.patch owner z.1 z.2 .installed) := by
  induction points generalizing s with
  | nil => rfl
  | cons z zs ih =>
    have hz := fresh z List.mem_cons_self
    have outcome : classify s z.1 = .installed := by simp only [classify,hz.1,hz.2]
    have hn := List.nodup_cons.mp unique
    have tailFresh : ∀ w ∈ zs, findReader s.reads w.1 = none ∧
        findPatch ((z.1,z.2,owner)::s.patches) w.1 = none := by
      intro w hw
      have hf := fresh w (List.mem_cons_of_mem _ hw)
      have ne : z.1 ≠ w.1 := by
        intro eq
        exact hn.1 (eq ▸ List.mem_map_of_mem hw)
      exact ⟨hf.1,by simp only [findPatch,if_neg ne,hf.2]⟩
    simpa only [install,outcome,List.map_cons] using
      congrArg (List.cons (Aux.patch owner z.1 z.2 .installed))
        (ih {s with patches := (z.1,z.2,owner)::s.patches} hn.2 tailFresh)

theorem install_clean_no_bad (owner selected : Nat) (points : Patch Q A) (s : OracleState Q A)
    (unique : (points.map Prod.fst).Nodup)
    (fresh : ∀ z ∈ points, findReader s.reads z.1 = none ∧ findPatch s.patches z.1 = none) :
    ¬ ProgrammingBad selected (install owner points s).2 := by
  rw [install_clean_journal owner points s unique fresh]
  rintro (⟨i,q,a,outcome,hm,hn,_⟩ | ⟨o,q,i,hm,_⟩)
  · obtain ⟨z,_,eq⟩ := List.mem_map.mp hm
    cases eq
    exact hn rfl
  · obtain ⟨z,_,eq⟩ := List.mem_map.mp hm
    cases eq

/-- Contrapositive form consumed by overlap estimates. -/
theorem install_bad_prior (owner selected : Nat) (points : Patch Q A) (s : OracleState Q A)
    (unique : (points.map Prod.fst).Nodup)
    (bad : ProgrammingBad selected (install owner points s).2) :
    ∃ z ∈ points, findReader s.reads z.1 ≠ none ∨ findPatch s.patches z.1 ≠ none := by
  classical
  by_contra no
  push_neg at no
  exact install_clean_no_bad owner selected points s unique no bad

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.install_clean_journal
#print axioms HonestCall.RevPublic.install_clean_no_bad
#print axioms HonestCall.RevPublic.install_bad_prior
