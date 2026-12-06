import ProgrammedInstallRelation
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Public Request Publication Q A Ctx R : Type}
variable [DecidableEq Q] [DecidableEq A]

 theorem diagnostic_entries (p : Option (A × Nat)) (o : Origin) (q : Q) :
    entries (A := A) (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (match p with | some z => [.inr (.patchedRead o q z.2)] | none => []) = [] := by
  cases p <;> rfl

/-- Same arbitrary adaptive trace under two oracle-state representations.
Only selected-owner metadata may differ initially. Absence of the existing
selected ProgrammingBad event suffices; unrelated dropped patches are allowed.
All original entries and the exact result agree. Aux hit diagnostics may differ. -/
theorem run_related (k : Nat) (H H' : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s t, Related k H H' s t → ¬ ProgrammingBad k (auxOf (T.runFrom H s).journal) →
      (T.runFrom H s).result = (T.runFrom H' t).result ∧
      entries (T.runFrom H s).journal = entries (T.runFrom H' t).journal ∧
      Related k H H' (T.runFrom H s).final (T.runFrom H' t).final := by
  induction T with
  | done r => intro s t h good; exact ⟨rfl,rfl,h⟩
  | mark e next ih =>
    intro s t h good
    obtain ⟨ho,hj,hs⟩ := ih s t h good
    exact ⟨ho,by simp only [PTrace.runFrom,entries_inl]; rw [hj],hs⟩
  | read o q next ih =>
    intro s t h good
    have ha := h.answers q
    have nextGood : ¬ ProgrammingBad k (auxOf ((next (effective s.patches H q)).runFrom H
        {s with reads := (q,o)::s.reads}).journal) := by
      intro bad
      apply good
      apply CanonicalLocalization.programming_mono k _ _ ?_ bad
      intro e he
      simp only [PTrace.runFrom,auxOf,aux_append]
      exact List.mem_append_right _ he
    obtain ⟨ho,hj,hs⟩ := ih _ _ _ (read h q o) nextGood
    simp only [PTrace.runFrom,← ha,entries_inl,entries_append]
    refine ⟨ho,?_,hs⟩
    cases hp : findPatch s.patches q <;> cases ht : findPatch t.patches q <;>
      simp only [entries, List.nil_append] <;> rw [hj]
  | program owner points next ih =>
    intro s t h good
    have installGood : ¬ ProgrammingBad k (install owner points s).2 := by
      intro bad
      apply good
      apply CanonicalLocalization.programming_mono k _ _ ?_ bad
      intro e he
      simp only [PTrace.runFrom,aux_append,aux_map_inr]
      exact List.mem_append_left _ he
    have nextGood : ¬ ProgrammingBad k (auxOf (next.runFrom H (install owner points s).1).journal) := by
      intro bad
      apply good
      apply CanonicalLocalization.programming_mono k _ _ ?_ bad
      intro e he
      simp only [PTrace.runFrom,aux_append,aux_map_inr]
      exact List.mem_append_right _ he
    obtain ⟨hr,_⟩ := install_related k owner H H' points s t h installGood
    obtain ⟨ho,hj,hs⟩ := ih _ _ hr nextGood
    simp only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append]
    exact ⟨ho,hj,hs⟩

/-- The canonical event is used without changing the raw trace's observations.
This is a pointwise transport, not a probability SUM or UNION estimate. -/
theorem canonical_transport (k : Nat) (H H' : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s t : OracleState Q A)
    (h : Related k H H' s t)
    (good : ¬ ProgrammingBad k (auxOf ((coalesce T).runFrom H s).journal)) :
    (T.runFrom H s).result = (T.runFrom H' t).result ∧
      entries (T.runFrom H s).journal = entries (T.runFrom H' t).journal ∧
      Related k H H' (T.runFrom H s).final (T.runFrom H' t).final := by
  have core := run_related k H H' (coalesce T) s t h good
  rwa [(coalesce_run H T s).1,(coalesce_run H' T t).1,
    (coalesce_run H T s).2.1,(coalesce_run H' T t).2.1,
    (coalesce_run H T s).2.2,(coalesce_run H' T t).2.2] at core
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.run_related
#print axioms ManySpend.OracleRelation.canonical_transport
