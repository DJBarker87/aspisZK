import ProgrammedInstallFootprint
import ProgrammedRealDiagnostics

/-! Actual journal provenance of the interpreter's retained reader state. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

theorem run_reads_source (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q) (o : Origin),
      (q,o) ∈ (T.runFrom H s).final.reads →
      (q,o) ∈ s.reads ∨ ∃ a, Entry.read o q a ∈ entries (T.runFrom H s).journal := by
  induction T with
  | done r => intro s q o h; exact Or.inl h
  | read u v next ih =>
    intro s q o h
    rcases ih _ _ q o h with old | ⟨a,ha⟩
    · rcases List.mem_cons.mp old with eq | old
      · cases eq
        exact Or.inr ⟨_,List.mem_cons_self⟩
      · exact Or.inl old
    · apply Or.inr
      refine ⟨a,?_⟩
      cases hp : findPatch s.patches v <;>
        simpa only [PTrace.runFrom,hp,entries_inl,entries_append,entries_inr,
          entries_nil,List.nil_append] using List.mem_cons_of_mem (Entry.read u v (effective s.patches H v)) ha
  | mark e next ih =>
    intro s q o h
    rcases ih s q o h with old | ⟨a,ha⟩
    · exact Or.inl old
    · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha⟩
  | program k p next ih =>
    intro s q o h
    rcases ih _ q o h with old | ⟨a,ha⟩
    · exact Or.inl (by simpa only [install_reads] using old)
    · exact Or.inr ⟨a,by simpa only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append] using ha⟩

/-- Lookup presence has a concrete retained-reader witness. -/
theorem reader_source (rs : List (Q × Origin)) (q : Q) (h : findReader rs q ≠ none) :
    ∃ o, (q,o) ∈ rs := by
  classical
  by_contra no
  apply h
  apply (reader_none rs q).mpr
  intro z hz eq
  have ze : z = (q,z.2) := Prod.ext eq rfl
  exact no ⟨z.2,ze ▸ hz⟩

/-- The simulator's own public read cannot explain a dropped nonpublic patch.
With no installed prior patch, the obstruction is an actual earlier read. -/
theorem install_after_public_read (shared : Q → Prop) (owner selected : Nat)
    (p : Patch Q A) (s : OracleState Q A) (q : Q) (o : Origin)
    (empty : s.patches = []) (pub : shared q)
    (safe : ∀ e ∈ p, ¬ shared e.1) (unique : (p.map Prod.fst).Nodup)
    (bad : ProgrammingBad selected (install owner p {s with reads := (q,o)::s.reads}).2) :
    ∃ e ∈ p, ¬ shared e.1 ∧ ∃ u, (e.1,u) ∈ s.reads := by
  obtain ⟨e,he,prior⟩ := install_bad_prior owner selected p _ unique bad
  have ne : q ≠ e.1 := fun eq => safe e he (eq ▸ pub)
  rcases prior with hr | hp
  · have hr' : findReader s.reads e.1 ≠ none := by simpa only [findReader,if_neg ne] using hr
    exact ⟨e,he,safe e he,reader_source _ _ hr'⟩
  · exact False.elim (hp (by change findPatch s.patches e.1 = none; rw [empty]; rfl))

variable [DecidableEq A]

theorem coalesce_bind {S : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) :
    coalesce (T.bind f) = (coalesce T).bind (fun r => coalesce (f r)) := by
  induction T with
  | done r => rfl
  | read o q next ih => simp only [PTrace.bind,coalesce,ih]
  | mark e next ih => simp only [PTrace.bind,coalesce,ih]
  | program i p next ih => simp only [PTrace.bind,coalesce,ih]

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.run_reads_source
#print axioms HonestCall.RevPublic.reader_source
#print axioms HonestCall.RevPublic.install_after_public_read
#print axioms HonestCall.RevPublic.coalesce_bind
