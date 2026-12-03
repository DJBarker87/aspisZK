import ProgrammedOracleRelation
set_option autoImplicit false
namespace ManySpend.OracleRelation
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
variable {Public Request Publication Q A Ctx R S : Type} [DecidableEq Q]

structure Metadata (k : Nat) (s t : OracleState Q A) : Prop where
  readers : ∀ q, findReader s.reads q = findReader t.reads q ∨
    ∃ o, findReader s.reads q = some o ∧ phaseOrdinal o = some k
  patches : ∀ q, findPatch s.patches q = findPatch t.patches q ∨
    ∃ a, findPatch s.patches q = some (a,k)

 theorem metadata_refl (k : Nat) (s : OracleState Q A) : Metadata k s s :=
  ⟨fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩

 theorem metadata_trans {k : Nat} {s t u : OracleState Q A}
    (h : Metadata k s t) (g : Metadata k t u) : Metadata k s u := by
  constructor
  · intro q
    rcases h.readers q with eq | own
    · rw [eq]; exact g.readers q
    · exact Or.inr own
  · intro q
    rcases h.patches q with eq | own
    · rw [eq]; exact g.patches q
    · exact Or.inr own

 theorem metadata_read (k : Nat) (s : OracleState Q A) (q : Q) (o : Origin)
    (owner : phaseOrdinal o = some k) : Metadata k {s with reads := (q,o)::s.reads} s := by
  refine ⟨?_,fun _ => Or.inl rfl⟩
  intro v
  by_cases eq : q = v
  · exact Or.inr ⟨o,by simp only [findReader,if_pos eq],owner⟩
  · exact Or.inl (by simp only [findReader,if_neg eq])

 theorem metadata_patch (k : Nat) (s : OracleState Q A) (q : Q) (a : A) :
    Metadata k {s with patches := (q,a,k)::s.patches} s := by
  refine ⟨fun _ => Or.inl rfl,?_⟩
  intro v
  by_cases eq : q = v
  · exact Or.inr ⟨a,by simp only [findPatch,if_pos eq]⟩
  · exact Or.inl (by simp only [findPatch,if_neg eq])

 theorem metadata_install (k : Nat) (points : Patch Q A) :
    ∀ s, Metadata k (install k points s).1 s := by
  induction points with
  | nil => intro s; exact metadata_refl k s
  | cons z zs ih =>
    intro s
    rw [install_cons_state]
    apply metadata_trans (ih _)
    unfold step
    cases classify s z.1 with
    | installed => exact metadata_patch k s z.1 z.2
    | readBefore _ => exact metadata_refl k s
    | patchedBefore _ => exact metadata_refl k s

 def Selected (k : Nat) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o _ next => phaseOrdinal o = some k ∧ ∀ a, Selected k (next a)
  | .mark _ next => Selected k next
  | .program owner _ next => owner = k ∧ Selected k next

 theorem selected_bind (k : Nat) (p : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (hp : Selected k p) (hf : ∀ r, Selected k (f r)) : Selected k (p.bind f) := by
  induction p with
  | done r => exact hf r
  | read o q next ih => exact ⟨hp.1,fun a => ih a (hp.2 a)⟩
  | mark e next ih => exact ih hp
  | program owner points next ih => exact ⟨hp.1,ih hp.2⟩

 theorem selected_metadata (k : Nat) (H : Q → A)
    (p : PTrace Public Request Publication Q A Ctx R) (hp : Selected k p) :
    ∀ s, Metadata k (p.runFrom H s).final s := by
  induction p with
  | done r => intro s; exact metadata_refl k s
  | read o q next ih =>
    intro s
    exact metadata_trans (ih _ (hp.2 _) _) (metadata_read k s q o hp.1)
  | mark e next ih => exact ih hp
  | program owner points next ih =>
    intro s
    have eq := hp.1
    subst owner
    exact metadata_trans (ih hp.2 _) (metadata_install k points s)

/-- Move all selected patches into the base oracle, retaining the actual
prefix state. The prefix must be unprogrammed, as in the all-real cut. -/
theorem represent_selected (k : Nat) (H : Q → A) (s t : OracleState Q A)
    (metadata : Metadata k s t) (empty : t.patches = []) :
    Related k H (effective s.patches H) s t := by
  refine ⟨?_,metadata.readers,metadata.patches⟩
  intro q
  simp only [empty,effective,findPatch]
end ManySpend.OracleRelation
#print axioms ManySpend.OracleRelation.selected_metadata
#print axioms ManySpend.OracleRelation.represent_selected
