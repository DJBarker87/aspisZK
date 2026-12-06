import HonestCallProgrammedPublic

/-! Interpreter invariant for shared points. This is independent of the
classification of read origins, so it covers verifier and requester reads too.
The instance obligation is SafePatches for the concrete campaign trace. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

def Unpatched (shared : Q → Prop) (s : OracleState Q A) : Prop :=
  ∀ q, shared q → findPatch s.patches q = none

def SafePatches (shared : Q → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, SafePatches shared (next a)
  | .mark _ next => SafePatches shared next
  | .program _ p next => (∀ z ∈ p, ¬ shared z.1) ∧ SafePatches shared next

theorem install_unpatched (shared : Q → Prop) (owner : Nat) (p : Patch Q A)
    (hp : ∀ z ∈ p, ¬ shared z.1) (s : OracleState Q A) (hs : Unpatched shared s) :
    Unpatched shared (install owner p s).1 := by
  induction p generalizing s with
  | nil => exact hs
  | cons z zs ih =>
    have hz := hp z List.mem_cons_self
    have ht : ∀ z ∈ zs, ¬ shared z.1 := fun z h => hp z (List.mem_cons_of_mem _ h)
    have add : Unpatched shared {s with patches := (z.1,z.2,owner) :: s.patches} := by
      intro q hq
      have ne : z.1 ≠ q := fun eq => hz (eq ▸ hq)
      simp only [findPatch, if_neg ne]
      exact hs q hq
    cases z with
    | mk q a =>
      simp only [install]
      cases classify s q <;> exact ih ht _ (by assumption)

/-- Public answers throughout a complete trace are base answers, and the
invariant persists for the continuation. No shared read is removed. -/
theorem shared_answers (shared : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (safe : SafePatches shared T)
    (s : OracleState Q A) (hs : Unpatched shared s) :
    Unpatched shared (T.runFrom H s).final ∧
    ∀ o q a, Entry.read o q a ∈ entries (T.runFrom H s).journal → shared q → a = H q := by
  induction T generalizing s with
  | done r => exact ⟨hs, by simp [PTrace.runFrom, entries]⟩
  | read o q next ih =>
    have h := ih (effective s.patches H q) (safe _) {s with reads := (q,o) :: s.reads} hs
    refine ⟨h.1, ?_⟩
    intro o' q' a' hm hq
    simp only [PTrace.runFrom, entries_inl, entries_append, List.mem_cons] at hm
    have hm' : (Entry.read o' q' a' : Entry Public Request Publication Q A Ctx) = Entry.read o q (effective s.patches H q) ∨
        Entry.read o' q' a' ∈ entries
          ((next (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads}).journal := by
      cases hp : findPatch s.patches q <;>
        simpa only [hp, entries_inr, entries_nil, List.nil_append] using hm
    rcases hm' with eq | hm
    · cases eq
      simp only [effective, hs q hq]
    · exact h.2 o' q' a' hm hq
  | mark e next ih =>
    have h := ih safe s hs
    refine ⟨h.1, ?_⟩
    intro o q a hm hq
    simp only [PTrace.runFrom, entries_inl, List.mem_cons] at hm
    rcases hm with eq | hm
    · cases eq
    · exact h.2 o q a hm hq
  | program owner p next ih =>
    have h := ih safe.2 _ (install_unpatched shared owner p safe.1 s hs)
    refine ⟨h.1, ?_⟩
    simpa only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] using h.2

theorem empty_unpatched (shared : Q → Prop) : Unpatched shared (OracleState.empty : OracleState Q A) := by
  intro q _
  rfl

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.install_unpatched
#print axioms HonestCall.RevPublic.shared_answers
#print axioms HonestCall.RevPublic.empty_unpatched
