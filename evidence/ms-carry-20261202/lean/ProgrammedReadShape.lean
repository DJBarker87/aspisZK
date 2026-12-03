import HonestCallProgrammedPublic

set_option autoImplicit false
namespace ManySpend.ReadShape
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R S : Type}

def ReadsOnly (P : Origin → Q → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o q next => P o q ∧ ∀ a, ReadsOnly P (next a)
  | .mark _ next => ReadsOnly P next
  | .program _ _ next => ReadsOnly P next

theorem mono (P U : Origin → Q → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (h : ReadsOnly P T) (imp : ∀ o q, P o q → U o q) : ReadsOnly U T := by
  induction T with
  | done r => trivial
  | read o q next ih => exact ⟨imp o q h.1, fun a => ih a (h.2 a)⟩
  | mark e next ih => exact ih h
  | program i p next ih => exact ih h

def HasEntry [DecidableEq Q] (T : PTrace Public Request Publication Q A Ctx R)
    (e : Entry Public Request Publication Q A Ctx) : Prop :=
  ∀ H s, e ∈ entries (T.runFrom H s).journal

theorem bind_entry_left [DecidableEq Q] (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (e : Entry Public Request Publication Q A Ctx)
    (h : HasEntry T e) : HasEntry (T.bind f) e := by
  intro H s
  rw [runFrom_bind, entries_append]
  exact List.mem_append_left _ (h H s)

theorem bind_entry_right [DecidableEq Q] (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (e : Entry Public Request Publication Q A Ctx)
    (h : ∀ r, HasEntry (f r) e) : HasEntry (T.bind f) e := by
  intro H s
  rw [runFrom_bind, entries_append]
  exact List.mem_append_right _ (h _ H _)

theorem mark_entry [DecidableEq Q] (T : PTrace Public Request Publication Q A Ctx R)
    (m : Event Public Request Publication Ctx) (e : Entry Public Request Publication Q A Ctx)
    (h : HasEntry T e) : HasEntry (.mark m T) e := by
  intro H s
  exact List.mem_cons_of_mem _ (h H s)

theorem bind_reads (P : Origin → Q → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (h : ReadsOnly P T) (hf : ∀ r, ReadsOnly P (f r)) : ReadsOnly P (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | mark e next ih => exact ih h
  | program i p next ih => exact ih h

theorem run_reads [DecidableEq Q] (P : Origin → Q → Prop)
    (T : PTrace Public Request Publication Q A Ctx R) (h : ReadsOnly P T)
    (H : Q → A) (s : OracleState Q A) :
    ∀ o q a, Entry.read o q a ∈ entries (T.runFrom H s).journal → P o q := by
  induction T generalizing s with
  | done r => simp [PTrace.runFrom, entries]
  | read o q next ih =>
    intro u v b hm
    simp only [PTrace.runFrom, entries_inl, entries_append, List.mem_cons] at hm
    have hm' : (Entry.read u v b : Entry Public Request Publication Q A Ctx) = Entry.read o q (effective s.patches H q) ∨
        Entry.read u v b ∈ entries
          ((next (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads}).journal := by
      cases hp : findPatch s.patches q <;>
        simpa only [hp, entries_inr, entries_nil, List.nil_append] using hm
    rcases hm' with eq | hm
    · cases eq; exact h.1
    · exact ih _ (h.2 _) _ u v b hm
  | mark e next ih =>
    intro o q a hm
    simp only [PTrace.runFrom, entries_inl, List.mem_cons] at hm
    rcases hm with eq | hm
    · cases eq
    · exact ih h s o q a hm
  | program i p next ih =>
    simpa only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] using ih h (install i p s).1

end ManySpend.ReadShape
#print axioms ManySpend.ReadShape.bind_reads
#print axioms ManySpend.ReadShape.run_reads
