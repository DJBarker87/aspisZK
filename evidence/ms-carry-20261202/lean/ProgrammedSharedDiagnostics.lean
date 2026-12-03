import ProgrammedSafeCampaign
import ProgrammedReadShape
import ProgrammedCoalesceTransport

/-! Shared reads never generate patched-read diagnostics, including after
canonicalization. This closes the later-read half of programming interference
for traces whose only reads are public. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2 ManySpend.ReadShape
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

theorem aux_append (j k : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (j ++ k) = auxOf j ++ auxOf k := by
  induction j with
  | nil => rfl
  | cons x j ih => cases x <;> simp only [List.cons_append,auxOf,ih]

theorem aux_map_inr (j : List (Aux Q A)) :
    auxOf (j.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = j := by
  induction j with
  | nil => rfl
  | cons x j ih => simp only [List.map_cons,auxOf,ih]

theorem install_no_patchedRead (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (o : Origin) (q : Q) (k : Nat) : Aux.patchedRead o q k ∉ (install owner p s).2 := by
  induction p generalizing s with
  | nil => simp [install]
  | cons z zs ih =>
    cases z with
    | mk v a =>
      simp only [install,List.mem_cons,reduceCtorEq,false_or]
      exact ih _

theorem shared_no_patchedRead (shared : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (safe : SafePatches shared T)
    (s : OracleState Q A) (hs : Unpatched shared s) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal → ¬ shared q := by
  induction T generalizing s with
  | done r => simp [PTrace.runFrom,auxOf]
  | read o q next ih =>
    intro u v k hm hv
    cases hp : findPatch s.patches q with
    | none =>
      simp only [PTrace.runFrom,hp,List.nil_append,auxOf] at hm
      exact ih _ (safe _) {s with reads := (q,o) :: s.reads} hs u v k hm hv
    | some p =>
      simp only [PTrace.runFrom,hp,List.singleton_append,auxOf,List.mem_cons] at hm
      rcases hm with eq | hm
      · cases eq
        rw [hs q hv] at hp
        cases hp
      · exact ih _ (safe _) {s with reads := (q,o) :: s.reads} hs u v k hm hv
  | mark e next ih => exact ih safe s hs
  | program owner p next ih =>
    intro o q k hm
    simp only [PTrace.runFrom,aux_append,aux_map_inr,List.mem_append] at hm
    rcases hm with hm | hm
    · exact False.elim (install_no_patchedRead owner p s o q k hm)
    · exact ih safe.2 _ (install_unpatched shared owner p safe.1 s hs) o q k hm

/-- Every patched-read diagnostic corresponds to a real read in the same log. -/
theorem patchedRead_has_read (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal →
      ∃ a, Entry.read o q a ∈ entries (T.runFrom H s).journal := by
  induction T generalizing s with
  | done r => simp [PTrace.runFrom,auxOf]
  | read o q next ih =>
    intro u v k hm
    cases hp : findPatch s.patches q with
    | none =>
      simp only [PTrace.runFrom,hp,List.nil_append,auxOf] at hm
      obtain ⟨a,ha⟩ := ih _ _ u v k hm
      refine ⟨a,?_⟩
      simpa only [PTrace.runFrom,hp,List.nil_append,entries_inl] using List.mem_cons_of_mem (Entry.read o q (effective s.patches H q)) ha
    | some p =>
      simp only [PTrace.runFrom,hp,List.singleton_append,auxOf,List.mem_cons] at hm
      rcases hm with eq | hm
      · cases eq
        exact ⟨_,List.mem_cons_self⟩
      · obtain ⟨a,ha⟩ := ih _ _ u v k hm
        refine ⟨a,?_⟩
        simpa only [PTrace.runFrom,hp,List.singleton_append,entries_inl,entries_inr] using List.mem_cons_of_mem (Entry.read o q (effective s.patches H q)) ha
  | mark e next ih =>
    intro o q k hm
    obtain ⟨a,ha⟩ := ih s o q k hm
    exact ⟨a,List.mem_cons_of_mem _ ha⟩
  | program owner p next ih =>
    intro o q k hm
    simp only [PTrace.runFrom,aux_append,aux_map_inr,List.mem_append] at hm
    rcases hm with hm | hm
    · exact False.elim (install_no_patchedRead owner p s o q k hm)
    · obtain ⟨a,ha⟩ := ih _ o q k hm
      exact ⟨a,by simpa only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append] using ha⟩

theorem public_reads_no_foreign (shared : Q → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (safe : SafePatches shared T)
    (reads : ReadsOnly (fun _ q => shared q) T)
    (s : OracleState Q A) (hs : Unpatched shared s) (selected : Nat) :
    ¬ ForeignPatchRead selected (auxOf (T.runFrom H s).journal) := by
  rintro ⟨o,q,k,hm,_⟩
  obtain ⟨a,ha⟩ := patchedRead_has_read H T s o q k hm
  exact shared_no_patchedRead shared H T safe s hs o q k hm
    (run_reads _ T reads H s o q a ha)

variable [DecidableEq A]

theorem coalesce_safe (shared : Q → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (safe : SafePatches shared T) : SafePatches shared (coalesce T) := by
  induction T with
  | done r => trivial
  | read o q next ih => exact fun a => ih a (safe a)
  | mark e next ih => exact ih safe
  | program k p next ih => exact ⟨fun e he => safe.1 e (List.mem_eraseDups.mp he),ih safe.2⟩

theorem coalesce_reads (P : Origin → Q → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (reads : ReadsOnly P T) : ReadsOnly P (coalesce T) := by
  induction T with
  | done r => trivial
  | read o q next ih => exact ⟨reads.1,fun a => ih a (reads.2 a)⟩
  | mark e next ih => exact ih reads
  | program k p next ih => exact ih reads

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.shared_no_patchedRead
#print axioms HonestCall.RevPublic.patchedRead_has_read
#print axioms HonestCall.RevPublic.public_reads_no_foreign
#print axioms HonestCall.RevPublic.coalesce_safe
#print axioms HonestCall.RevPublic.coalesce_reads
