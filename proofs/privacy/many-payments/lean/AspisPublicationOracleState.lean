import AspisPublicationInstallSuccess

/-! Ruling C: patches belong to the interpreter state, not the reply.
These statements neither alter PrivateReuse nor discharge its probability bound. -/
noncomputable section
open Classical
namespace ManySpend2.AspisPublication.OracleRecording
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal
set_option autoImplicit false
variable {Q A : Type} [DecidableEq Q]

/-- Installing never modifies the history of earlier reads. -/
theorem install_reads (owner : Nat) (points : Patch Q A) (s : OracleState Q A) :
    (install owner points s).1.reads = s.reads := by
  induction points generalizing s with
  | nil => rfl
  | cons p rest ih =>
    cases h : classify s p.1 <;> simpa only [install,h] using ih _

/-- A point with any prior reader cannot receive a fresh patch. -/
theorem classified_unread (s : OracleState Q A) (q : Q)
    (h : classify s q = .installed) : findReader s.reads q = none := by
  unfold classify at h
  cases hr : findReader s.reads q with
  | none => rfl
  | some o => simp only [hr] at h; contradiction

/-- Clean installation records EVERY proposed patch, including patches absent
from the verifier's read trace, and each was unread beforehand. -/
theorem recorded_and_unread (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (clean : ∀ q a outcome, Aux.patch owner q a outcome ∈ (install owner points s).2 →
      outcome = .installed) :
    ∀ e ∈ points, findPatch (install owner points s).1.patches e.1 = some (e.2,owner) ∧
      findReader s.reads e.1 = none := by
  have recorded := Install.successful owner points s clean
  refine fun e he => ⟨recorded e he, ?_⟩
  induction points generalizing s with
  | nil => cases he
  | cons p rest ih =>
    have first : classify s p.1 = .installed := clean p.1 p.2 _ List.mem_cons_self
    let next : OracleState Q A := {s with patches := (p.1,p.2,owner) :: s.patches}
    have tail : ∀ q a outcome, Aux.patch owner q a outcome ∈ (install owner rest next).2 →
        outcome = .installed := by
      intro q a outcome hm
      apply clean q a outcome
      simpa only [install,first,List.mem_cons] using Or.inr hm
    rcases List.mem_cons.mp he with eq | hm
    · subst e; exact classified_unread s p.1 first
    · exact ih next tail (Install.successful owner rest next tail) hm

/-- No absence-of-bad hypothesis is needed for this preservation law:
read-before patches are dropped, and installed patches are never overwritten. -/
theorem install_preserves_read (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (q : Q) (o : Origin) (read : findReader s.reads q = some o) (H : Q → A) :
    effective (install owner points s).1.patches H q = effective s.patches H q := by
  induction points generalizing s with
  | nil => rfl
  | cons p rest ih =>
    cases outcome : classify s p.1 with
    | installed =>
      have ne : p.1 ≠ q := by
        intro eq
        have un := classified_unread s p.1 outcome
        rw [eq,read] at un
        contradiction
      have h := ih {s with patches := (p.1,p.2,owner)::s.patches} read
      simpa only [install,outcome,effective,findPatch,if_neg ne] using h
    | readBefore reader => simpa only [install,outcome] using ih s read
    | patchedBefore earlier => simpa only [install,outcome] using ih s read

/-- Explicit before-release cut of the actual interpreter. The reply is
marked only after installation; the continuation receives the installed state. -/
theorem before_release {Public Request Publication Ctx R : Type}
    (H : Q → A) (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (reply : Reply Publication) (deliver : Bool) (next : PTrace Public Request Publication Q A Ctx R) :
    (PTrace.program owner points (.mark (.replyReturned owner reply deliver) next)).runFrom H s =
      let installed := install owner points s
      let later := next.runFrom H installed.1
      ⟨later.result, installed.2.map Sum.inr ++
        (.inl (.event (.replyReturned owner reply deliver)) :: later.journal), later.final⟩ := rfl

/-- Extra installed patches that the verifier does not read have no effect
on its whole evaluation, including its trace and acceptance. This is only a
verifier-local fact: later parties still use the full installed table. -/
theorem unread_patches_harmless (H : Bytes → State) (ps extra : List (Bytes × State × Nat))
    (V : AspisV8R19.MemoizedProgramLaw.Program Bytes State Bool)
    (unread : ∀ e ∈ (eval (effective ps H) V).1, ∀ p ∈ extra, p.1 ≠ e.1) :
    eval (effective (extra ++ ps) H) V = eval (effective ps H) V := by
  apply eval_agree8
  intro e he
  have lookup : findPatch (extra ++ ps) e.1 = findPatch ps e.1 := by
    induction extra with
    | nil => rfl
    | cons p rest ih =>
      rw [List.cons_append,findPatch,if_neg (unread e he p List.mem_cons_self)]
      exact ih (fun e he p hp => unread e he p (List.mem_cons_of_mem _ hp))
  simp only [effective,lookup]

/-- Ruling C's read condition is about actual lookups, with answers checked.
No containment or reconstruction of the patch table from a reply is used. -/
theorem acceptance_from_recorded (H base : Bytes → State)
    (ps : List (Bytes × State × Nat)) (publicPoint : Bytes → Prop)
    (V : AspisV8R19.MemoizedProgramLaw.Program Bytes State Bool)
    (reads : ∀ e ∈ (eval H V).1,
      (publicPoint e.1 ∧ findPatch ps e.1 = none ∧ H e.1 = base e.1) ∨
      ∃ owner, findPatch ps e.1 = some (H e.1,owner))
    (accepted : (eval H V).2 = true) :
    eval (effective ps base) V = eval H V ∧
    (eval (effective ps base) V).2 = true := by
  have agree : ∀ e ∈ (eval H V).1, effective ps base e.1 = H e.1 := by
    intro e he
    rcases reads e he with ⟨_,hp,ha⟩ | ⟨owner,hp⟩
    · simp only [effective,hp,ha]
    · simp only [effective,hp]
  have eq := eval_agree8 H (effective ps base) V agree
  exact ⟨eq, by rw [eq]; exact accepted⟩

#print axioms install_reads
#print axioms classified_unread
#print axioms recorded_and_unread
#print axioms install_preserves_read
#print axioms before_release
#print axioms unread_patches_harmless
#print axioms acceptance_from_recorded
end ManySpend2.AspisPublication.OracleRecording
