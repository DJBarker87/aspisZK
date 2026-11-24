import AspisRR252Link
import AspisRR255PaidUnion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round256
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- A classified first reader in a campaign prefix supplies the corresponding
paid first-entry witness in the whole aligned log. -/
theorem classified_reader_paid_entry {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before rest : List (Bytes × State))
    (hp : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) :
    ∃ first later, (run H (genNK tape C D)).1.zip
        (run H (genNK tape C D)).2.2.1 = first ++ ((a,u),o) :: later ∧
      a ∉ first.map entAddr := by
  have hi : i < before.length := (List.getElem?_eq_some_iff.mp read).1
  have full : (run H (genNK tape C D)).1[i]? = some (a,u) := by
    rw [hp, List.getElem?_append_left hi]; exact read
  have hz : ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)[i]? = some ((a,u),o) :=
    List.getElem?_zip_eq_some.mpr ⟨full, origin⟩
  have mem : a ∈ ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1).map entAddr :=
    List.mem_map.mpr ⟨((a,u),o), List.mem_of_getElem? hz, rfl⟩
  obtain ⟨first,e,later,split,addr,fresh⟩ :=
    Round248.first_entry_split entAddr a _ mem
  obtain ⟨_, he⟩ := Round252.classified_reader_eq_first tape C D H before rest hp
    a i u o read origin least first later e split addr fresh
  subst e
  exact ⟨first, later, split, fresh⟩

/-- A hit at any classified paid first reader is covered once by the paid
address union of the actual campaign log. -/
theorem classified_reader_hit_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → Prop) :
    indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a) ≤
    ∑ a ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit a) := by
  apply le_trans (b := indicator (∃ pre e post,
    (run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1 = pre ++ e :: post ∧
      entAddr e ∉ pre.map entAddr ∧
      (e.2 = Origin.adversary ∨ e.2 = Origin.verifier) ∧ hit (entAddr e)))
  · apply indicator_mono
    rintro ⟨before,rest,a,i,u,o,hp,read,origin,least,paid,hh⟩
    obtain ⟨first,later,split,fresh⟩ :=
      classified_reader_paid_entry tape C D H before rest hp a i u o read origin least
    exact ⟨first, ((a,u),o), later, split, fresh, paid, hh⟩
  · exact Round255.paid_first_hit_union _ hit

/-- The recorded answer at a classified first reader is the shared oracle's
answer, so the same paid-address union covers answer-dependent hits. -/
theorem classified_answer_hit_union {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hit : Bytes → State → Prop) :
    indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a u) ≤
    ∑ a ∈ (Round255.paidAddresses ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)).toFinset, indicator (hit a (H a)) := by
  apply le_trans (b := indicator (∃ (before rest : List (Bytes × State)) (a : Bytes) (i : Nat)
      (u : State) (o : Origin),
      (run H (genNK tape C D)).1 = before ++ rest ∧
      before[i]? = some (a,u) ∧
      (run H (genNK tape C D)).2.2.1[i]? = some o ∧
      (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
      (o = Origin.adversary ∨ o = Origin.verifier) ∧ hit a (H a)))
  · apply indicator_mono
    rintro ⟨before,rest,a,i,u,o,hp,read,origin,least,paid,hh⟩
    have mem : (a,u) ∈ (run H (genNK tape C D)).1 := by
      rw [hp]
      exact List.mem_append_left _ (List.mem_of_getElem? read)
    have consistent : u = H a := by
      have h := FS.eval_consistent H (erase (genNK tape C D))
      rw [← run_projection H (genNK tape C D)] at h
      exact h (a,u) mem
    exact ⟨before,rest,a,i,u,o,hp,read,origin,least,paid,by simpa [consistent] using hh⟩
  · exact classified_reader_hit_union tape C D H (fun a => hit a (H a))

#print axioms classified_answer_hit_union
#print axioms classified_reader_paid_entry
#print axioms classified_reader_hit_union
end AspisRR.Round256
end
