import Extension10

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine4
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def skip (e : Events.Event) : Bool :=
  match e with
  | none => true
  | some (k,_) => !Events.early k

private theorem late : Events.events.all skip = true := by
  simp only [Events.events,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Bool.and_eq_true,and_true]
  repeat' first | apply And.intro | decide +kernel

private theorem head {k : Bytes} (h : Initial k) : k.head? ≠ some 182 := by
  cases h <;> intro e <;> cases e

theorem outside_selection (i : ℕ) : ¬ Selected (c1Key i) := by
  have hd : (c1Key i).head? = some 182 := rfl
  rintro (h|⟨d,h⟩)
  · exact head h hd
  · have e := List.all_eq_true.mp late _ h
    have len : (c1Key i).length = 36 := by rw [c1Key,List.length_append]; rfl
    rw [skip,Events.early,len,hd] at e
    contradiction

abbrev repairedTape := extendTape Events.tape Selected (fun _ h => .inl h)

theorem repaired_salt (i : Usize) (hi : i.val < 2097152) :
    f5w24_prover.salt_at (@alg repairedTape) ()
      (@tree repairedTape aspis_core.r0.merkle.C1_TAG) i =
      Result.ok (sha256Real (c1Key i.val)) := by
  rw [@salt_call repairedTape i hi]
  change Result.ok (extendSHA Selected Events.combined (c1Key i.val)) = _
  rw [extendSHA,ite_eq_right (outside_selection i.val)]

theorem restored : bytes (extendSHA Selected Events.combined firstKey).val = firstSaltBytes := by
  rw [extendSHA,ite_eq_right (show ¬ Selected firstKey from outside_selection 929484),bytes_sha256Real,firstSalt_hash]

#print axioms late
#print axioms outside_selection
#print axioms repaired_salt
#print axioms restored
end
end V2.Prover10
