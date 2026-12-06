import AspisRRKS60Codec

/-! Transitive chronology for a sequence of targeted reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS111
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.AdaptiveFirstReadLaw
open AspisR1

def targetChain (H : Bytes → State) : Bytes → List Bytes → Prop
  | _, [] => True
  | x, y :: ys => (∃ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j y = some (H x)) ∧
      targetChain H y ys

theorem target_chain_before (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (x : Bytes) (xs : List Bytes) (links : targetChain H x xs)
    (reads : ∀ a ∈ x :: xs, Read tr a) :
    ∀ y ∈ xs, Before tr x y := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨⟨j, target⟩, tail⟩ := links
      have xy : Before tr x y := AllAddressCollisionTrace.parsed_target_after iv
        AspisRR.RoundKS60.nodeCTarget H tr Q consistent budget clean j x y
        (reads x (by simp)) (reads y (by simp)) target
      have rest : ∀ a ∈ y :: ys, Read tr a := by
        intro a ha
        exact reads a (by simp only [List.mem_cons] at ha ⊢; tauto)
      have orders := ih y tail rest
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact xy
      · exact before_trans tr xy (orders z hz)

#print axioms target_chain_before
end AspisRR.RoundKS111
end
