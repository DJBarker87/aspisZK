import AspisRRKS62Cut

/-! Downward propagation through a recorded nodeC chain. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS63
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinRawByteCutRecovery

def linked (H : Bytes → State) : List Bytes → Prop
  | [] => True
  | [_] => True
  | parent :: child :: rest =>
      (∃ (l r : State) (j : Fin 2), parent = AspisRR.RoundKS9.nodeC 255 l r ∧
        H child = if j = 0 then l else r) ∧ linked H (child :: rest)

theorem chain_in_cut_or_collision (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q) (frame : Bytes) :
    ∀ chain : List Bytes, linked H chain →
      (∀ a ∈ chain, Read tr a) →
      (∀ a ∈ chain.take 1, Read (cut tr frame) a) →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
        ∀ a ∈ chain, Read (cut tr frame) a := by
  intro chain
  induction chain with
  | nil => simp
  | cons parent tail ih =>
    cases tail with
    | nil =>
      intro _ _ h
      right
      simpa using h
    | cons child rest =>
      intro hl hr hc
      have hp : Read (cut tr frame) parent := hc parent (by simp)
      obtain ⟨⟨l,r,j,eq,hv⟩, ht⟩ := hl
      have childRead : Read tr child := hr child (by simp)
      have nodeRead : Read (cut tr frame) (AspisRR.RoundKS9.nodeC 255 l r) := eq ▸ hp
      rcases AspisRR.RoundKS62.nodeC_cut_child_or_collision iv H tr Q consistent budget frame child l r j childRead nodeRead hv with bad | ⟨childCut,_⟩
      · exact Or.inl bad
      · have restRead : ∀ a ∈ child :: rest, Read tr a := by
          intro a ha
          exact hr a (by simp [ha])
        have restCut : ∀ a ∈ (child :: rest).take 1, Read (cut tr frame) a := by
          simpa using childCut
        rcases ih ht restRead restCut with bad | all
        · exact Or.inl bad
        · right
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hp
          · exact all a (by simpa only [List.mem_cons] using ha)

#print axioms chain_in_cut_or_collision
end AspisRR.RoundKS63
end
