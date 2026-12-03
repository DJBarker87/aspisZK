import AspisRRBlitzB2aW2Final

/-! Hidden-first partition. B2 and B3 used to overlap; a B3 witness need
not also create a raw-oracle collision. Honest statements are campaign-chosen. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealSimSplit AspisRR.RealAssemble
open AspisRR.RealStatement AspisRR.RealComposition
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W → Prop)
variable (extract : Extractor (Witness := W) (Publication := Publication) (Q := Q) (A := A))

/-- B2 at a failed submission with no hidden read by that verifier. -/
def ShownOnlyFailureC (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧
    VerifierMeetsShownPatch RP J j ∧ ¬ VerifierMeetsHiddenPatch RP J j

/-- Every failed submission is accounted for. In a mixed run the hidden
predecessor is charged to B3, regardless of any later shown contact. -/
theorem split3C_hidden_first (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailureC RP V Rel extract J →
      VPFailC RP V Rel extract J ∨ ShownOnlyFailureC RP V Rel extract J ∨
        HiddenPatchFailureC RP V Rel extract J := by
  classical
  rintro ⟨pos,j,pub,s,h1,h2,h3,h4,h5⟩
  have hf : FailAtC RP V Rel extract J pos j pub := ⟨h1,s,h2,h3,h4,h5⟩
  by_cases hidden : VerifierMeetsHiddenPatch RP J j
  · exact Or.inr (Or.inr ⟨pos,j,pub,hf,hidden⟩)
  · by_cases patched : VerifierMeetsPatch J j
    · obtain ⟨q,k,hp⟩ := patched
      have shown : ShownBy RP J k q := by
        by_contra h
        exact hidden ⟨q,k,hp,h⟩
      exact Or.inr (Or.inl ⟨pos,j,pub,hf,⟨q,k,hp,shown⟩,hidden⟩)
    · exact Or.inl ⟨pos,j,pub,hf,patched⟩

theorem split3C_hidden_first_mass {X : Type} (law : HonestCall.Law X)
    (jour : X → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    law.mass (fun x => FreshFailureC RP V Rel extract (jour x)) ≤
      law.mass (fun x => VPFailC RP V Rel extract (jour x)) +
      law.mass (fun x => ShownOnlyFailureC RP V Rel extract (jour x)) +
      law.mass (fun x => HiddenPatchFailureC RP V Rel extract (jour x)) := by
  have h0 := mass_mono law _ _ (fun x h => split3C_hidden_first RP V Rel extract (jour x) h)
  have h1 := mass_or_le law (fun x => VPFailC RP V Rel extract (jour x))
    (fun x => ShownOnlyFailureC RP V Rel extract (jour x) ∨ HiddenPatchFailureC RP V Rel extract (jour x))
  have h2 := mass_or_le law (fun x => ShownOnlyFailureC RP V Rel extract (jour x))
    (fun x => HiddenPatchFailureC RP V Rel extract (jour x))
  linarith

/-- Exact B3 event for a hidden predecessor. No relation between its patched
answer and any raw oracle answer is asserted or needed. -/
theorem hidden_predecessor_paid
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (pos j : Nat) (pub : Publication) (a : Q) (owner : Nat)
    (hf : FailAtC RP V Rel extract J pos j pub)
    (read : Aux.patchedRead (.verifier j) a owner ∈ auxOf J)
    (hidden : ¬ ShownBy RP J owner a) :
    HiddenPatchFailureC RP V Rel extract J ∧ HiddenPatchRead RP J :=
  ⟨⟨pos,j,pub,hf,a,owner,read,hidden⟩,⟨.verifier j,a,owner,read,rfl,hidden⟩⟩

/-- Classification cannot turn an unclassified or cross-class shown read into
B3. Such a contact is explicitly returned as a shown non-transcript contact. -/
theorem uncovered_marker_split
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat)
    (a : Q) (owner : Nat) (isTranscript : Q → Prop)
    (read : Aux.patchedRead (.verifier j) a owner ∈ auxOf J)
    (uncovered : ¬ ∃ k, ShownBy RP J k a ∧ isTranscript a) :
    VerifierMeetsHiddenPatch RP J j ∨ (ShownBy RP J owner a ∧ ¬ isTranscript a) := by
  classical
  by_cases h : ShownBy RP J owner a
  · exact Or.inr ⟨h,fun ht => uncovered ⟨owner,h,ht⟩⟩
  · exact Or.inl ⟨a,owner,read,h⟩

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.split3C_hidden_first
#print axioms AspisRR.BlitzB2aW3.split3C_hidden_first
#check AspisRR.BlitzB2aW3.split3C_hidden_first_mass
#print axioms AspisRR.BlitzB2aW3.split3C_hidden_first_mass
#check AspisRR.BlitzB2aW3.hidden_predecessor_paid
#print axioms AspisRR.BlitzB2aW3.hidden_predecessor_paid
#check AspisRR.BlitzB2aW3.uncovered_marker_split
#print axioms AspisRR.BlitzB2aW3.uncovered_marker_split
