import AspisPrivacyCertificate63_68p

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem callSite_attempt68 (a b : Occurrence33)
    (sites_added : callSite36s a = callSite36s b) : a.1 = b.1 :=
  congrArg (fun r : Nat × Site33 => r.1) sites_added

/-- On the exact distinct Good set, distinct native occurrences at one byte
address can only be pool-binding rereads or shared statements. All ordinal
and source-separation suppliers are discharged in this theorem. This is a
label census; universal frame-term lifting remains a separate statement. -/
theorem distinct_repeat_site68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ (eval (nativeLabelHash36s
      (sourceHash35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (right_read_added : b ∈ (eval (nativeLabelHash36s
      (sourceHash35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (address_equal_added : a.1.2 = b.1.2)
    (occurrence_different_added : a.1.1 ≠ b.1.1) :
    ((callSite36s a.1.1).2 = .poolBinding ∧ (callSite36s b.1.1).2 = .poolBinding ∧
      a.1.1.1 = b.1.1.1) ∨
    ((callSite36s a.1.1).2 = .statement ∧ (callSite36s b.1.1).2 = .statement) := by
  rcases distinct_history_sites68 s0 store publish0 x u guard_added precheck_added c2width_added
      good_added a b left_read_added right_read_added address_equal_added with sites_added | shared_added
  · have valid_a_added := native_ordinals68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      guard_added precheck_added c2width_added a left_read_added
    have valid_b_added := native_ordinals68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      guard_added precheck_added c2width_added b right_read_added
    have attempt_added : a.1.1.1 = b.1.1.1 := callSite_attempt68 _ _ sites_added
    have site_added : site33 a.1.1.2.1 a.1.1.2.2 = site33 b.1.1.2.1 b.1.1.2.2 :=
      congrArg Prod.snd sites_added
    rcases site_key68 _ _ _ _ valid_a_added valid_b_added site_added with same_added | binding_added
    · exact False.elim (occurrence_different_added (Prod.ext attempt_added (Prod.ext same_added.1 same_added.2)))
    · exact Or.inl ⟨binding_added,site_added.symm.trans binding_added,attempt_added⟩
  · exact Or.inr shared_added

#print axioms callSite_attempt68
#print axioms distinct_repeat_site68
end PTOP.AspisPrivacyCertificate62
