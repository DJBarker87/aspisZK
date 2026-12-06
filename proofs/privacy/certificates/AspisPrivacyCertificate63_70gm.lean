import AspisPrivacyCertificate63_70gl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP


/-- Concrete native starts retain their original semantic rail or opened
attempt. A site projection is not substituted for an address attachment. -/
theorem native_start_origin70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State) (read_added : e ∈ nativeHistory68 s0 store x u)
    (start_added : (callSite36s e.1.1).2 = .semanticStart ∨ (callSite36s e.1.1).2 = .openingStart) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))
    (∃ p : SemanticRail36s H s store domain, semanticRoot36s p = e.1.2 ∧
      (p.attempt,Site33.semanticStart) = callSite36s e.1.1) ∨
    (∃ p : OpenedAttempt36s H s store, (OpeningFrame5.start s.variant p.semanticState).address = e.1.2 ∧
      (p.attempt,Site33.openingStart) = callSite36s e.1.1) := by
  have site_added : StartAdvanceSite70 (callSite36s e.1.1).2 := by
    rcases start_added with h | h <;> rw [h] <;> trivial
  obtain ⟨kind,kind_added,shape_added⟩ := native_start_advance_site_shape70 s0 store x u guard_added c2width_added e read_added site_added
  have points_added := native_transcript_point70 s0 store x u guard_added c2width_added e read_added kind
    (start_advance_kind_transcript70 kind kind_added).1 shape_added
  rcases points_added with ⟨q,address_q,site_q⟩ | ⟨q,address_q,site_q⟩ | ⟨q,address_q,site_q⟩
  · cases q with
    | forest q => exact False.elim (forest_site_not_start_advance70 q (by simpa only [← site_q,prefixPointSite36s,openingSlotSite36s] using site_added))
    | start q => exact Or.inl ⟨q,address_q,site_q⟩
    | row q row bound phase =>
      have same_added := congrArg Prod.snd site_q
      rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added
  · have same_added := congrArg Prod.snd site_q
    rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added
  · cases q with
    | start q => exact Or.inr ⟨q,address_q,site_q⟩
    | salt q => exact False.elim (prelude_site_not_start_advance70 q (by simpa only [← site_q,prefixPointSite36s,openingSlotSite36s] using site_added))
    | tree q => exact False.elim (forest_site_not_start_advance70 q (by simpa only [← site_q,prefixPointSite36s,openingSlotSite36s] using site_added))
    | tail q =>
      cases q with
      | row q =>
        have same_added := congrArg Prod.snd site_q
        rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added
      | query q =>
        cases q with
        | root q =>
          have same_added := congrArg Prod.snd site_q
          rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added
        | pair q j bound phase =>
          have same_added := congrArg Prod.snd site_q
          rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added
      | rho q =>
        have same_added := congrArg Prod.snd site_q
        rcases start_added with h | h <;> rw [h] at same_added <;> cases same_added

#print axioms native_start_origin70
end PTOP.AspisPrivacyCertificate62
