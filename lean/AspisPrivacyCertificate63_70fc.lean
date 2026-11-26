import AspisPrivacyCertificate63_70fb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- An actual native start/advance site has one of the original start/advance byte
kinds. All original point, source and rail attachments are supplied internally. -/
theorem native_start_advance_site_shape70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (a : (Occurrence33 × Bytes) × State) (member_added : a ∈ nativeHistory68 s0 store x u)
    (site_added : StartAdvanceSite70 (callSite36s a.1.1).2) :
    ∃ kind, StartAdvanceKind70 kind ∧ Shape35 s0.publicInput.pubBytes.length kind a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have public_added : s.publicInput = s0.publicInput := (withCoins_public50 s0 (jointCoins62 u)).1
  obtain ⟨precheck_added,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a member_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site_p,address_p⟩ := labelled_prelude_point36s H s store a.1.1.1 target reached_added a prelude_added
    exact False.elim (prelude_site_not_start_advance70 p (by rwa [site_p]))
  · rcases labelled_after_block36s H s a.1.1.1 target a after_added with block_added | block_added | block_added
    · obtain ⟨p,site_p,address_p⟩ := labelled_after_prefix_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
        a.1.1.1 target reached_added a after_added block_added
      refine ⟨prefixPointKind36s p,prefix_site_start_advance_kind70 p (by rwa [site_p]),?_⟩
      simpa only [address_p,public_added] using prefix_point_shape36s H s store _ p
    · obtain ⟨p,site_p,address_p⟩ := labelled_after_arith_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) a.1.1.1 target reached_added a after_added block_added
      refine ⟨arithPointKind36s p,arith_site_start_advance_kind70 p (by rwa [site_p]),?_⟩
      simpa only [address_p,public_added] using arith_point_shape36s H s store p
    · obtain ⟨p,site_p,address_p⟩ := labelled_after_opening_point36s s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
        a.1.1.1 target reached_added a after_added block_added
      refine ⟨openingSlotKind36s p,opening_site_start_advance_kind70 p (by rwa [site_p]),?_⟩
      simpa only [address_p,public_added] using opening_slot_shape36s H s store _ guard_added p

#print axioms native_start_advance_site_shape70
end PTOP.AspisPrivacyCertificate62
