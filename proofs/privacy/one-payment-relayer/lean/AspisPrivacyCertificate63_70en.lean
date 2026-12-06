import AspisPrivacyCertificate63_70el

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Every tape coordinate equal to a public absorb answer is unselected
when both of its phase addresses are carried publicly. The original source
point, value and phase-public facts are explicit local attachments. -/
theorem native_absorb_value_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216)
    (p : AbsorbPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (value_added : nativeHash68 s0 store x u (absorbPointAddress70 p) = u (.inl i))
    (squeeze_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (challengeInput (nativeHash68 s0 store x u (absorbPointAddress70 p))))
    (advance_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (advanceInput (nativeHash68 s0 store x u (absorbPointAddress70 p)))) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨_,b,hidden_added,window_added,coinfree_added⟩ := (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
  obtain ⟨precheck_added,class_added⟩ := native_hidden_read_class70 s0 store publish0 x u guard_added c2width_added b hidden_added
  have consumer_added := absorb_read_class_consumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p b class_added
    (by change nativeHash68 s0 store x u (absorbPointAddress70 p) ∈ windows56 s0.publicInput.pubBytes.length b
        rwa [value_added])
    (by change ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store b
          (nativeHash68 s0 store x u (absorbPointAddress70 p)) cn
        rwa [value_added])
  rcases consumer_added with same_added | same_added
  · exact squeeze_public_added (same_added ▸ hidden_added)
  · exact advance_public_added (same_added ▸ hidden_added)

#print axioms native_absorb_value_unselected70
end PTOP.AspisPrivacyCertificate62
