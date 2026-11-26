import AspisPrivacyCertificate63_69gw
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Exact global reduction with ALL actual producer eligibility and coin
selection comparisons supplied. The displayed hidden-window-use comparison
is still OPEN; this theorem does not assume or assert that comparison. -/
theorem common_compatible_hidden_use_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    GoodCompatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) ↔
    ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
      classMap62 s0 store x u = classMap62 s0 store x v →
      (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
        j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
      ∀ i : Fin 28427056, SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i →
      ((∃ a, hiddenRead64 s0.publicInput.pubBytes
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
        u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a ∧
        ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u)
          (withCoins50 s0 (jointCoins62 u)) store a (u (.inl i)) cn) ↔
       (∃ a, hiddenRead64 s0.publicInput.pubBytes
        (sim62 s0 store publish0 (sharedHash62 s0 store x) v) a ∧
        v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a ∧
        ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x v)
          (withCoins50 s0 (jointCoins62 v)) store a (v (.inl i)) cn)) := by
  rw [common_compatible_tape_iff69 s0 store publish0 precheck_added]
  constructor
  · intro tape_added x u v left_good_added right_good_added class_added overlap_added i
    apply (common_tape_use_iff69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added i).mp
    simpa only [commonInventory69,taggedClosedInventory65,coinFillClosure_tape65] using
      tape_added x u v left_good_added right_good_added class_added overlap_added i
  · intro use_added x u v left_good_added right_good_added class_added overlap_added i
    have selected_added := (common_tape_use_iff69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added i).mpr
      (use_added x u v left_good_added right_good_added class_added overlap_added i)
    simpa only [commonInventory69,taggedClosedInventory65,coinFillClosure_tape65] using selected_added
#print axioms common_compatible_hidden_use_iff69
end PTOP.AspisPrivacyCertificate62
