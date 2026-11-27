import AspisPrivacyCertificate63_70fw
import AspisPrivacyCertificate63_70fr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeCollision30P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33


/-- Missing replay attachment identified by the coordinate assembly: a
whole-kind native read returning a carried whole-kind replay answer has the
same address as that replay entry. No exposure or stability premise remains. -/
theorem native_replay_whole_answer_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ nativeHistory68 s0 store x u)
    (kind : Kind35) (whole : WholeKind30)
    (shape_added : Shape35 s0.publicInput.pubBytes.length kind a.1.2)
    (whole_added : wholeKind35 kind = some whole)
    (e : Bytes × State)
    (replay_added : e ∈ replayLogX s0.publicInput pub s0.variant
      (nativeHash68 s0 store x u s0.publicInput.pubBytes) (u (.inr (k,.nonce)))
      (nativeReader62 (nativeHistory68 s0 store x u) k.val)
      (nativeReader62 (nativeHistory68 s0 store x u) k.val))
    (replay_kind : Kind35) (replay_whole : WholeKind30)
    (replay_shape_added : Shape35 s0.publicInput.pubBytes.length replay_kind e.1)
    (replay_whole_added : wholeKind35 replay_kind = some replay_whole)
    (answer_added : a.2 = e.2) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have replay_s : e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes)
      (s.data k.val).coins.1 (nativeReader62 (nativeHistory68 s0 store x u) k.val)
      (nativeReader62 (nativeHistory68 s0 store x u) k.val) := by
    simpa only [s,H,withCoins_coins50,coinsOf50,jointCoins62,
      (withCoins_public50 s0 (jointCoins62 u)).1,(withCoins_public50 s0 (jointCoins62 u)).2] using replay_added
  obtain ⟨faithful_added,member_added⟩ := native_replay63 s store H k.val pub published_added e replay_s
  obtain ⟨b,read_b,pair_b⟩ := List.mem_map.mp member_added
  have domain_b := native_classified_domain70 s0 store x u b read_b replay_kind replay_whole
    (by rw [show b.1.2 = e.1 from congrArg Prod.fst pair_b]; exact replay_shape_added) replay_whole_added
  have domain_e : e.1 ∈ sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) := by
    rwa [show b.1.2 = e.1 from congrArg Prod.fst pair_b] at domain_b
  have address_added := native_classified_value_key70 s0 store publish0 x u guard_added good_added
    a read_added kind whole shape_added whole_added e.1 domain_e (answer_added.trans faithful_added.symm)
  rw [address_added]
  exact published_replay_not_hidden70 s0 store publish0 x u k pub published_added e replay_added

#print axioms native_replay_whole_answer_public70
end PTOP.AspisPrivacyCertificate62
