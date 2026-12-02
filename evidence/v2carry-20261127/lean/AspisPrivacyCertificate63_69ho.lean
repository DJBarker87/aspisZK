import AspisPrivacyCertificate63_69hl
import AspisPrivacyCertificate63_69hm
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Whole-domain sources attach simultaneously to their literal native
address and actual first-touch coordinate. The original source-domain
membership and public guard are the only ADDED local hypotheses. -/
theorem native_whole_producer_address69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (b : Bytes)
    (whole_added : b ∈ sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) :
    ∃ (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some e ∧ e.1.2 = b ∧
      SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (nativeHash68 s0 store x u b) i ∧
      u (.inl i) = nativeHash68 s0 store x u b := by
  obtain ⟨i,a,kind,touch_added,address_added,classifier_added,value_added⟩ :=
    source_whole_producer_address69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added b whole_added
  have producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (nativeHash68 s0 store x u b) i :=
    ⟨a,kind,touch_added,classifier_added,value_added⟩
  obtain ⟨e,read_added⟩ := native_producer_read69 s0 store x u i _ producer_added
  have native_address_added := native_touch_address69 s0 store x u i e a read_added touch_added
  exact ⟨i,e,read_added,native_address_added.symm.trans address_added,producer_added,value_added⟩
#print axioms native_whole_producer_address69
end PTOP.AspisPrivacyCertificate62
