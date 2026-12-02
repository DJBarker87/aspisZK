import AspisPrivacyCertificate63_69hb
import AspisPrivacyCertificate63_69hd
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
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
/-- Tape selection in the FIXED inventory uses only actual producers and
actual hidden native consumers with coin-free ORIGINAL labels. The dynamic
coin-origin exclusion is discharged, not retained as a construction premise. -/
theorem common_tape_native_use_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) (i : Fin 28423216) :
    Sum.inl i ∈ commonInventory69 s0 store publish0 x u ↔
    SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i ∧
    ∃ e ∈ nativeHistory68 s0 store x u,
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ∧
      u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length e.1.2 ∧
      siteCoin69 (callSite36s e.1.1).2 = none := by
  rw [common_tape_selected_iff69]
  constructor
  · rintro ⟨producer_added,a,hidden_added,window_added,no_coin_added⟩
    have free_added := (hidden_coin_free_iff69 s0 store publish0 x u guard_added c2width_added
      a hidden_added (u (.inl i)) window_added).mp no_coin_added
    obtain ⟨v,member_added⟩ := hidden_log_mem64 _ _ _ hidden_added
    rw [sim_native_history68] at member_added
    obtain ⟨e,read_added,equality_added⟩ := List.mem_map.mp member_added
    have address_added : e.1.2 = a := congrArg Prod.fst equality_added
    have role_added := native_coin_kind69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added e read_added
    refine ⟨producer_added,e,read_added,?_,?_,?_⟩
    · rw [address_added]; exact hidden_added
    · rw [address_added]; exact window_added
    · rw [← role_added,address_added]; exact free_added
  · rintro ⟨producer_added,e,read_added,hidden_added,window_added,site_added⟩
    have role_added := native_coin_kind69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added e read_added
    refine ⟨producer_added,e.1.2,hidden_added,window_added,?_⟩
    exact (hidden_coin_free_iff69 s0 store publish0 x u guard_added c2width_added
      e.1.2 hidden_added (u (.inl i)) window_added).mpr (role_added.trans site_added)
#print axioms common_tape_native_use_iff69
end PTOP.AspisPrivacyCertificate62
