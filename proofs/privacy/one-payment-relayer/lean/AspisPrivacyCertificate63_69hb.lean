import AspisPrivacyCertificate63_69ha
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
/-- Actual nonstatement native windows with coin-designated kinds have
an exact coin origin. Read-class and entropy/fill relations are supplied. -/
theorem native_coin_window_origin69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (nonshared_added : e.1.2 ≠ s.publicInput.pubBytes) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length e.1.2)
    (coin_kind_added : kindCoinRole65 (kindOf35 s.publicInput.pubBytes.length e.1.2) ≠ none) :
    ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut tape sigma) s store e.1.2 w cn := by
  rcases labelled_read_class57 s store cut tape sigma guard_added c2width_added e read_added with
    shared_added | class_added
  · exact False.elim (nonshared_added shared_added)
  · exact read_class_coin_origin69 s store cut tape sigma guard_added e.1.2 class_added w window_added coin_kind_added

/-- On every actual hidden read, the dynamic no-coin-origin test is
EXACTLY the static designated-kind test. No Good or comparison premise. -/
theorem hidden_coin_free_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (a : Bytes) (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a) (w : State)
    (window_added : w ∈ windows56 s0.publicInput.pubBytes.length a) :
    (¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) store a w cn) ↔
      kindCoinRole65 (kindOf35 s0.publicInput.pubBytes.length a) = none := by
  constructor
  · intro no_coin_added
    by_contra kind_added
    obtain ⟨v,member_added⟩ := hidden_log_mem64 _ _ _ hidden_added
    rw [sim_native_history68] at member_added
    obtain ⟨e,read_added,equality_added⟩ := List.mem_map.mp member_added
    have address_added : e.1.2 = a := congrArg Prod.fst equality_added
    have origin_added := native_coin_window_origin69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added c2width_added e read_added
      (by rw [address_added]; exact hidden_added.1) w
      (by rw [address_added]; exact window_added) (by rw [address_added]; exact kind_added)
    rw [address_added] at origin_added
    exact no_coin_added origin_added
  · intro kind_added
    have absent_added := coin_read_absent65 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) store guard_added a kind_added
    rintro ⟨cn,origin_added⟩
    exact absent_added ⟨w,cn,origin_added⟩
#print axioms native_coin_window_origin69
#print axioms hidden_coin_free_iff69
end PTOP.AspisPrivacyCertificate62
