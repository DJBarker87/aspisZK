import AspisPrivacyCertificate63_69la
import AspisPrivacyCertificate63_69li
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every original scanner squeeze is an actual native read with its original site and answer. -/
theorem query_squeeze_read69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : ScannedAttempt36s (sourceHash35 s store cut tape sigma) s store)
    (i : Nat) (bound_added : i < 8) :
    ∃ e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1,
      callSite36s e.1.1 = (p.attempt,.queryPair i 0) ∧
      e.2 = sourceHash35 s store cut tape sigma (OpeningFrame5.squeeze
        (advanceOrbit35 (sourceHash35 s store cut tape sigma)
          (sourceHash35 s store cut tape sigma (scannerRoot36s (sourceHash35 s store cut tape sigma) s store p)) i)).address := by
  let H := sourceHash35 s store cut tape sigma
  let addr := (OpeningFrame5.squeeze (advanceOrbit35 H (H (scannerRoot36s H s store p)) i)).address
  have slot_added := query_pair_slot36s H (scannerQuery36s H s store p).1 (scannerQuery36s H s store p).2 i bound_added false
  have member_added : (addr,H addr) ∈ (eval H (queryCode5 (scannerQuery36s H s store p).1
      (scannerQuery36s H s store p).2)).1 := List.mem_of_getElem? slot_added
  have native_added := query_reached_reads35 H s store p.attempt p.target precheck_added p.reached
    p.material p.context p.seed p.semanticState p.opened p.weights p.word
    (of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1) p.weightsReceipt p.evaluationReceipt
    (addr,H addr) member_added
  rw [labelled_guarded_native36s] at native_added
  obtain ⟨e,read_added,erased_added⟩ := List.mem_map.mp native_added
  have address_added : e.1.2 = addr := congrArg Prod.fst erased_added
  have site_added := native_query_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
    safe_added (.pair p i bound_added false) e read_added address_added
  exact ⟨e,read_added,site_added,congrArg Prod.snd erased_added⟩

/-- Matched original scans have equal squeeze orbits under ONLY the original native endpoints. -/
theorem native_scanner_squeezes69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (p : ScannedAttempt36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (q : ScannedAttempt36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) store)
    (attempt_added : p.attempt = q.attempt) (i : Nat) (bound_added : i < 8) :
    nativeHash68 s0 store x u (OpeningFrame5.squeeze (advanceOrbit35 (nativeHash68 s0 store x u)
      (nativeHash68 s0 store x u (scannerRoot36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store p)) i)).address =
    nativeHash68 s0 store x v (OpeningFrame5.squeeze (advanceOrbit35 (nativeHash68 s0 store x v)
      (nativeHash68 s0 store x v (scannerRoot36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) store q)) i)).address := by
  obtain ⟨a,left_read_added,left_site_added,left_value_added⟩ := query_squeeze_read69
    (withCoins50 s0 (jointCoins62 u)) store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
    (good_source_safe65 s0 store publish0 Dc67 x u left_good_added) p i bound_added
  obtain ⟨b,right_read_added,right_site_added,right_value_added⟩ := query_squeeze_read69
    (withCoins50 s0 (jointCoins62 v)) store (cut38 store) (fun t => v (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
    (good_source_safe65 s0 store publish0 Dc67 x v right_good_added) q i bound_added
  have values_added := native_decoded_site_pair69 s0 store x publish0 u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added a b left_read_added right_read_added
    (left_site_added.trans ((congrArg (fun k => (k,Site33.queryPair i 0)) attempt_added).trans right_site_added.symm))
    (by rw [left_site_added]; rfl) (by rw [left_site_added]; exact Site33.noConfusion)
  exact left_value_added.symm.trans (values_added.trans right_value_added)
#print axioms query_squeeze_read69
#print axioms native_scanner_squeezes69
end PTOP.AspisPrivacyCertificate62
