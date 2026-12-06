import AspisPrivacyCertificate63_69je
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
/-- ALL opening row windows have EXACTLY their original predecessor site
at the actual producer coordinate. The actual source read, hash and answer
are supplied internally; no cross-run answer equality is assumed. -/
theorem native_opening_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : OpeningRowPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (openingPointAddress36s p)) ↔
      callSite36s e.1.1 = openingOperandSite69 p.rail.source.attempt p.row p.phase := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have safe_added := good_source_safe65 s0 store publish0 Dc67 x u good_added
  have operand_added := opening_row_operand_address69 (s := s) guard_added p
  constructor
  · intro window_added
    have address_added := (native_opening_row_window_producer_address69 s0 store publish0 x u guard_added good_added
      p i e read_added producer_added).mp window_added
    exact (native_opening_operand_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added p e
      (List.mem_of_getElem? read_added) address_added)
  · intro site_added
    obtain ⟨j,a,index_added,address_added,_,_⟩ := native_whole_producer_address69 s0 store x u
      guard_added (railOperandAddress69 H (OpeningFrame5.start s.variant p.rail.source.semanticState).address
        (openingRail35 p.rail.messages) p.row p.phase) operand_added.1
    have source_site_added := (native_opening_operand_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added p a
      (List.mem_of_getElem? index_added) address_added)
    have nonbinding_added : (callSite36s e.1.1).2 ≠ .poolBinding := by
      rw [site_added]
      exact opening_operand_site_nonbinding69 p
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e a (List.mem_of_getElem? read_added) (List.mem_of_getElem? index_added)
      (site_added.trans source_site_added.symm) nonbinding_added
    have hash_added := eval_value63 (nativeLabelHash36s H) (guarded33 s store) a
      (List.mem_of_getElem? index_added)
    change H a.1.2 = a.2 at hash_added
    rw [address_added] at hash_added
    exact singleton_window_member69 _ _ _
      (by simpa only [s,(withCoins_public50 s0 (jointCoins62 u)).1] using
        operand_added.2)
      ((native_producer_value69 s0 store x u i _ e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm))
#print axioms native_opening_window_iff_site69
end PTOP.AspisPrivacyCertificate62
