import AspisPrivacyCertificate63_69ka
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
attribute [local irreducible] sourceHash35 guarded33 sim62 semanticStartOperandAddress69 semanticRoot36s sourceC1Forest36s PModel.offset treeSite33
/-- Semantic START's designated C1-root label is nonbinding. -/
theorem semantic_start_operand_nonbinding69 (attempt : Nat) :
    ((attempt,treeSite33 0 (PModel.offset 18 18)) : Nat × Site33).2 ≠ .poolBinding := by
  unfold treeSite33
  split_ifs <;> exact Site33.noConfusion

/-- Exact producer-site criterion for an ORIGINAL semantic START window.
Its C1 root, domain, actual producer read and native label are supplied. -/
theorem native_semantic_start_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : SemanticRail36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (semanticRoot36s p)) ↔
      callSite36s e.1.1 = (p.attempt,treeSite33 0 (PModel.offset 18 18)) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have safe_added := good_source_safe65 s0 store publish0 Dc67 x u good_added
  obtain ⟨q,address_added,site_added,whole_added⟩ := semantic_start_operand_point69 s store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added p
  rw [address_added] at whole_added
  have window_added : windows56 s0.publicInput.pubBytes.length (semanticRoot36s p) =
      [H (semanticStartOperandAddress69 p)] := semantic_start_window69 (s := s) (H := H) guard_added p
  have coordinate_added := native_whole_window_producer_address69 s0 store publish0 x u guard_added good_added
    _ _ whole_added window_added i e read_added producer_added
  have label_added (a : (Occurrence33 × Bytes) × State)
      (member_added : a ∈ nativeHistory68 s0 store x u)
      (addr_added : a.1.2 = semanticStartOperandAddress69 p) :
      callSite36s a.1.1 = (p.attempt,treeSite33 0 (PModel.offset 18 18)) := by
    exact (native_forest_read_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added q a member_added
      (addr_added.trans address_added.symm)).trans site_added
  constructor
  · intro member_added
    exact label_added e (List.mem_of_getElem? read_added) (coordinate_added.mp member_added)
  · intro producer_site_added
    obtain ⟨j,a,index_added,source_address_added,_,_⟩ := native_whole_producer_address69 s0 store x u
      guard_added (semanticStartOperandAddress69 p) whole_added
    have source_site_added := label_added a (List.mem_of_getElem? index_added) source_address_added
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e a (List.mem_of_getElem? read_added) (List.mem_of_getElem? index_added)
      (producer_site_added.trans source_site_added.symm)
      (by rw [producer_site_added]; exact semantic_start_operand_nonbinding69 p.attempt)
    have hash_added := eval_value63 (nativeLabelHash36s H) (guarded33 s store) a (List.mem_of_getElem? index_added)
    change H a.1.2 = a.2 at hash_added
    rw [source_address_added] at hash_added
    exact singleton_window_member69 _ _ _ window_added
      ((native_producer_value69 s0 store x u i _ e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm))
#print axioms semantic_start_operand_nonbinding69
#print axioms native_semantic_start_window_iff_site69
end PTOP.AspisPrivacyCertificate62
