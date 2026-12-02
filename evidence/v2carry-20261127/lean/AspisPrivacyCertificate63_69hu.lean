import AspisPrivacyCertificate63_69ho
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
/-- A producer of an actual whole source's answer has that source's native
site at its OWN physical coordinate. Exact source domain, read, nonstatement
and producer antecedents are ADDED local facts. The original Good event
supplies uniqueness; no source address or selected-answer equality is assumed. -/
theorem native_source_coordinate_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (source : (Occurrence33 × Bytes) × State)
    (read_added : source ∈ nativeHistory68 s0 store x u)
    (whole_added : source.1.2 ∈ sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)))
    (nonstatement_added : (callSite36s source.1.1).2 ≠ .statement)
    (i : Fin 28423216)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (nativeHash68 s0 store x u source.1.2) i) :
    ∃ e, (nativeHistory68 s0 store x u)[i.val]? = some e ∧ callSite36s e.1.1 = callSite36s source.1.1 := by
  obtain ⟨j,e,index_added,address_added,producer_j_added,_⟩ :=
    native_whole_producer_address69 s0 store x u guard_added source.1.2 whole_added
  have same_added : i = j := source_producer_unique65 (withCoins50 s0 (jointCoins62 u)) store
    (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) _ i j producer_added producer_j_added
  subst j
  refine ⟨e,index_added,?_⟩
  rcases distinct_history_sites68 s0 store publish0 x u guard_added precheck_added c2width_added good_added
      e source (List.mem_of_getElem? index_added) read_added address_added with same_site_added | shared_added
  · exact same_site_added
  · exact False.elim (nonstatement_added shared_added.2)
#print axioms native_source_coordinate_site69
end PTOP.AspisPrivacyCertificate62
