import AspisPrivacyCertificate63_69ik
import AspisPrivacyCertificate63_69im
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
/-- Both original forest operand families attach to the original native
site at EVERY actual read of that literal operand address. -/
theorem native_forest_operand_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : ForestPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = forestOperandAddress69 p) :
    callSite36s e.1.1 = forestOperandSite69 p := by
  by_cases leaf_added : p.level = 0
  · have index_added : p.index < 2^32 := by
      have bound_added := p.indexBound
      simp only [leaf_added,PModel.width,Nat.sub_zero] at bound_added
      omega
    have address_salt_added : e.1.2 = forestSaltAddress35 p.source.forest p.index := by
      simpa only [forestOperandAddress69,leaf_added,ite_true] using address_added
    simpa only [forestOperandSite69,leaf_added,ite_true] using
      native_forest_salt_site69 s store cut tape sigma guard_added precheck_added c2width_added
        p.source p.index index_added e read_added address_salt_added
  · have qp_added := forest_predecessor_point69 p leaf_added
    exact (native_forest_read_site69 s store cut tape sigma guard_added precheck_added c2width_added
      safe_added (forestPredecessor69 p leaf_added) e read_added (address_added.trans qp_added.1.symm)).trans qp_added.2

/-- Every designated forest predecessor site is nonbinding. -/
theorem forest_operand_site_nonbinding69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    (forestOperandSite69 p).2 ≠ .poolBinding := by
  simp only [forestOperandSite69,treeSite33]
  split_ifs <;> exact Site33.noConfusion

/-- ALL forest windows have EXACTLY their original predecessor site
at the actual producer coordinate. The actual source read, hash and answer
are supplied internally; no nonleaf restriction is retained. -/
theorem native_forest_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (i : Fin 28423216) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (forestPointAddress36s p)) ↔
      callSite36s e.1.1 = forestOperandSite69 p := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have safe_added := good_source_safe65 s0 store publish0 Dc67 x u good_added
  constructor
  · intro window_added
    have address_added := (native_forest_window_producer_address69 s0 store publish0 x u guard_added good_added
      p i e read_added producer_added).mp window_added
    exact (native_forest_operand_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added p e
      (List.mem_of_getElem? read_added) address_added)
  · intro site_added
    obtain ⟨j,a,index_added,address_added,_,_⟩ := native_whole_producer_address69 s0 store x u
      guard_added (forestOperandAddress69 p) (forest_operand_domain69 p)
    have source_site_added := (native_forest_operand_site69 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added p a
      (List.mem_of_getElem? index_added) address_added)
    have nonbinding_added : (callSite36s e.1.1).2 ≠ .poolBinding := by
      rw [site_added]
      exact forest_operand_site_nonbinding69 p
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e a (List.mem_of_getElem? read_added) (List.mem_of_getElem? index_added)
      (site_added.trans source_site_added.symm) nonbinding_added
    have hash_added := eval_value63 (nativeLabelHash36s H) (guarded33 s store) a
      (List.mem_of_getElem? index_added)
    change H a.1.2 = a.2 at hash_added
    rw [address_added] at hash_added
    exact singleton_window_member69 _ _ _
      (by simpa only [s,(withCoins_public50 s0 (jointCoins62 u)).1] using
        (forest_window_predecessor69 H s store _ guard_added p).1)
      ((native_producer_value69 s0 store x u i _ e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm))
#print axioms native_forest_operand_site69
#print axioms forest_operand_site_nonbinding69
#print axioms native_forest_window_iff_site69
end PTOP.AspisPrivacyCertificate62
