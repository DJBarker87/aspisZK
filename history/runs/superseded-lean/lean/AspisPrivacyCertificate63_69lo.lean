import AspisPrivacyCertificate63_69ln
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
/-- Every designated rho predecessor label is nonbinding. -/
theorem rho_operand_nonbinding69 (attempt row : Nat) (phase : Fin 3) :
    (rhoOperandSite69 attempt row phase).2 ≠ .poolBinding := by
  simp only [rhoOperandSite69]
  split_ifs <;> cases row <;> exact Site33.noConfusion

/-- Exact designated-window criterion at the ORIGINAL actual rho
producer coordinate. Domain, singleton, read, source label and answer
suppliers are discharged internally. -/
theorem native_rho_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : RhoPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (n : Nat) (selected_added : n ≤ 8)
    (state_added : p.state = advanceOrbit35 (nativeHash68 s0 store x u)
      (nativeHash68 s0 store x u (scannerRoot36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store p.source)) n)
    (i : Fin 28427056) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (rhoPointAddress36s p)) ↔
      callSite36s e.1.1 = rhoOperandSite69 p.source.attempt n p.phase := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have safe_added := good_source_safe65 s0 store publish0 Dc67 x u good_added
  obtain ⟨b,whole_added,window_added,label_added⟩ := rho_operand_read_site69 s store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added safe_added p n selected_added state_added
  have coordinate_added := native_whole_window_producer_address69 s0 store publish0 x u guard_added good_added
    _ _ whole_added window_added i e read_added producer_added
  constructor
  · intro member_added
    exact label_added e (List.mem_of_getElem? read_added) (coordinate_added.mp member_added)
  · intro producer_site_added
    obtain ⟨j,a,index_added,source_address_added,_,_⟩ := native_whole_producer_address69 s0 store x u
      guard_added b whole_added
    have source_site_added := label_added a (List.mem_of_getElem? index_added) source_address_added
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e a (List.mem_of_getElem? read_added) (List.mem_of_getElem? index_added)
      (producer_site_added.trans source_site_added.symm)
      (by rw [producer_site_added]; exact rho_operand_nonbinding69 p.source.attempt n p.phase)
    have hash_added := eval_value63 (nativeLabelHash36s H) (guarded33 s store) a (List.mem_of_getElem? index_added)
    change H a.1.2 = a.2 at hash_added
    rw [source_address_added] at hash_added
    exact singleton_window_member69 _ _ _ window_added
      ((native_producer_value69 s0 store x u i _ e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm))
#print axioms rho_operand_nonbinding69
#print axioms native_rho_window_iff_site69
end PTOP.AspisPrivacyCertificate62
