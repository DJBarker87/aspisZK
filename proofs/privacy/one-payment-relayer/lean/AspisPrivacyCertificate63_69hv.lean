import AspisPrivacyCertificate63_69hk
import AspisPrivacyCertificate63_69hj
import AspisPrivacyCertificate63_69hr
import AspisPrivacyCertificate63_69ht
import AspisPrivacyCertificate63_69hu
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
/-- A producer used by a coin-free prelude window has the exact predecessor
label at its OWN actual physical index. Source-domain, labelled-read and
uniqueness attachments are discharged. ADDED point/window/producer facts
are local to the original consumer; Good and validity remain original. -/
theorem native_prelude_window_producer_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : PreludePoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (i : Fin 28423216)
    (window_added : u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (preludePointFrame36s p).address)
    (free_added : siteCoin69 (preludePointSite36s p).2 = none)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    ∃ e, (nativeHistory68 s0 store x u)[i.val]? = some e ∧
      preludeSourceSite69 (preludePointSite36s p).2 = some (callSite36s e.1.1).2 ∧
      (callSite36s e.1.1).1 = (preludePointSite36s p).1 := by
  obtain ⟨q,source_added,attempt_added,value_added⟩ :=
    prelude_window_predecessor69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      guard_added p (u (.inl i)) window_added free_added
  have domain_added := prelude_predecessor_whole69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added p q source_added
  obtain ⟨source,read_added,address_added,label_added⟩ :=
    native_prelude_predecessor_label69 s0 store x u precheck_added p q source_added
  have whole_added : source.1.2 ∈ sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) := by
    rw [address_added]; exact domain_added
  have nonstatement_added : (callSite36s source.1.1).2 ≠ .statement := by
    rw [label_added]; exact prelude_predecessor_nonstatement69 p q source_added
  have source_producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (nativeHash68 s0 store x u source.1.2) i := by
    rw [address_added]
    simpa only [value_added] using producer_added
  obtain ⟨e,index_added,site_added⟩ := native_source_coordinate_site69 s0 store publish0 x u
    guard_added precheck_added c2width_added good_added source read_added whole_added nonstatement_added i source_producer_added
  have predecessor_label_added := site_added.trans label_added
  have graph_added := prelude_source_site69 p
  rw [source_added,Option.map_some] at graph_added
  have predecessor_added := option_pair_source69 _ _ _ _ graph_added
  refine ⟨e,index_added,?_,?_⟩
  · rw [predecessor_label_added]
    exact predecessor_added
  · rw [predecessor_label_added]
    exact attempt_added
#print axioms native_prelude_window_producer_site69
end PTOP.AspisPrivacyCertificate62
