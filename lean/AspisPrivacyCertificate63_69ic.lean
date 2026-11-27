import AspisPrivacyCertificate63_69hv
import AspisPrivacyCertificate63_69ib
import AspisPrivacyCertificate63_69ia
import AspisPrivacyCertificate63_69hz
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
/-- The original prelude graph supplies its actual point predecessor. -/
theorem prelude_source_site_exists69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) (site : Site33)
    (source_added : preludeSourceSite69 (preludePointSite36s p).2 = some site) :
    ∃ q, preludeAnswerSource69 p = some q ∧ preludePointSite36s q = ((preludePointSite36s p).1,site) := by
  have graph_added := prelude_source_site69 p
  rw [source_added,Option.map_some] at graph_added
  exact Option.map_eq_some_iff.mp graph_added

/-- Pure singleton-window membership transport. -/
theorem singleton_window_member69 {A : Type} (window : List A) (operand value : A)
    (window_added : window = [operand]) (value_added : value = operand) : value ∈ window := by
  rw [window_added]
  exact List.mem_singleton.mpr value_added

/-- EXACT prelude window-use criterion at a genuine physical producer.
Both directions attach the actual source, read and answer internally.
Only original Good/validity and local point/read/producer facts remain;
no operand equality or graph-supplier construction premise is retained. -/
theorem native_prelude_window_iff_site69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (p : PreludePoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (free_added : siteCoin69 (preludePointSite36s p).2 = none)
    (i : Fin 28427056) (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length
      (preludePointFrame36s p).address) ↔
      preludeSourceSite69 (preludePointSite36s p).2 = some (callSite36s e.1.1).2 ∧
      (callSite36s e.1.1).1 = (preludePointSite36s p).1 := by
  constructor
  · intro window_added
    obtain ⟨actual,index_added,source_added,attempt_added⟩ := native_prelude_window_producer_site69 s0 store
      publish0 x u guard_added precheck_added c2width_added good_added p i window_added free_added producer_added
    have same_added : actual = e := Option.some.inj (index_added.symm.trans read_added)
    subst actual
    exact ⟨source_added,attempt_added⟩
  · rintro ⟨source_added,attempt_added⟩
    obtain ⟨q,edge_added,label_added⟩ := prelude_source_site_exists69 p _ source_added
    obtain ⟨actual,actual_read_added,address_added,actual_label_added⟩ :=
      native_prelude_predecessor_label69 s0 store x u precheck_added p q edge_added
    have sites_added : callSite36s e.1.1 = callSite36s actual.1.1 := by
      rw [actual_label_added,label_added]
      exact Prod.ext attempt_added rfl
    have nonbinding_added : (callSite36s e.1.1).2 ≠ .poolBinding :=
      prelude_source_site_nonbinding69 _ _ source_added
    have values_added := native_nonbinding_site_value69 s0 store x u guard_added precheck_added c2width_added
      e actual (List.mem_of_getElem? read_added) actual_read_added sites_added nonbinding_added
    have hash_added : nativeHash68 s0 store x u (preludePointFrame36s q).address = actual.2 := by
      have native_added := eval_value63 (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store) actual actual_read_added
      change nativeHash68 s0 store x u actual.1.2 = actual.2 at native_added
      rw [address_added] at native_added
      exact native_added
    have value_added : u (.inl i) = nativeHash68 s0 store x u (preludePointFrame36s q).address :=
      (native_producer_value69 s0 store x u i (u (.inl i)) e producer_added read_added).symm.trans
        (values_added.trans hash_added.symm)
    exact singleton_window_member69 _ _ _
      (prelude_predecessor_window69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
        guard_added p q edge_added) value_added
#print axioms prelude_source_site_exists69
#print axioms singleton_window_member69
#print axioms native_prelude_window_iff_site69
end PTOP.AspisPrivacyCertificate62
