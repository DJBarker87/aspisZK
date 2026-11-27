import AspisPrivacyCertificate63_69lo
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
/-- Complete actual rho window transport under the ORIGINAL
Good/class/overlap relation. Original point/producer facts are local;
actual source-label and answer suppliers are all discharged internally.
No exposure or publication equality is asserted. -/
theorem native_rho_window_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (p : RhoPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (q : RhoPoint36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) store)
    (consumer_label_added : rhoPointSite36s p = rhoPointSite36s q)
    (i : Fin 28427056)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length (rhoPointAddress36s p)) ↔
    (v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length (rhoPointAddress36s q)) := by
  have attempts_added : p.source.attempt = q.source.attempt := congrArg Prod.fst consumer_label_added
  have phases_added : p.phase = q.phase := Fin.ext (Site33.opening.inj (congrArg Prod.snd consumer_label_added)).2
  obtain ⟨n,selected_added,left_state_added,right_state_added⟩ := native_rho_selected_orbit_pair69
    s0 store publish0 x u v guard_added precheck_added c2width_added left_good_added right_good_added
    class_added overlap_added p q attempts_added
  have producer_right_added := (native_producer_same_class69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added i).mp producer_added
  obtain ⟨left,left_read_added⟩ := native_producer_read69 s0 store x u i _ producer_added
  obtain ⟨right,right_read_added⟩ := native_producer_read69 s0 store x v i _ producer_right_added
  have labels_added := native_history_labels69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added
  have at_added := congrArg (fun es : List Occurrence33 => es[i.val]?) labels_added
  simp only [List.getElem?_map,left_read_added,right_read_added,Option.map_some] at at_added
  have source_labels_added := congrArg callSite36s (Option.some.inj at_added)
  rw [native_rho_window_iff_site69 s0 store publish0 x u guard_added precheck_added c2width_added
      left_good_added p n selected_added left_state_added i left left_read_added producer_added,
    native_rho_window_iff_site69 s0 store publish0 x v guard_added precheck_added c2width_added
      right_good_added q n selected_added right_state_added i right right_read_added producer_right_added]
  rw [attempts_added,phases_added,← source_labels_added]
#print axioms native_rho_window_pair69
end PTOP.AspisPrivacyCertificate62
