import AspisPrivacyCertificate63_70bu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- A selected nonroot forest producer has an actual hidden ORIGINAL
native read at its parent site. All class, shape and site attachments are
supplied internally from the inventory and original source classification. -/
theorem native_selected_parent_site70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p) (nonroot_added : p.level < 18) :
    ∃ e ∈ nativeHistory68 s0 store x u,
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ∧
      callSite36s e.1.1 = (p.source.source.attempt,
        treeSite33 (treeNumber36s p.source.tree) (PModel.offset 18 (p.level+1)+p.index/2)) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have value_added := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
    (labelled_source_read36s H s store a (List.mem_of_getElem? read_added))
  rw [address_added,native_selected_value70 s0 store publish0 x u i a read_added selected_added] at value_added
  change H (forestPointAddress36s p) = u (.inl i) at value_added
  obtain ⟨_,b,hidden_added,window_added,coinfree_added⟩ := (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
  have value_window : H (forestPointAddress36s p) ∈ windows56 s0.publicInput.pubBytes.length b := by
    rwa [value_added]
  obtain ⟨precheck_added,class_added⟩ := native_hidden_read_class70 s0 store publish0 x u guard_added c2width_added b hidden_added
  have consumer_added := forest_read_class_consumer70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p b class_added value_window
    (by change ¬∃ cn, CoinReadOrigin65 H s store b (H (forestPointAddress36s p)) cn; rwa [value_added])
  have parent_shape_added := forest_nonroot_consumer_shape70 H s store _ p nonroot_added b consumer_added
  obtain ⟨value,logged_added⟩ := hidden_log_mem64 _ _ b hidden_added
  rw [sim_native_history68] at logged_added
  obtain ⟨e,member_added,pair_added⟩ := List.mem_map.mp logged_added
  have consumer_address : e.1.2 = b := congrArg Prod.fst pair_added
  obtain ⟨q,q_address,q_site⟩ := source_tree_read_point70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added c2width_added e member_added .parent
    (by rwa [consumer_address]) rfl
  have keys := forest_window_key70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added (good_source_safe65 s0 store publish0 Dc67 x u good_added) p q
    (by rw [q_address,consumer_address]; exact value_window)
  have twice_added := keys.2.2.2
  have index_eq : q.index = p.index/2 := by omega
  refine ⟨e,member_added,by rwa [consumer_address],?_⟩
  rw [← q_site]
  simp only [forestPointSite36s,← keys.1,← keys.2.1,keys.2.2.1,index_eq]

#print axioms native_selected_parent_site70
end PTOP.AspisPrivacyCertificate62
