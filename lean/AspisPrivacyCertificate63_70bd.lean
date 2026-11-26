import AspisPrivacyCertificate63_70bc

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

/-- EVERY selected native forest producer has a hidden consumer that is
exactly its own left-child parent or its own C1 semantic start. The inventory
supplies the hidden read and coin-free tag; Good supplies original source
safety. No global stability or publishing-output hypothesis is used. -/
theorem native_selected_forest_consumer70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (address_added : a.1.2 = forestPointAddress36s p) :
    ∃ b, hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) b ∧
      ForestConsumer70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
        (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
          (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) p b := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have value_added := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
    (labelled_source_read36s H s store a (List.mem_of_getElem? read_added))
  rw [address_added,native_selected_value70 s0 store publish0 x u i a read_added selected_added] at value_added
  change H (forestPointAddress36s p) = u (.inl i) at value_added
  obtain ⟨_,b,hidden_added,window_added,coinfree_added⟩ := (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
  obtain ⟨v,log_added⟩ := hidden_log_mem64 _ _ b hidden_added
  rw [sim_native_history68] at log_added
  obtain ⟨e,member_added,pair_added⟩ := List.mem_map.mp log_added
  have consumer_address : e.1.2 = b := congrArg Prod.fst pair_added
  have precheck_added := (labelled_guarded_read_attempt36s H s store e member_added).1
  have class_added := labelled_read_class57 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added c2width_added e member_added
  rcases class_added with shared_added | class_added
  · exact False.elim (hidden_added.1 (consumer_address.symm.trans shared_added))
  · refine ⟨b,hidden_added,?_⟩
    rw [consumer_address] at class_added
    apply forest_read_class_consumer70 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)) guard_added precheck_added
      (good_source_safe65 s0 store publish0 Dc67 x u good_added) p b class_added
    · change H (forestPointAddress36s p) ∈ windows56 s0.publicInput.pubBytes.length b
      rwa [value_added]
    · change ¬∃ cn, CoinReadOrigin65 H s store b (H (forestPointAddress36s p)) cn
      rwa [value_added]

#print axioms native_selected_forest_consumer70
end PTOP.AspisPrivacyCertificate62
