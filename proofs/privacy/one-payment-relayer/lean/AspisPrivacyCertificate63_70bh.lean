import AspisPrivacyCertificate63_70bf
import AspisPrivacyCertificate63_70bg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- A native root producer whose digest is the published C1 root cannot be
selected. ADDED published_root_added attaches that literal reader value to
the publication; no equality of two runs or stability premise is retained. -/
theorem native_published_root_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p) (root_added : p.level = 18)
    (published_root_added : nativeHash68 s0 store x u (forestPointAddress36s p) = pub.roots.1) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have value_added := eval_value65 H (honestCallGuarded21 s store) (a.1.2,a.2)
    (labelled_source_read36s H s store a (List.mem_of_getElem? read_added))
  rw [address_added,native_selected_value70 s0 store publish0 x u i a read_added selected_added] at value_added
  change H (forestPointAddress36s p) = u (.inl i) at value_added
  obtain ⟨_,b,hidden_added,window_added,coinfree_added⟩ := (common_tape_selected_iff69 s0 store publish0 x u i).mp selected_added
  obtain ⟨precheck_added,class_added⟩ := native_hidden_read_class70 s0 store publish0 x u guard_added c2width_added b hidden_added
  have address_eq := forest_root_consumer_address70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p root_added b class_added
    (by change H (forestPointAddress36s p) ∈ windows56 s0.publicInput.pubBytes.length b; rwa [value_added])
    (by change ¬∃ cn, CoinReadOrigin65 H s store b (H (forestPointAddress36s p)) cn; rwa [value_added])
  change b = semanticStartAddress s0.publicInput (H (forestPointAddress36s p)) at address_eq
  change H (forestPointAddress36s p) = pub.roots.1 at published_root_added
  rw [published_root_added] at address_eq
  rw [address_eq] at hidden_added
  exact published_root_not_hidden70 s0 store publish0 x u k pub published_added hidden_added

#print axioms native_published_root_unselected70
end PTOP.AspisPrivacyCertificate62
