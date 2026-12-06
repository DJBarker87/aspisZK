import AspisPrivacyCertificate63_70cr
import AspisPrivacyCertificate63_70cn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every root/current/sibling producer on an original folded q/4 path
is unselected. ADDED tree_added, payload_width_added and coordinates_added
are original readback attachments; the concrete stage supplies all three. -/
theorem native_folded_path_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (target : Store) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) pub)
    (d : PModel.Input)
    (tree_added : stage_added.op.tree = foldedEvents6 s0.publicInput (nativeHash68 s0 store x u) d 18)
    (payload_width_added : ∀ idx, (d.payload idx).length = 128)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      (∃ i : Fin 28427056, (nativeHistory68 s0 store x u)[i.val]? = some
        (((k.val,.opening,10+2*2^18+(PModel.offset 18 l+idx)),nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d .folded l idx),
          PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d l idx)) ∧
      nativeReader62 (nativeHistory68 s0 store x u) k.val .opening (10+2*2^18+(PModel.offset 18 l+idx)) =
        PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d l idx)
    (q : Nat) (query_added : q ∈ stage_added.received.queries) (l idx : Nat) (level_added : l ≤ 18)
    (coordinate_added : idx = (q/4)/2^l ∨ (l < 18 ∧ idx = siblingIndex8 ((q/4)/2^l)))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (address_added : a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d .folded l idx) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have bound_added : q/4 < 2^18 := by
    have := (queries_bound49 H s k.val target pub stage_added q query_added).1
    omega
  have index_added : idx < PModel.width 18 l := by
    rcases coordinate_added with rfl | ⟨lt_added,rfl⟩
    · by_cases root_added : l = 18
      · subst l
        simpa only [PModel.width,Nat.sub_self,Nat.pow_zero] using (show (q/4)/2^18 < 1 by omega)
      · exact (query_parent_boundsX (q/4) l bound_added (by omega)).1
    · exact sib_lt49 (q/4) l lt_added bound_added
  let child : (Occurrence33 × Bytes) × State :=
    (((k.val,.opening,10+2*2^18+(PModel.offset 18 l+idx)),nativeTreeAddress36s s0.publicInput H d .folded l idx),
      PModel.foldRow s0.publicInput (foldedHash6 H) d l idx)
  obtain ⟨⟨j,child_read_added⟩,_⟩ := coordinates_added l idx level_added index_added
  have child_site_added : callSite36s child.1.1 = (k.val,treeSite33 2 (PModel.offset 18 l+idx)) := by
    exact congrArg (fun v => (k.val,v)) (opening_tree_site36s _ (offset_lt49 _ _ level_added index_added))
  have shape_added := native_tree_shape70 s0.publicInput H d .folded l idx (payload_width_added idx)
  have class_added := native_tree_shape_class70 .folded l
  by_cases root_added : l = 18
  · exact native_original_nonleft_unselected70 s0 store publish0 x u guard_added c2width_added good_added
      .folded k.val l idx index_added (Or.inr ⟨root_added,by decide⟩) child
      (List.mem_of_getElem? child_read_added) child_site_added _ shape_added class_added i a read_added address_added
  · have lower_added : l < 18 := by omega
    have parent_bounds_added := (query_parent_boundsX (q/4) l bound_added lower_added).2.2.2
    let parent : (Occurrence33 × Bytes) × State :=
      (((k.val,.opening,10+2*2^18+(PModel.offset 18 (l+1)+((q/4)/2^l)/2)),
        nativeTreeAddress36s s0.publicInput H d .folded (l+1) (((q/4)/2^l)/2)),
        PModel.foldRow s0.publicInput (foldedHash6 H) d (l+1) (((q/4)/2^l)/2))
    obtain ⟨⟨j,parent_read_added⟩,_⟩ := coordinates_added (l+1) (((q/4)/2^l)/2) (by omega) parent_bounds_added
    apply native_original_parent_unselected70 s0 store publish0 x u guard_added c2width_added good_added
      .folded k.val l idx lower_added index_added child parent (List.mem_of_getElem? child_read_added)
      (List.mem_of_getElem? parent_read_added) child_site_added
    · have div_added : idx/2 = ((q/4)/2^l)/2 := by
        rcases coordinate_added with same_added | ⟨_,same_added⟩
        · omega
        · rw [same_added]
          exact sibling_div_two70 ((q/4)/2^l)
      rw [div_added]
      exact congrArg (fun v => (k.val,v)) (opening_tree_site36s _ (offset_lt49 _ _ (by omega) parent_bounds_added))
    · exact shape_added
    · exact class_added
    · exact published_replay_not_hidden70 s0 store publish0 x u k pub published_added _
        (native_folded_parent_replay70 s0 store x u k target pub stage_added d tree_added
          (fun l idx lb ib => (coordinates_added l idx lb ib).2) q query_added l lower_added)
    · exact read_added
    · exact address_added

#print axioms native_folded_path_unselected70
end PTOP.AspisPrivacyCertificate62
