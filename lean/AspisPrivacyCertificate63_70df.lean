import AspisPrivacyCertificate63_70de

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate56aP PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

def openingProjection70 (tree : TreeFlavour36s) (o : QueryOpening8) : TreeOpening8 :=
  match tree with | .c1 => o.c1 | .c2 => o.c2 | .folded => o.folded

def publicationTree70 : TreeFlavour36s → Tree
  | .c1 => .C1 | .c2 => .C2 | .folded => .folded

def openingPosition70 (tree : TreeFlavour36s) (q : Nat) : Nat :=
  if tree = .folded then q/4 else q

def nativeOpening70 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (tree : TreeFlavour36s) (q : Nat) : TreeOpening8 :=
  let idx := openingPosition70 tree q
  TreeOpening8.mk (publicationTree70 tree) idx
    ⟨treeTag36s tree,d.payload idx,d.salt idx,PModel.leafWord x (treeBackend36s H tree) d idx⟩
    ((List.range 18).map fun l => PModel.foldRow x (treeBackend36s H tree) d l (siblingIndex8 (idx/2^l)))

/-- Original ordered opening projections supply each original leaf in the
literal replay, with folded q/4 indexing and all repeated queries retained. -/
theorem original_leaf_replay70 (x : AspisRR.Public) (H : Hash) (pub : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc tr : Block33 → Nat → State)
    (d : PModel.Input) (tree : TreeFlavour36s)
    (projection_added : pub.openings.map (openingProjection70 tree) = pub.queries.map (nativeOpening70 x H d tree))
    (q : Nat) (query_added : q ∈ pub.queries) :
    (nativeTreeAddress36s x H d tree 0 (openingPosition70 tree q),
      PModel.leafWord x (treeBackend36s H tree) d (openingPosition70 tree q)) ∈
      replayLogX x pub variant pv nonce tc tr := by
  obtain ⟨o,member_added,opening_added⟩ := opening_projection_member70 pub _ _ projection_added q query_added
  have leaves_added := query_leaf_replay70 x pub variant pv nonce tc tr o member_added
  cases tree with
  | c1 =>
    change o.c1 = _ at opening_added
    rw [opening_added] at leaves_added
    exact leaves_added.1
  | c2 =>
    change o.c2 = _ at opening_added
    rw [opening_added] at leaves_added
    exact leaves_added.2.1
  | folded =>
    change o.folded = _ at opening_added
    rw [opening_added] at leaves_added
    exact leaves_added.2.2

/-- The original forward site of a tree coordinate, for all three flavours. -/
theorem tree_coordinate_site70 (tree : TreeFlavour36s) (n : Nat)
    (bound_added : n < PModel.offset 18 19) :
    site33 (treeCoordinate70 tree n).1 (treeCoordinate70 tree n).2 = treeSite33 (treeNumber36s tree) n := by
  cases tree with
  | c1 => exact prefix_c1_site36s n bound_added
  | c2 => exact prefix_c2_site36s n bound_added
  | folded => exact opening_tree_site36s n bound_added

/-- Publishing salt exclusion from an original ordered opening projection
and its original bounded leaf read. ADDED projection/slot/width attachments
are local readback facts; no hidden-consumer, source-forest, stable-extension
or output-equality premise remains. -/
theorem native_published_tree_salt70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (d : PModel.Input) (tree : TreeFlavour36s)
    (projection_added : pub.openings.map (openingProjection70 tree) =
      pub.queries.map (nativeOpening70 s0.publicInput (nativeHash68 s0 store x u) d tree))
    (q : Nat) (query_added : q ∈ pub.queries)
    (index_added : openingPosition70 tree q < PModel.width 18 0)
    (width_added : (d.payload (openingPosition70 tree q)).length = if tree = .c1 then 480 else 128)
    (j : Fin 28427056)
    (leaf_slot_added : (nativeHistory68 s0 store x u)[j.val]? = some
      (((k.val,(treeCoordinate70 tree (openingPosition70 tree q)).1,
          (treeCoordinate70 tree (openingPosition70 tree q)).2),
        nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d tree 0 (openingPosition70 tree q)),
        PModel.foldRow s0.publicInput (treeBackend36s (nativeHash68 s0 store x u) tree) d 0 (openingPosition70 tree q)))
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (salt_shape_added : Shape35 s0.publicInput.pubBytes.length .salt a.1.2)
    (salt_value_added : a.2 = d.salt (openingPosition70 tree q)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  have public_added := published_replay_not_hidden70 s0 store publish0 x u k pub published_added _
    (original_leaf_replay70 s0.publicInput (nativeHash68 s0 store x u) pub s0.variant _ _ _ _
      d tree projection_added q query_added)
  apply native_public_tree_leaf_salt70 s0 store publish0 x u guard_added c2width_added good_added
    tree d k.val (openingPosition70 tree q) index_added width_added _
    (List.mem_of_getElem? leaf_slot_added) _ rfl public_added i a read_added salt_shape_added salt_value_added
  apply congrArg (fun site => (k.val,site))
  apply tree_coordinate_site70
  simpa only [PModel.offset,Nat.zero_add] using offset_lt49 0 (openingPosition70 tree q) (by omega) index_added

#print axioms original_leaf_replay70
#print axioms tree_coordinate_site70
#print axioms native_published_tree_salt70
end PTOP.AspisPrivacyCertificate62
