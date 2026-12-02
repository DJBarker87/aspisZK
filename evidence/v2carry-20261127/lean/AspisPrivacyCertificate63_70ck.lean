import AspisPrivacyCertificate63_70ch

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

/-- EVERY C2 path current/sibling producer, including its root, is
unselected at a reached publishing stage. Original source forest bounds,
right-child exclusions and root attachments are supplied internally. -/
theorem native_c2_path_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (target : Store) (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) pub)
    (q : Nat) (query_added : q ∈ stage_added.received.queries) (l idx : Nat) (level_added : l ≤ 18)
    (coordinate_added : idx = q/2^l ∨ (l < 18 ∧ idx = siblingIndex8 (q/2^l)))
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (address_added : a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u)
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target).coins.1)
        stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 (withCoins50 s0 (jointCoins62 u))).encodeC2 (restrictReady stage_added.ready))) .c2 l idx) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have bound_added := (queries_bound49 H s k.val target pub stage_added q query_added).1
  have index_added : idx < PModel.width 18 l := by
    rcases coordinate_added with rfl | ⟨lt_added,rfl⟩
    · by_cases root_added : l = 18
      · subst l
        simpa only [PModel.width,Nat.sub_self,Nat.pow_zero] using
          (show q/2^18 < 1 by omega)
      · exact (query_parent_boundsX q l bound_added (by omega)).1
    · exact sib_lt49 q l lt_added bound_added
  obtain ⟨f,fi,ft,fa⟩ := native_stage_c2_forest70 s0 store x u guard_added c2width_added k.val target
    precheck_added reached_added pub stage_added
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1)
    stage_added.ready stage_added.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  change f.input = d at fi
  let p : ForestPoint36s H s store (sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store))) := ⟨f,l,level_added,idx,index_added⟩
  have forest_address_added : a.1.2 = forestPointAddress36s p := by
    rw [address_added]
    change nativeTreeAddress36s s.publicInput H d .c2 l idx = _
    rw [←fi,←ft]
    exact native_tree_address36s s.publicInput H f.input f.tree f.forest 18 f.tag f.payload f.salt
      l level_added idx index_added
  by_cases root_added : l = 18
  · exact native_nonleft_forest_unselected70 s0 store publish0 x u guard_added c2width_added good_added
      i a read_added p forest_address_added (Or.inr ⟨root_added,by change f.tree ≠ .c1; rw [ft]; decide⟩)
  · by_cases odd_added : idx % 2 = 1
    · exact native_nonleft_forest_unselected70 s0 store publish0 x u guard_added c2width_added good_added
        i a read_added p forest_address_added (Or.inl odd_added)
    · have left_added : idx = 2*((q/2^l)/2) := by
        rcases coordinate_added with same_added | ⟨_,same_added⟩
        · omega
        · simp only [siblingIndex8] at same_added
          split_ifs at same_added <;> omega
      rw [left_added] at address_added
      exact native_c2_left_path_unselected70 s0 store publish0 x u guard_added c2width_added good_added
        k target precheck_added reached_added pub published_added stage_added q query_added l (by omega) i a read_added address_added

#print axioms native_c2_path_unselected70

/-- The original native publication carries the actual C2 root. This is a
Stage27 readback with no Glob38, output-comparison or stability premise. -/
theorem stage_c2_root_value70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    pub.roots.2.1 = PModel.foldRow s.publicInput (Semantic.c2Hash H)
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) 18 0 := by
  have roots_added := congrArg (fun p : Publication => p.roots.2.1) stage_added.publication
  change pub.roots.2.1 = rootData8 ((body27 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree) .C2 at roots_added
  exact roots_added.trans (PTOP.ComposeReadback49P.c2_events49 H s k target pub stage_added).1

#print axioms stage_c2_root_value70
/-- Exact C2 opening readback in publication order, including duplicate
queries. Only the original publishing stage is retained as attachment. -/
theorem stage_c2_openings70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
    pub.openings.map (fun o => o.c2) = pub.queries.map (fun q =>
      TreeOpening8.mk .C2 q ⟨0xf1,d.payload q,d.salt q,PModel.leafWord s.publicInput (Semantic.c2Hash H) d q⟩
        ((List.range 18).map fun l => PModel.foldRow s.publicInput (Semantic.c2Hash H) d l (siblingIndex8 (q/2^l)))) := by
  intro d
  let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
  rw [pub_openings47 H s k target pub stage_added,pub_queries47 H s k target pub stage_added]
  simp only [List.map_map]
  apply List.map_congr_left
  intro q query_added
  have bound_added := (queries_bound49 H s k target pub stage_added q query_added).1
  obtain ⟨_,leaves_added,nodes_added⟩ := PTOP.ComposeReadback49P.c2_events49 H s k target pub stage_added
  exact openingData8_eq49 es .C2 q bound_added _ _ (leaves_added q bound_added)
    (tree_nodes49 es .C2 s.publicInput (Semantic.c2Hash H) d 0xf1 leaves_added nodes_added)

#print axioms stage_c2_openings70
end PTOP.AspisPrivacyCertificate62
