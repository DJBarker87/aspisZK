import AspisPrivacyCertificate63_70ce
import AspisPrivacyCertificate63_70cf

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

/-- Every left-child producer on a published C2 query path is unselected.
The actual source forest, native parent entry and its literal carried-replay
address are supplied internally. There is no added stability hypothesis. -/
theorem native_c2_left_path_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (q : Nat) (query_added : q ∈ stage_added.received.queries) (r : Nat) (level_added : r < 18)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (address_added : a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u)
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target).coins.1)
        stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 (withCoins50 s0 (jointCoins62 u))).encodeC2 (restrictReady stage_added.ready))) .c2 r (2*((q/2^r)/2))) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have bound_added := (PTOP.ComposeReadback49cP.queries_bound49 H s k.val target pub stage_added q query_added).1
  have bounds_added := query_parent_boundsX q r bound_added level_added
  obtain ⟨f,fi,ft,fa⟩ := native_stage_c2_forest70 s0 store x u guard_added c2width_added k.val target
    precheck_added reached_added pub stage_added
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1)
    stage_added.ready stage_added.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  change f.input = d at fi
  let p : ForestPoint36s H s store (sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store))) := ⟨f,r,by omega,2*((q/2^r)/2),bounds_added.2.1⟩
  have forest_address_added : a.1.2 = forestPointAddress36s p := by
    rw [address_added]
    change nativeTreeAddress36s s.publicInput H d .c2 r (2*((q/2^r)/2)) = _
    rw [←fi,←ft]
    exact native_tree_address36s s.publicInput H f.input f.tree f.forest 18 f.tag f.payload f.salt
      r (by omega) p.index p.indexBound
  obtain ⟨⟨j,parent_read_added⟩,_⟩ := native_stage_c2_coordinate70 s0 store x u k.val target precheck_added
    reached_added pub stage_added (r+1) ((q/2^r)/2) (by omega) bounds_added.2.2.2
  let parent : (Occurrence33 × Bytes) × State :=
    (((k.val,.prefixTranscript,2*2^18+6+(PModel.offset 18 (r+1)+(q/2^r)/2)),
      nativeTreeAddress36s s.publicInput H d .c2 (r+1) ((q/2^r)/2)),
      PModel.foldRow s.publicInput (Semantic.c2Hash H) d (r+1) ((q/2^r)/2))
  apply native_public_parent_unselected70 s0 store publish0 x u guard_added c2width_added good_added i a read_added
    p forest_address_added level_added parent (List.mem_of_getElem? parent_read_added)
  · change (k.val,site33 .prefixTranscript (2*2^18+6+(PModel.offset 18 (r+1)+(q/2^r)/2))) =
      (f.source.attempt,treeSite33 (treeNumber36s f.tree) (PModel.offset 18 (r+1)+(2*((q/2^r)/2))/2))
    rw [fa,ft]
    change (k.val,site33 .prefixTranscript (2*2^18+6+(PModel.offset 18 (r+1)+(q/2^r)/2))) =
      (k.val,treeSite33 1 (PModel.offset 18 (r+1)+(2*((q/2^r)/2))/2))
    rw [show (2*((q/2^r)/2))/2 = (q/2^r)/2 by omega]
    rw [prefix_c2_site36s _ (offset_lt49 _ _ (by omega) bounds_added.2.2.2)]
  · exact published_replay_not_hidden70 s0 store publish0 x u k pub published_added _
      (native_c2_parent_replay70 s0 store x u k target precheck_added reached_added pub stage_added q query_added r level_added)

#print axioms native_c2_left_path_unselected70
end PTOP.AspisPrivacyCertificate62
