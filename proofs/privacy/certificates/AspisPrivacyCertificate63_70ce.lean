import AspisPrivacyCertificate63_70cd
import AspisPrivacyCertificate63_70bp
import AspisPrivacyCertificate63_70bq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every C2 parent of a published query occurs at its exact ORIGINAL
address in the carried ordered replay. This supplies the previously open
source/replay attachment, without Good or global stability. -/
theorem native_c2_parent_replay70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) pub)
    (q : Nat) (query_added : q ∈ stage_added.received.queries)
    (r : Nat) (level_added : r < 18) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
    (nativeTreeAddress36s s.publicInput H d .c2 (r+1) ((q/2^r)/2),
      PModel.foldRow s.publicInput (Semantic.c2Hash H) d (r+1) ((q/2^r)/2)) ∈
    replayLogX s0.publicInput pub s0.variant (H s0.publicInput.pubBytes) (u (.inr (k,.nonce)))
      (nativeReader62 (nativeHistory68 s0 store x u) k.val)
      (nativeReader62 (nativeHistory68 s0 store x u) k.val) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  let es := (body27 H (attemptInput27 H s k.val target) (attemptData7 (backbone21 s).data k.val target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
  let opening := QueryOpening8.mk q (openingData8 es .C1 q) (openingData8 es .C2 q) (openingData8 es .folded (q/4))
  have opening_added : opening ∈ pub.openings := by
    rw [pub_openings47 H s k.val target pub stage_added]
    exact List.mem_map.mpr ⟨q,query_added,rfl⟩
  apply queryPath_replay70 _ pub _ _ _ _ _ opening opening_added
  apply Or.inr
  apply Or.inl
  have bound_added := (queries_bound49 H s k.val target pub stage_added q query_added).1
  obtain ⟨_,leaves_added,nodes_added⟩ := c2_events49 H s k.val target pub stage_added
  have shape_added := openingData8_eq49 es .C2 q bound_added
    ⟨0xf1,d.payload q,d.salt q,PModel.leafWord s.publicInput (Semantic.c2Hash H) d q⟩
    (fun l idx => PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx) (leaves_added q bound_added)
    (tree_nodes49 es .C2 s.publicInput (Semantic.c2Hash H) d 0xf1 leaves_added nodes_added)
  change _ ∈ pathReadsX _ _ _ _ (openingData8 es .C2 q)
  rw [shape_added]
  apply List.mem_cons_of_mem
  apply parent_tree_contains70 _ _ .prefixTranscript (2*2^18+6) H d .c2 q bound_added _ r level_added
  intro l idx lb ib
  simpa only [Nat.zero_add,Nat.add_assoc,treeBackend36s,s,H,d,(withCoins_public50 s0 (jointCoins62 u)).1] using
    (native_stage_c2_coordinate70 s0 store x u k.val target precheck_added reached_added pub stage_added l idx lb ib).2

#print axioms native_c2_parent_replay70
end PTOP.AspisPrivacyCertificate62
