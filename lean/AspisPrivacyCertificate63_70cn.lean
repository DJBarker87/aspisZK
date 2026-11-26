import AspisPrivacyCertificate63_70cj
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

/-- Every original folded parent on the actual q/4 path occurs literally
in the carried ordered replay. ADDED tree_added and coordinates_added are
local original-input attachments, supplied by native_stage_folded_coordinates70. -/
theorem native_folded_parent_replay70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8) (target : Store)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) pub)
    (d : PModel.Input)
    (tree_added : stage_added.op.tree = foldedEvents6 s0.publicInput (nativeHash68 s0 store x u) d 18)
    (coordinates_added : ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      nativeReader62 (nativeHistory68 s0 store x u) k.val .opening (10+2*2^18+(PModel.offset 18 l+idx)) =
        PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d l idx)
    (q : Nat) (query_added : q ∈ stage_added.received.queries) (r : Nat) (level_added : r < 18) :
    (nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d .folded (r+1) (((q/4)/2^r)/2),
      PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d (r+1) (((q/4)/2^r)/2)) ∈
    replayLogX s0.publicInput pub s0.variant ((nativeHash68 s0 store x u) s0.publicInput.pubBytes) (u (.inr (k,.nonce)))
      (nativeReader62 (nativeHistory68 s0 store x u) k.val)
      (nativeReader62 (nativeHistory68 s0 store x u) k.val) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let es := (body27 H (attemptInput27 H s k.val target) (attemptData7 (backbone21 s).data k.val target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
  let opening := QueryOpening8.mk q (openingData8 es .C1 q) (openingData8 es .C2 q) (openingData8 es .folded (q/4))
  have opening_added : opening ∈ pub.openings := by
    rw [pub_openings47 H s k.val target pub stage_added]
    exact List.mem_map.mpr ⟨q,query_added,rfl⟩
  apply queryPath_replay70 _ pub _ _ _ _ _ opening opening_added
  apply Or.inr
  apply Or.inr
  have bound_added : q/4 < 2^18 := by
    have := (queries_bound49 H s k.val target pub stage_added q query_added).1
    omega
  have tree_original_added : stage_added.op.tree = foldedEvents6 s.publicInput H d 18 := tree_added
  obtain ⟨_,leaves_added,nodes_added⟩ := PTOP.ComposeReadback49P.folded_events49 H s k.val target pub stage_added d tree_original_added
  have shape_added := openingData8_eq49 es .folded (q/4) bound_added
    ⟨0x72,d.payload (q/4),d.salt (q/4),PModel.leafWord s.publicInput (foldedHash6 H) d (q/4)⟩
    (fun l idx => PModel.foldRow s.publicInput (foldedHash6 H) d l idx) (leaves_added (q/4) bound_added)
    (tree_nodes49 es .folded s.publicInput (foldedHash6 H) d 0x72 leaves_added nodes_added)
  change _ ∈ pathReadsX _ _ _ _ (openingData8 es .folded (q/4))
  rw [shape_added]
  apply List.mem_cons_of_mem
  apply parent_tree_contains70 _ _ .opening (10+2*2^18) H d .folded (q/4) bound_added _ r level_added
  intro l idx lb ib
  simpa only [Nat.add_assoc,treeBackend36s,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using
    coordinates_added l idx lb ib

#print axioms native_folded_parent_replay70
end PTOP.AspisPrivacyCertificate62
