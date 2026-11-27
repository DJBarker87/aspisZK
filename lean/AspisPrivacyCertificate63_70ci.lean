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

/-- Every bounded tree coordinate has its symbolic native slot. -/
theorem tree_coordinate_slot70 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (tree : TreeFlavour36s) (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    (eval H (nativeTreeCode36s x d 18 tree)).1[PModel.offset 18 l+idx]? =
      some (nativeTreeAddress36s x H d tree l idx,PModel.foldRow x (treeBackend36s H tree) d l idx) := by
  cases l with
  | zero => simpa only [PModel.offset,Nat.zero_add] using native_tree_leaf_slot36s x H d tree 18 idx index_added
  | succ l => exact native_tree_node_slot36s x H d tree 18 l idx (by omega) index_added

/-- A publishing stage supplies one original folded input and every
literal opening-block coordinate, as well as its event, payload and salt
attachments. No successful-sampler or global stability premise is added. -/
theorem stage_folded_coordinates70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State),
      stage_added.op.tree = foldedEvents6 s.publicInput H d 18 ∧
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) ∧
      ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        (sourceOpening36s H s k target).1[10+2*2^18+(PModel.offset 18 l+idx)]? =
          some (nativeTreeAddress36s s.publicInput H d .folded l idx,
            PModel.foldRow s.publicInput (foldedHash6 H) d l idx) := by
  obtain ⟨d,word,ctx,seed,before,after,len_added,reads_added,payload_added,salt_added,_,tree_added⟩ :=
    opening_block49 H s k target pub stage_added
  refine ⟨d,word,ctx,seed,tree_added,payload_added,salt_added,?_⟩
  intro l idx lb ib
  have bound_added := offset_lt49 l idx lb ib
  have count_added := native_tree_count36s s.publicInput H d .folded 18
  change (eval H (foldedTreeCode6 s.publicInput d 18)).1.length = PModel.offset 18 19 at count_added
  rw [reads_added,List.getElem?_append_left (by rw [List.length_append,count_added]; omega),
    List.getElem?_append_right (by omega)]
  rw [show 10+2*2^18+(PModel.offset 18 l+idx)-before.length = PModel.offset 18 l+idx by omega]
  exact tree_coordinate_slot70 s.publicInput H d .folded l idx lb ib

#print axioms tree_coordinate_slot70
#print axioms stage_folded_coordinates70
end PTOP.AspisPrivacyCertificate62
