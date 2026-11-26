import ComposeCheckZeroPrefixLengths

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired AspisRR.Fixed
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PModel.foldRow treeBodyCode3 treeCode

theorem c1_body_reads_not_short (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length = 480) :
    ∀ av ∈ (eval H (treeBodyCode3 x d height)).1, av.1.length ≠ 33 ∧ av.1.length ≠ 39 := by
  intro av hav
  change av ∈ (eval H (nativeTreeCode36s x d height .c1)).1 at hav
  obtain ⟨l,hl,i,hi,he⟩ := native_tree_member36s x H d .c1 height av hav
  subst av
  cases l with
  | zero =>
    have hw := width i hi
    change (saltedLeafAddress 0x71 (d.payload i) (d.salt i)).length ≠ 33 ∧
      (saltedLeafAddress 0x71 (d.payload i) (d.salt i)).length ≠ 39
    rw [ComposeSeparation34P.leaf_length34,hw]
    omega
  | succ l =>
    simp only [nativeTreeAddress36s,AspisRR.Repaired.frameAddress,nodeAddress,
      List.length_append,bytes_length,List.length_singleton]
    omega

theorem c1_reads_not_short (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length = 480) :
    ∀ av ∈ (eval H (treeCode x d height)).1, av.1.length ≠ 33 ∧ av.1.length ≠ 39 := by
  intro av hav
  rw [tree_body_prefix35] at hav
  rcases List.mem_append.mp hav with hv | hv
  · exact c1_body_reads_not_short x H d height width av hv
  · simp only [List.mem_singleton] at hv
    subst av
    have hl := (start_lengths35 x (PModel.foldRow x H d height 0) zero 0).1
    change (semanticStartAddress x (PModel.foldRow x H d height 0)).length ≠ 33 ∧
      (semanticStartAddress x (PModel.foldRow x H d height 0)).length ≠ 39
    omega

theorem programmed_c1_unchanged (x : AspisRR.Public) (H K : Hash) (d : PModel.Input) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length = 480)
    (unchanged : ∀ b, b.length ≠ 33 → b.length ≠ 39 → K b = H b) :
    eval K (treeCode x d height) = eval H (treeCode x d height) := by
  apply eval_agree8
  intro av hav
  obtain ⟨h33,h39⟩ := c1_reads_not_short x H d height width av hav
  exact unchanged av.1 h33 h39

#print axioms c1_body_reads_not_short
#print axioms c1_reads_not_short
#print axioms programmed_c1_unchanged
end PTOP.ComposeCheckZero
end
