import CoverSelectedSumcheck
import V1PrefixFreshness

/-! Freshness of the early semantic absorbs, using the actual byte grammar.
These replace the arithmetic-only width argument when programming rows2..14. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeSeparation34P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode treeBodyCode3 c2Code3 preludeCode

/-- Prelude constructors never have a semantic absorb kind. -/
theorem extra_ne_semantic_kind (f : ExtraFrame) (j : Nat) :
    extraKind35 f ≠ semanticKind35 j := by
  unfold semanticKind35
  split_ifs <;> cases f <;> simp [extraKind35] <;> split <;> simp

/-- This covers early as well as arithmetic semantic absorbs. -/
theorem prelude_before_semantic (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (d : AttemptData) (H : Hash) :
    BeforeSemanticRow 0 (eval H (preludeProgram14m d x)).1 := by
  intro j hj hb s tag payload width av hav
  rw [preludeProgram14m,preludeCode_eval] at hav
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hav
  have op := prelude_operands ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
    d.available d.store f hf
  have op' : PublicOperands35 x f := by cases f <;> exact op
  exact different_kinds35 x.pubBytes.length (public_guard35 x guard).1
    (extraKind35 f) (semanticKind35 j) _ _ (extra_shape35 x guard f op')
    (semantic_shape35 _ s j tag payload hb width) (extra_ne_semantic_kind f j)

/-- The actual two prefix leaf widths (480 and128), and parent width65,
are disjoint from every protocol-shaped semantic absorb. -/
theorem tree_before_semantic (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (tree : TreeFlavour36s) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 →
      (d.payload i).length = 480 ∨ (d.payload i).length = 128) :
    BeforeSemanticRow 0 (eval H (nativeTreeCode36s x d height tree)).1 := by
  intro j hj hb s tag payload pw av hav he
  have widths : payload.length = 32 ∨ payload.length = 0 ∨ payload.length = 896 ∨
      payload.length = 3712 ∨ payload.length = 928 := by
    rw [pw]
    unfold semanticPayloadWidth35
    split_ifs <;> tauto
  obtain ⟨l,hl,i,hi,rfl⟩ := native_tree_member36s x H d tree height av hav
  have len := congrArg List.length he
  cases l with
  | zero =>
    have leafWidth := width i hi
    change (saltedLeafAddress (treeTag36s tree) (d.payload i) (d.salt i)).length =
      (semanticAbsorbAddress s j tag payload).length at len
    rw [leaf_length34,semantic_length35] at len
    omega
  | succ l =>
    simp only [nativeTreeAddress36s,AspisRR.Repaired.frameAddress,nodeAddress,
      List.length_append,bytes_length,List.length_singleton,semantic_length35] at len
    omega

/-- C1's semantic start is also a different address kind. -/
theorem c1_before_semantic (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (H : Hash) (d : PModel.Input) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length = 480) :
    BeforeSemanticRow 0 (eval H (treeCode x d height)).1 := by
  intro j hj hb s tag payload pw av hav
  rw [tree_body_prefix35] at hav
  rcases List.mem_append.mp hav with hm | hm
  · exact tree_before_semantic x H d .c1 height (fun i hi => Or.inl (width i hi))
      j hj hb s tag payload pw av hm
  · simp only [List.mem_singleton] at hm
    subst av
    apply different_kinds35 x.pubBytes.length (public_guard35 x guard).1
      .semanticStart (semanticKind35 j) _ _ (semantic_start_shape35 x _)
      (semantic_shape35 _ s j tag payload hb pw)
    unfold semanticKind35
    split_ifs <;> intro equal <;> cases equal

/-- Earlier steps cannot hit later absorbs, even when both payloads are empty. -/
theorem step_before_next (x : AspisRR.Public) (H : Hash) (state : State)
    (r : Nat) (tag : Fin 256) (payload : Bytes) (bound : r < 27) :
    BeforeSemanticRow (r+1) (eval H (stepCode3 x state r tag payload)).1 := by
  intro j hj hb s tag' payload' width av hav he
  simp only [stepCode3,eval,List.mem_cons,List.not_mem_nil,or_false] at hav
  rcases hav with rfl | rfl | rfl
  · have row := semantic_row35 state s r j tag tag' payload payload' (by omega) (by omega) he
    omega
  · have len := congrArg List.length he
    simp only [AspisRR.Repaired.frameAddress,challengeInput,List.length_append,
      bytes_length,List.length_singleton,semantic_length35] at len
    omega
  · have len := congrArg List.length he
    simp only [AspisRR.Repaired.frameAddress,advanceInput,List.length_append,
      bytes_length,List.length_singleton,semantic_length35] at len
    omega

end ManySpend.Cover
end
#print axioms ManySpend.Cover.extra_ne_semantic_kind
#print axioms ManySpend.Cover.prelude_before_semantic
#print axioms ManySpend.Cover.tree_before_semantic
#print axioms ManySpend.Cover.c1_before_semantic
#print axioms ManySpend.Cover.step_before_next
