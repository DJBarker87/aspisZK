import V1FreshRows
import ComposeCheckZeroC1Lengths

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeSeparation34P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode treeBodyCode3 c2Code3 preludeCode

theorem later_semantic_kinds (j : Nat) (hj : 15 ≤ j) :
    semanticKind35 j = .semRound ∨ semanticKind35 j = .semClaims ∨ semanticKind35 j = .semEndpoint := by
  simp only [semanticKind35,if_neg (by omega : j ≠ 2),if_neg (by omega : ¬j < 14),
    if_neg (by omega : j ≠ 14)]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem later_semantic_width (j : Nat) (hj : 15 ≤ j) : 896 ≤ semanticPayloadWidth35 j := by
  simp only [semanticPayloadWidth35,if_neg (by omega : j ≠ 2),if_neg (by omega : ¬j < 14),
    if_neg (by omega : j ≠ 14)]
  split <;> try omega
  split <;> omega

/-- All prelude constructors are disjoint from protocol-shaped arithmetic
absorbs, including public-length-dependent frames. -/
theorem prelude_before_arithmetic (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (d : AttemptData) (H : Hash) :
    BeforeSemanticRow 15 (eval H (preludeProgram14m d x)).1 := by
  intro j hj hb s tag payload width av hav
  rw [preludeProgram14m,preludeCode_eval] at hav
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hav
  have op := prelude_operands ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
    d.available d.store f hf
  have op' : PublicOperands35 x f := by cases f <;> exact op
  apply different_kinds35 x.pubBytes.length (public_guard35 x guard).1
    (extraKind35 f) (semanticKind35 j) _ _ (extra_shape35 x guard f op')
    (semantic_shape35 _ s j tag payload hb width)
  rcases later_semantic_kinds j hj with he | he | he <;> rw [he]
  all_goals cases f <;> simp_all [extraKind35]
  all_goals split <;> simp_all

/-- The two prefix trees have short leaves; their full height remains
symbolic. The generic bound also handles either native tree flavour. -/
theorem tree_before_arithmetic (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (tree : TreeFlavour36s) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length ≤ 480) :
    BeforeSemanticRow 15 (eval H (nativeTreeCode36s x d height tree)).1 := by
  intro j hj hb s tag payload pw av hav he
  obtain ⟨l,hl,i,hi,rfl⟩ := native_tree_member36s x H d tree height av hav
  have large : 896 ≤ payload.length := pw ▸ later_semantic_width j hj
  have len := congrArg List.length he
  cases l with
  | zero =>
    have small := width i hi
    change (saltedLeafAddress (treeTag36s tree) (d.payload i) (d.salt i)).length =
      (semanticAbsorbAddress s j tag payload).length at len
    rw [leaf_length34,semantic_length35] at len
    omega
  | succ l =>
    simp only [nativeTreeAddress36s,AspisRR.Repaired.frameAddress,nodeAddress,
      List.length_append,bytes_length,List.length_singleton,semantic_length35] at len
    omega

theorem c1_before_arithmetic (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (H : Hash) (d : PModel.Input) (height : Nat)
    (width : ∀ i, i < PModel.width height 0 → (d.payload i).length ≤ 480) :
    BeforeSemanticRow 15 (eval H (treeCode x d height)).1 := by
  intro j hj hb s tag payload pw av hav
  rw [tree_body_prefix35] at hav
  rcases List.mem_append.mp hav with hm | hm
  · exact tree_before_arithmetic x H d .c1 height width j hj hb s tag payload pw av hm
  · simp only [List.mem_singleton] at hm
    subst av
    apply different_kinds35 x.pubBytes.length (public_guard35 x guard).1
      .semanticStart (semanticKind35 j) _ _ (semantic_start_shape35 x _)
      (semantic_shape35 _ s j tag payload hb pw)
    rcases later_semantic_kinds j hj with he | he | he <;> simp [he]

#print axioms later_semantic_kinds
#print axioms later_semantic_width
#print axioms prelude_before_arithmetic
#print axioms tree_before_arithmetic
#print axioms c1_before_arithmetic
end V1Close
