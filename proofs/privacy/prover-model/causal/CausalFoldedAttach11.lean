import CausalPublishingShape11

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

/-- The retained folded builder is the very builder read by the opening stage. -/
theorem closed_opening_tree11 {C : Type} (a : Arith5 C) (m : Material5)
    (x : Public) (H : Hash) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (hs : (closedOpening6 a m x H variant state attempt ctx seed).cut = .success) :
    let op := closedOpening6 a m x H variant state attempt ctx seed
    ∃ d, op.tree = foldedEvents6 x H d 18 ∧
      op.start.length = 1 ∧ op.first.length = 3 ∧ op.saltReads.length = 2*2^18 := by
  unfold closedOpening6 at hs ⊢
  try dsimp only at hs ⊢
  split at hs
  · simp_all [emptyOpening6]
  · try simp_all only [ite_false]
    try dsimp only at hs ⊢
    split at hs
    · simp_all
    · try simp_all only
      try dsimp only at hs ⊢
      split at hs
      · simp_all
      · try simp_all only
        try dsimp only at hs ⊢
        split at hs
        · simp_all
        · try simp_all only
          refine ⟨_,rfl,?_,?_,?_⟩
          · rfl
          · rfl
          · simp only [reads,List.length_map,saltTrace_length3]

/-- No implicit zero defaults in this retained tree at an in-range position. -/
theorem closed_folded_defaults11 {C : Type} (a : Arith5 C) (m : Material5)
    (x : Public) (H : Hash) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (hs : (closedOpening6 a m x H variant state attempt ctx seed).cut = .success) :
    let op := closedOpening6 a m x H variant state attempt ctx seed
    ∀ i, i < 2^18 →
      (∃ leaf, leafData8 op.tree .folded i = some leaf) ∧
      (∀ l, l < 18 → ∃ v, nodeData8 op.tree .folded l (siblingIndex8 (i/2^l)) = some v) := by
  intro op
  obtain ⟨d,hd,_,_,_⟩ := closed_opening_tree11 a m x H variant state attempt ctx seed hs
  change op.tree = foldedEvents6 x H d 18 at hd
  intro i hi
  constructor
  · exact ⟨_,by rw [hd]; exact folded_retained_leaf11 x H d 18 i (by simpa [PModel.width] using hi)⟩
  · intro l hl
    have hb := path_sibling_bound9 18 l i hl hi
    cases l with
    | zero =>
      rw [hd]
      simp only [nodeData8,folded_retained_leaf11 x H d 18 _ hb,Option.map_some]
      exact ⟨_,rfl⟩
    | succ l => exact ⟨_,by rw [hd]; exact folded_retained_node11 x H d 18 l _ (by omega) hb⟩

/-- Project the builder equation while height is symbolic. -/
theorem folded_trace11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (eval H (foldedTreeCode6 x d h)).1 = sreads x (foldedEvents6 x H d h) := by
  rw [foldedTreeCode6_eval]

/-- Exact local prefix before folded leaves, including every binding/salt pair. -/
theorem closed_opening_block11 {C : Type} (a : Arith5 C) (m : Material5)
    (x : Public) (H : Hash) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (hs : (closedOpening6 a m x H variant state attempt ctx seed).cut = .success) :
    let op := closedOpening6 a m x H variant state attempt ctx seed
    ∃ d before after, op.tree = foldedEvents6 x H d 18 ∧
      before.length = 10+2*2^18 ∧
      op.reads x = before ++ (eval H (foldedTreeCode6 x d 18)).1 ++ after := by
  intro op
  obtain ⟨d,hd,hstart,hfirst,hsalt⟩ := closed_opening_tree11 a m x H variant state attempt ctx seed hs
  change op.tree = foldedEvents6 x H d 18 at hd
  change op.start.length = 1 at hstart
  change op.first.length = 3 at hfirst
  change op.saltReads.length = 2*2^18 at hsalt
  let before := op.start ++ op.first.flatMap Block5.reads ++ op.saltReads
  let after := (op.second.map Block5.reads).getD [] ++
    (op.queries.map QueryReceipt5.reads).getD [] ++ (op.rho.map Block5.reads).getD []
  refine ⟨d,before,after,hd,?_,?_⟩
  · have hf : (op.first.flatMap Block5.reads).length = 3*op.first.length := by
      induction op.first with
      | nil => simp
      | cons b bs ih => simp only [List.flatMap_cons,List.length_append,blockReads5_length,List.length_cons]; omega
    change (op.start ++ op.first.flatMap Block5.reads ++ op.saltReads).length = _
    simp only [List.length_append,hf,hstart,hfirst,hsalt]
  · rw [folded_trace11,← hd]
    simp only [OpeningResult6.reads,before,after,List.append_assoc]

#print axioms folded_trace11
#print axioms closed_opening_tree11
#print axioms closed_folded_defaults11
#print axioms closed_opening_block11
end PVSim.Causal
end
