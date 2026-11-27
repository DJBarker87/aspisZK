import AspisMerkleLevelTransition

/-! Symbolic parent-prefix invariant for the actual merged_level_loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

@[simp] theorem runLevel_nil (fuel : Nat) (nodes : Bytes) :
    runLevel fuel [] nodes = .done (some ([],nodes)) := by cases fuel <;> rfl

theorem levelHead_tail_ordered (H : Oracle) (live tail : Live) (nodes remaining : Bytes)
    (parent : Nat × State) (ordered : (live.map Prod.fst).Pairwise (· < ·))
    (step : levelHead H live nodes = some (parent,tail,remaining)) :
    (tail.map Prod.fst).Pairwise (· < ·) := by
  cases live with
  | nil => simp [levelHead] at step
  | cons head rest =>
    rcases head with ⟨i,v⟩
    simp only [List.map_cons, List.pairwise_cons] at ordered
    cases rest with
    | nil =>
      simp only [levelHead, Bool.false_eq_true, ↓reduceIte] at step
      cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;> simp [hd] at step
      rcases step with ⟨rfl,rfl,rfl⟩
      simp
    | cons head rest =>
      rcases head with ⟨j,u⟩
      by_cases both : paired i j
      · simp only [levelHead, both, decide_true, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero, Option.some.injEq, Prod.mk.injEq] at step
        rcases step with ⟨rfl,rfl,rfl⟩
        exact (List.pairwise_cons.mp ordered.2).2
      · simp only [levelHead, both, decide_false, Bool.false_eq_true, ↓reduceIte] at step
        cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;> simp [hd] at step
        rcases step with ⟨rfl,rfl,rfl⟩
        exact ordered.2

theorem runLevel_head_pending (fuel : Nat) (H : Oracle) (idx : Indices)
    (cur : Digests) (n i : Nat) (index : U32) (nodes : Bytes) (active : i < n) :
    (eval H (runLevel (fuel+1) (pendingLive idx cur n i index) nodes)).2 =
      match levelHead H (pendingLive idx cur n i index) nodes with
      | none => none
      | some (parent, tail, remaining) =>
        ((eval H (runLevel fuel tail remaining)).2).map
          (fun out => (parent::out.1, out.2)) := by
  rw [pendingLive_single idx cur n i index active]
  exact runLevel_head fuel H index.val (stateOf cur.val[i]!) _ nodes

/-- Full symbolic level-loop invariant. The previous output prefix is arbitrary;
cur remains the immutable input buffer, including entries consumed before i. -/
theorem level_loop_model (fuel : Nat) (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (inputBound : i.val ≤ n.val) (bound : n.val ≤ 22)
    (enoughFuel : n.val-i.val ≤ fuel) (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevel fuel (pendingLive idx cur n.val i.val index)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none => ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level_loop
        (dig H) () idx cur nxt n slot at_
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) w i index =
        .ok (none,idx',nxt')
    | some (out,remaining) => ∃ idx' nxt' w' at',
        aspis_r1_cost_probe.multiproof.merged_level_loop
          (dig H) () idx cur nxt n slot at_
          (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) w i index =
          .ok (some (w',at'),idx',nxt') ∧
        livePrefix idx' nxt' w'.val = livePrefix idx nxt w.val ++ out ∧
        w'.val = w.val+out.length ∧ w'.val ≤ 22 ∧ at'.val ≤ slot.val.length ∧
        remaining = (slot.val.map byteOf).drop at'.val := by
  induction fuel generalizing idx nxt at_ w i index with
  | zero =>
    have finished : n.val ≤ i.val := by omega
    simp only [runLevel, eval]
    refine ⟨idx,nxt,w,at_, level_loop_finish H idx cur nxt n slot at_ _ _ w i index finished,
      by simp, by simp, by omega, cursor, rfl⟩
  | succ fuel ih =>
    by_cases active : i.val < n.val
    · obtain ⟨flow,bodyeq,hrel⟩ := level_body_model_step H idx cur nxt n slot at_ w i index
        width bound active cursor ordered
      rw [level_loop_unfold, bodyeq]
      simp only [Bind.bind, bind_ok]
      have modelEq := runLevel_head_pending fuel H idx cur n.val i.val index
        ((slot.val.map byteOf).drop at_.val) active
      cases flow with
      | done result =>
        rcases result with ⟨o,idx',nxt'⟩
        rcases hrel with ⟨rfl,headEq⟩
        rw [modelEq, headEq]
        exact ⟨idx',nxt',rfl⟩
      | cont state =>
        rcases state with ⟨idx',nxt',at',w',i',index'⟩
        rcases hrel with ⟨parent,tail,remaining,headEq,prefixEq,tailEq,remainingEq,
          widthEq,widthBound,inputBound',progress,cursor'⟩
        have ordered' := levelHead_tail_ordered H _ tail _ remaining parent ordered headEq
        have recursiveResult := ih idx' nxt' at' w' i' index' widthBound inputBound' (by omega) cursor'
          (by rw [tailEq]; exact ordered')
        rw [tailEq, ← remainingEq] at recursiveResult
        rw [modelEq, headEq]
        cases tailResult : (eval H (runLevel fuel tail remaining)).2 with
        | none =>
          simpa only [tailResult, Option.map_none] using recursiveResult
        | some result =>
          rcases result with ⟨out,rem⟩
          simp only [tailResult, Option.map_some] at recursiveResult ⊢
          obtain ⟨idx'',nxt'',w'',at'',sourceEq,prefixEq',widthEq',bound',cursor'',remEq⟩ := recursiveResult
          refine ⟨idx'',nxt'',w'',at'',sourceEq,?_,?_,bound',cursor'',remEq⟩
          · rw [prefixEq', prefixEq, List.append_assoc]
            rfl
          · simp only [List.length_cons]
            omega
    · have finished : n.val ≤ i.val := by omega
      simp only [pendingLive, active, ↓reduceIte, runLevel_nil, eval]
      refine ⟨idx,nxt,w,at_,level_loop_finish H idx cur nxt n slot at_ _ _ w i index finished,
        by simp, by simp, by omega, cursor, rfl⟩

#print axioms levelHead_tail_ordered
#print axioms runLevel_head_pending
#print axioms level_loop_model
end AspisRefine.Merkle
end
