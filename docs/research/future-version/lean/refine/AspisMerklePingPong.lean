import AspisMerklePairs

/-! Compose both source buffer swaps for every remaining pair of levels. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem pairs_loop_model (pairs : Nat) (H : Oracle) (idx : Indices) (val other : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (pair : I32)
    (boundedPairs : pairs ≤ 9) (counter : pair.val = (9 : Int)-pairs)
    (bound : n.val ≤ 22) (cursor : at_.val ≤ slot.val.length)
    (ordered : ((livePrefix idx val n.val).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevels (2*pairs) (livePrefix idx val n.val)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none => ∃ idx' val' n' at',
        aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
          (dig H) () idx val n slot other at_ false pair = .ok (idx',val',n',at',true)
    | some (out,remaining) => ∃ idx' val' n' at',
        aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
          (dig H) () idx val n slot other at_ false pair = .ok (idx',val',n',at',false) ∧
        livePrefix idx' val' n'.val = out ∧ n'.val = out.length ∧ n'.val ≤ 22 ∧
        at'.val ≤ slot.val.length ∧ remaining = (slot.val.map byteOf).drop at'.val := by
  induction pairs generalizing idx val other n at_ pair with
  | zero =>
    simp only [Nat.mul_zero, runLevels, eval]
    refine ⟨idx,val,n,at_,pairs_loop_finish H idx val other n slot at_ false pair (by omega),
      rfl,?_,bound,cursor,rfl⟩
    exact (livePrefix_length idx val n.val bound).symm
  | succ pairs ih =>
    have guard : pair.val < 9 := by omega
    have lower : 0 ≤ pair.val := by omega
    have inc := pair_increment pair lower guard
    have levelOne := merged_level_model H idx val other n slot at_ bound cursor ordered
    rw [show 2*(pairs+1) = 2*pairs+2 by omega, runLevels_two,
      livePrefix_length idx val n.val bound]
    cases first : (eval H (runLevel n.val (livePrefix idx val n.val)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none =>
      simp only [first]
      rw [first] at levelOne
      obtain ⟨idx1,other1,sourceOne⟩ := levelOne
      refine ⟨idx1,val,n,at_,?_⟩
      rw [pairs_loop_unfold]
      simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
        IScalar.lt_equiv, guard, sourceOne, Bind.bind, bind_ok, lift, pairs_loop_short]
    | some result =>
      rcases result with ⟨next,remaining⟩
      simp only [first]
      rw [first] at levelOne
      obtain ⟨idx1,other1,w,a,sourceOne,prefixOne,lengthOne,boundOne,cursorOne,bytesOne⟩ := levelOne
      have orderedOne := runLevel_ordered n.val H _ next _ remaining ordered first
      have levelTwo := merged_level_model H idx1 other1 val w slot a boundOne cursorOne
        (by rw [prefixOne]; exact orderedOne)
      rw [prefixOne, lengthOne, ← bytesOne] at levelTwo
      cases second : (eval H (runLevel next.length next remaining)).2 with
      | none =>
        simp only [second]
        rw [second] at levelTwo
        obtain ⟨idx2,val2,sourceTwo⟩ := levelTwo
        refine ⟨idx2,val2,n,at_,?_⟩
        rw [pairs_loop_unfold]
        simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
          IScalar.lt_equiv, guard, sourceOne, sourceTwo, Bind.bind, bind_ok, lift, pairs_loop_short]
      | some result =>
        rcases result with ⟨next2,remaining2⟩
        simp only [second]
        rw [second] at levelTwo
        obtain ⟨idx2,val2,w2,a2,sourceTwo,prefixTwo,lengthTwo,boundTwo,cursorTwo,bytesTwo⟩ := levelTwo
        have orderedTwo := runLevel_ordered next.length H next next2 remaining remaining2 orderedOne second
        have recursiveResult := ih idx2 val2 other1 w2 a2 (I32.wrapping_add pair 1#i32)
          (by omega) (by rw [inc]; omega) boundTwo cursorTwo
          (by rw [prefixTwo]; exact orderedTwo)
        rw [prefixTwo, ← bytesTwo] at recursiveResult
        cases finalResult : (eval H (runLevels (2*pairs) next2 remaining2)).2 with
        | none =>
          simp only [finalResult]
          rw [finalResult] at recursiveResult
          obtain ⟨idx3,val3,n3,a3,sourceRest⟩ := recursiveResult
          refine ⟨idx3,val3,n3,a3,?_⟩
          rw [pairs_loop_unfold]
          simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
            IScalar.lt_equiv, guard, sourceOne, sourceTwo, Bind.bind, bind_ok, lift, sourceRest]
        | some result =>
          rcases result with ⟨out,rem⟩
          simp only [finalResult]
          rw [finalResult] at recursiveResult
          obtain ⟨idx3,val3,n3,a3,sourceRest,prefixRest,lengthRest,boundRest,cursorRest,bytesRest⟩ := recursiveResult
          refine ⟨idx3,val3,n3,a3,?_,prefixRest,lengthRest,boundRest,cursorRest,bytesRest⟩
          rw [pairs_loop_unfold]
          simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
            IScalar.lt_equiv, guard, sourceOne, sourceTwo, Bind.bind, bind_ok, lift, sourceRest]

#print axioms pairs_loop_model
end AspisRefine.Merkle
end
