import AspisRR331Chain
import AspisRRKS60Codec

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round333
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round77 AspisRR.Round98 AspisRR.RoundKS9
attribute [local instance] Classical.propDecidable

private theorem short_targets (a : Bytes) (short : a.length < 32) (j : Fin 5) :
    BinRawByteCollisionTargets.pred j a = none := by
  have parser : BinMerkleNodeCodec.parse a = none := by
    cases eq : BinMerkleNodeCodec.parse a with
    | none => rfl
    | some cs =>
      have lengths := congrArg List.length (BinMerkleNodeCodec.parse_sound eq)
      rw [BinMerkle32Path.nodeInput_length] at lengths
      omega
  fin_cases j <;>
    simp [BinRawByteCollisionTargets.pred,BinRawByteCollisionTargets.child,parser,
      BinRawByteCollisionTargets.trailing,BinRawByteCollisionTargets.fixed,
      show ¬ 32 ≤ a.length by omega,show ¬ 38+32 ≤ a.length by omega]

private theorem nodeC_targets_ne (z : Fin 256) (neq : (18 : Fin 256) ≠ z)
    (neqRight : (2 : Fin 256) ≠ z) (j : Fin 5) :
    BinRawByteCollisionTargets.pred j (nodeC 0xFF (fun _ => 1) (fun _ => 2)) ≠
      some (fun _ => z) := by
  have children (s : Fin 2) := RoundKS60.old_child_target_rejects_nodeC s
    (fun _ => 1) (fun _ => 2)
  have trailing : BinRawByteCollisionTargets.pred 2
      (nodeC 0xFF (fun _ => 1) (fun _ => 2)) = some (fun _ => 2) := by
    rw [BinRawByteCollisionTargets.pred_tail]
    exact BinRawByteCollisionTargets.trailing_frame _ _
  fin_cases j
  · simpa only [BinRawByteCollisionTargets.pred_child,children 0] using
      (show (none : Option State) ≠ some (fun _ => z) by simp)
  · simpa only [BinRawByteCollisionTargets.pred_child,children 1] using
      (show (none : Option State) ≠ some (fun _ => z) by simp)
  · change BinRawByteCollisionTargets.pred 2 _ ≠ _
    rw [trailing]
    intro eq
    exact neqRight (congrFun (Option.some.inj eq) 0)
  · simp [BinRawByteCollisionTargets.pred_middle,BinRawByteCollisionTargets.fixed,nodeC_length]
  · intro eq
    have first := congrArg (fun o : Option State => o.map (fun s => s 0)) eq
    change some (18 : Fin 256) = some z at first
    exact neq (Option.some.inj first)

/-- A three-read consistent trace can read the separated parent before its
left child outside the retained collision event. This refutes the generic
edge-ordering step, not the full accepted-campaign classification. -/
theorem retained_collision_left_order_obstruction :
    ∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right) := by
  let left : State := fun _ => 1
  let right : State := fun _ => 2
  let value : State := fun _ => 3
  let iv : State := fun _ => 0
  let parent := nodeC 0xFF left right
  let log : List (Bytes × State) := [([1],right),(parent,value),([],left)]
  let H : Bytes → State := fun a => if a = [1] then right else if a = parent then value else left
  have parent_length : parent.length = 66 := nodeC_length _ _ _
  have parent_ne_short : parent ≠ [1] := by intro eq; have := congrArg List.length eq; simp at this; omega
  have parent_ne_nil : parent ≠ [] := by
    intro eq
    have lengths := congrArg List.length eq
    change parent.length = 0 at lengths
    omega
  have vals (a b : Fin 256) (ne : a ≠ b) : (fun _ : Fin 32 => a) ≠ (fun _ => b) :=
    fun eq => ne (congrFun eq 0)
  have targets (z : Fin 256) (nz : (18 : Fin 256) ≠ z) (nr : (2 : Fin 256) ≠ z)
      (j : Fin 5) : BinRawByteCollisionTargets.pred j parent ≠ some (fun _ => z) :=
    nodeC_targets_ne z nz nr j
  have short0 (j : Fin 5) := short_targets [] (by simp) j
  have short1 (j : Fin 5) := short_targets [1] (by simp) j
  have no_bad (a : Bytes) (T : Table Bytes State) (z : State)
      (notiv : z ≠ iv) (outputs : ∀ b, T b ≠ some z)
      (preds : ∀ j b, b = a ∨ T b ≠ none → BinRawByteCollisionTargets.pred j b ≠ some z) :
      ¬ AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 3 a T z := by
    rintro ⟨_,bad⟩
    rcases bad with eq | ⟨b,eq⟩ | ⟨j,b,known,eq⟩
    · exact notiv eq
    · exact outputs b eq
    · exact preds j b known eq
  have bad0 : ¬ AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 3 [1] emptyTable right := by
    apply no_bad _ _ _ (vals 2 0 (by decide))
    · intro b; simp [emptyTable]
    · intro j b known
      rcases known with rfl | no
      · rw [short1]; exact (by intro h; cases h)
      · simp [emptyTable] at no
  have bad1 : ¬ AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 3 parent
      (put emptyTable [1] right) value := by
    apply no_bad _ _ _ (vals 3 0 (by decide))
    · intro b
      simp only [put,emptyTable]
      split
      · exact fun eq => vals 2 3 (by decide) (Option.some.inj eq)
      · exact (by intro h; cases h)
    · intro j b known
      rcases known with rfl | no
      · exact targets 3 (by decide) (by decide) j
      · have eq : b = [1] := by simpa only [put,emptyTable,ite_not,ne_eq,
          ite_eq_right_iff,Option.some_ne_none,imp_false,not_not] using no
        subst b
        rw [short1]; exact (by intro h; cases h)
  have bad2 : ¬ AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 3 []
      (put (put emptyTable [1] right) parent value) left := by
    apply no_bad _ _ _ (vals 1 0 (by decide))
    · intro b
      simp only [put,emptyTable]
      split
      · exact fun eq => vals 3 1 (by decide) (Option.some.inj eq)
      · split
        · exact fun eq => vals 2 1 (by decide) (Option.some.inj eq)
        · exact (by intro h; cases h)
    · intro j b known
      rcases known with rfl | no
      · rw [short0]; exact (by intro h; cases h)
      · by_cases eq : b = parent
        · subst b; exact targets 1 (by decide) (by decide) j
        · have old : (put emptyTable [1] right) b ≠ none := by simpa only [put,ite_eq_right eq] using no
          have eq : b = [1] := by simpa only [put,emptyTable,ite_not,ne_eq,
            ite_eq_right_iff,Option.some_ne_none,imp_false,not_not] using old
          subst b
          rw [short1]; exact (by intro h; cases h)
  refine ⟨H,iv,left,right,value,log,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro av mem
    simp only [log,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [H,parent_ne_short,parent_ne_nil,Ne.symm parent_ne_nil]
  · exact (AspisRec40.CallBudget.firstReads_le_length _ _).trans (by simp [log])
  · simpa only [BinCombinedMerkleCollision.Coll,BinRawByteCollisionTargets.event,log,
      hitsBad,not_or] using And.intro (not_and_of_not_right _ bad0)
        (And.intro (not_and_of_not_right _ bad1) (And.intro (not_and_of_not_right _ bad2) not_false))
  · exact List.mem_map.mpr ⟨([],left),by simp [log],rfl⟩
  · exact List.mem_map.mpr ⟨(parent,value),by simp [log],rfl⟩
  · simp [H,Ne.symm parent_ne_nil]
  · intro before
    have order := before.2
    change firstIdx [] log < firstIdx parent log at order
    simp [firstIdx,log,parent_ne_nil,Ne.symm parent_ne_short] at order

#print axioms retained_collision_left_order_obstruction
end AspisRR.Round333
end
