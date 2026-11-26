import AspisRRSalt155Retained
import AspisRRSalt155OpeningReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt155
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt153 AspisRR.RoundSalt154
open AspisRR.Round89 (cellCount)

/-- Same postorder slot in the indexed leaf history. -/
theorem opening_slot_indexed (node : NodeAddress) (leaf : Nat → Leaf)
    (H : Bytes → State) (n base off i : Nat) (bound : i < 2^n) :
    (off + (openingSlots n i).1,leaf (2^n*base+i)) ∈
      (RoundSalt47.build node leaf H n base off).leaves := by
  induction n generalizing base off i with
  | zero =>
    have iz : i = 0 := by simpa using bound
    subst i
    simp [openingSlots, RoundSalt47.build, Round50.TreeBuild.leaves]
  | succ n ih =>
    simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_append]
    by_cases left : i < 2^n
    · left
      have index : 2^n*(2*base)+i = 2^(n+1)*base+i := by rw [pow_succ]; ring
      simpa only [openingSlots, ite_eq_left left, index] using ih (2*base) off i left
    · right
      have right : i - 2^n < 2^n := by rw [pow_succ] at bound; omega
      have index : 2^n*(2*base+1)+(i-2^n) = 2^(n+1)*base+i := by
        have le : 2^n ≤ i := by omega
        rw [pow_succ]
        nlinarith [Nat.sub_add_cancel le]
      simpa only [openingSlots, ite_eq_right left, index, Nat.add_assoc] using
        ih (2*base+1) (off+cellCount n) (i-2^n) right

/-- Complete address, label and indexed-leaf attachment on the actual returned
attempt history. It does not assert fixed-observer visibility. -/
theorem history_indexed_opening {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    let l := indexedLeaf m.val k.val f H b i.val
    ((openingSlots 18 i.val).1,l) ∈ (indexedStage m.val k.val f H b).leaves ∧
    (opening f (familyAt b f) i).leafInput = l.address ∧
    (opening f (familyAt b f) i).label = l.label ∧
    l.instanceId = ⟨8*m.val+k.val,f⟩ ∧ l.position = i.val := by
  refine ⟨?_,rfl,history_opening_label D s m k H post dec t b f i entered completed,rfl,rfl⟩
  simpa only [Nat.zero_add, Nat.mul_zero, indexedStage] using
    opening_slot_indexed nodeC (indexedLeaf m.val k.val f H b) H 18 0 0 i.val i.isLt

/-- Observer read erasure agrees with the generated tree program. No opening
events have been inserted, and no large concrete tree is reduced. -/
theorem tree_observer_reads (node : NodeAddress) (x : Public) (tree : Tree)
    (id : AspisRR.Repaired.CommitmentId) (leaf : Nat → Leaf) (H : Bytes → State)
    (n base off : Nat) :
    reads node x (events node tree id leaf H n base off) =
      (eval H (program node (fun j => (leaf j).address) n base)).1 := by
  induction n generalizing base off with
  | zero => rfl
  | succ n ih =>
    simp only [events, reads, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      SEvent.erase, Round320.eventReads, Round320.frameAddress, List.nil_append,
      List.append_nil, program, eval_bind, eval]
    have values (h j : Nat) :
        (eval H (program node (fun j => (leaf j).address) h j)).2 = value node leaf H h j := by
      induction h generalizing j with
      | zero => rfl
      | succ h hh => simp only [program, eval_bind, eval, value, hh]
    rw [← ih (2*base) off, ← ih (2*base+1) (off+cellCount n)]
    simp only [values, reads, List.append_assoc, value]

/-- A counterexample to attaching openings by appending them to the unchanged
indexed build: even a singleton opening changes the exact issued log. -/
theorem singleton_opening_not_replay (node : NodeAddress) (x : Public) (tree : Tree)
    (id : AspisRR.Repaired.CommitmentId) (leaf : Nat → Leaf) (H : Bytes → State)
    (n base off : Nat) (l : Leaf) :
    reads node x (events node tree id leaf H n base off ++ [.ordinary (.opening l)]) ≠
      (eval H (program node (fun j => (leaf j).address) n base)).1 := by
  have changeReads := nonempty_openings_change_reads node x
    (events node tree id leaf H n base off) [l] (by simp)
  simpa only [List.map_cons, List.map_nil, tree_observer_reads] using changeReads

/-- The append-opening obstruction applies to a family selected from the actual
returned corrected END history, with its exact original retained tree log. -/
theorem history_family_not_append_replay {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    reads nodeC (D.publicInput m.val)
      (events nodeC (famT f.val) ⟨8*m.val+k.val,f⟩ (indexedLeaf m.val k.val f H b)
        H 18 0 0 ++ [.ordinary (.opening (indexedLeaf m.val k.val f H b i.val))]) ≠
      (familyAt b f).tree.1 := by
  have enteredCall := Eq.mp (congrArg (fun attempts => (k.val,t) ∈ attempts)
    (history_attempts_at D s m H post dec)) entered
  have actual := executed_attempt (attempt D m.val (tapeOf s m.val)) H 7 0 k.val t enteredCall
  have shape := family_at_exact H b
    (completed_attempt_exact D m.val (tapeOf s m.val) k.val H b (actual ▸ completed)) f
  have programEq : program nodeC (fun j => (indexedLeaf m.val k.val f H b j).address) 18 0 =
      program nodeC (famAddr f.val (familyAt b f).payload
        (fun j => (familyAt b f).salts[j]?.getD 0)) 18 0 := rfl
  have logEq := Eq.trans (congrArg (fun p => (eval H p).1) programEq)
    (congrArg Prod.fst (Eq.symm shape))
  have bad := singleton_opening_not_replay nodeC (D.publicInput m.val) (famT f.val)
    ⟨8*m.val+k.val,f⟩ (indexedLeaf m.val k.val f H b) H 18 0 0
    (indexedLeaf m.val k.val f H b i.val)
  exact fun same => bad (Eq.trans same logEq.symm)

#print axioms opening_slot_indexed
#print axioms history_indexed_opening
#print axioms tree_observer_reads
#print axioms singleton_opening_not_replay
#print axioms history_family_not_append_replay
end AspisRR.RoundSalt155
end
