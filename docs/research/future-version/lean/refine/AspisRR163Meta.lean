import AspisRR163Derivation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open Round89 (cellCount)
open Round155 (proofInput)
attribute [local instance] Classical.propDecidable

theorem indexed_ids (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ (indexedEvents σ) b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    subst e
    simpa only [Round95.eventIds,List.mem_singleton,indexedLeaf,Round89.uniformLeaf] using carried
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact ih (2*i) off left
      · exact ih (2*i+1) (off+Round89.cellCount n) right
    · have eq := List.mem_singleton.mp last
      subst e
      simpa only [Round95.eventIds,List.mem_singleton,indexedLeaf,Round89.uniformLeaf] using carried

theorem joint_ids (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries ((jointRun σ) b n H x) id) :
    id = b.instanceId := by
  obtain ⟨e,mem,carried⟩ := carried
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | rfl
    · exact (indexed_ids σ) b H _ n 0 0 e tree id carried
    · simpa [Round95.eventIds] using carried
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ordinary
    simp [Round95.eventIds] at carried

theorem indexed_saved_meta (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ (indexedEvents σ) b K root n i off) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = σ b l.position ∧
      l.position < (i+1)*2^n := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    cases eq
    refine ⟨rfl,rfl,rfl,?_⟩
    change i < (i+1)*2^0
    omega
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · obtain ⟨ht,hid,hs,hpos⟩ := ih (2*i) off left
        refine ⟨ht,hid,hs,?_⟩
        rw [pow_succ]
        nlinarith [Nat.zero_le (2^n)]
      · obtain ⟨ht,hid,hs,hpos⟩ := ih (2*i+1) (off+Round89.cellCount n) right
        refine ⟨ht,hid,hs,?_⟩
        rw [pow_succ]
        nlinarith
    · have eq := List.mem_singleton.mp last
      cases eq

theorem joint_saved_meta (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (t : Tree) (l : Leaf) (saved : Round49.Saved ((jointRun σ) b n K x) t l) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = σ b l.position ∧ l.position < 2^n := by
  obtain ⟨v,p,c,o,mem⟩ := saved
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | bad
    · simpa only [Nat.zero_add,one_mul] using (indexed_saved_meta σ) b K _ n 0 0 t l v p c o tree
    · cases bad
  · obtain ⟨q,_,eq⟩ := List.mem_map.mp ordinary
    cases eq

#print axioms indexed_ids
#print axioms joint_ids
#print axioms indexed_saved_meta
#print axioms joint_saved_meta
end AspisRR.Round163Core
end
