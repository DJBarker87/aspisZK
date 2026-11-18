import AspisRR89TreeValidity

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

def UniformReceipt (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent) : Prop :=
  match e with
  | .commit t l _ _ _ _ => t = .C1 ∧ l.instanceId = base.instanceId ∧ l.root = root ∧
      (off+j,l) ∈ (uniformBuild base K root n i off).leaves
  | .buildNode id t level index _ _ left right _ _ _ _ =>
      id = base.instanceId ∧ t = .C1 ∧
        NodeReceipt.mk 0 (off+j) id t level index left right ∈
          (uniformBuild base K root n i off).nodes 0 base.instanceId .C1 i
  | _ => False

theorem uniform_lookup (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent)
    (hit : (uniformEvents base K root n i off)[j]? = some e) :
    UniformReceipt base K root n i off j e := by
  induction n generalizing i off j with
  | zero =>
    cases j with
    | zero => cases Option.some.inj hit; exact ⟨rfl,rfl,rfl,by simp [uniformBuild,TreeBuild.leaves]⟩
    | succ j => simp [uniformEvents] at hit
  | succ n ih =>
    have lenL := uniform_events_length base K root n (2*i) off
    have lenR := uniform_events_length base K root n (2*i+1) (off+cellCount n)
    simp only [uniformEvents,List.append_assoc] at hit
    by_cases first : j < cellCount n
    · rw [List.getElem?_append_left (by omega)] at hit
      have receipt := ih (2*i) off j hit
      cases e <;> simp only [UniformReceipt] at receipt ⊢
      · exact False.elim receipt
      · obtain ⟨rfl,id,rt,mem⟩ := receipt
        exact ⟨rfl,id,rt,List.mem_append_left _ mem⟩
      · obtain ⟨rfl,rfl,mem⟩ := receipt
        exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_left _ mem)⟩
      · exact False.elim receipt
    · rw [List.getElem?_append_right (by omega)] at hit
      simp only [lenL] at hit
      by_cases second : j-cellCount n < cellCount n
      · rw [List.getElem?_append_left (by omega)] at hit
        have receipt := ih (2*i+1) (off+cellCount n) (j-cellCount n) hit
        have idx : off+cellCount n+(j-cellCount n) = off+j := by omega
        cases e <;> simp only [UniformReceipt] at receipt ⊢
        · exact False.elim receipt
        · obtain ⟨rfl,id,rt,mem⟩ := receipt
          rw [idx] at mem
          exact ⟨rfl,id,rt,List.mem_append_right _ mem⟩
        · obtain ⟨rfl,rfl,mem⟩ := receipt
          rw [idx] at mem
          exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_right _ mem)⟩
        · exact False.elim receipt
      · rw [List.getElem?_append_right (by omega)] at hit
        simp only [lenR] at hit
        have bound := (List.getElem?_eq_some_iff.mp hit).1
        have atEnd : j-cellCount n-cellCount n = 0 := by change _ < 1 at bound; omega
        rw [atEnd] at hit
        cases Option.some.inj hit
        have idx : off+j = off+cellCount n+cellCount n := by omega
        refine ⟨rfl,rfl,?_⟩
        change NodeReceipt.mk 0 (off+j) base.instanceId .C1 n i
          (uniformValue base K n) (uniformValue base K n) ∈
          NodeReceipt.mk 0 (off+cellCount n+cellCount n) base.instanceId .C1 n i
            (uniformBuild base K root n (2*i) off).root
            (uniformBuild base K root n (2*i+1) (off+cellCount n)).root :: _
        rw [idx,uniform_build_root,uniform_build_root]
        exact List.mem_cons_self

#print axioms uniform_lookup
end AspisRR.Round89
end
