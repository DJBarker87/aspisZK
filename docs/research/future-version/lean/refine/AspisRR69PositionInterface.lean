import AspisRR68SavesStructured
import AspisRR44CoverageKernel

/-! Design interface only. Security events and observers are unchanged.
Carrier transport, caps, conditional laws and probability attachment are not
asserted by the position projection below. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round69
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Exactly instance/position membership in the existing visible inventory.
Root, address and answer are not coordinates of this projection. -/
def Available' (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (position : Nat) : Prop :=
  ∃ k v l, k < cut ∧ calls[k]? = some v ∧ Round56.Visible v l ∧
    l.instanceId = id ∧ l.position = position

def openedPositions (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) : Finset Nat :=
  (((calls.take cut).flatMap fun v =>
    Round58.visibleLeaves v.publicInput v.history v.call).filter
      (fun l => l.instanceId = id)).toFinset.image Leaf.position

theorem available_exact (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (position : Nat) :
    Available' calls cut id position ↔ position ∈ openedPositions calls cut id := by
  simp only [openedPositions,Finset.mem_image,List.mem_toFinset,List.mem_filter,
    decide_eq_true_eq,List.mem_flatMap]
  constructor
  · rintro ⟨k,v,l,bound,hit,vis,hi,hp⟩
    refine ⟨l,⟨⟨v,?_,?_⟩,hi⟩,hp⟩
    · exact List.mem_iff_getElem?.mpr ⟨k,by simp [List.getElem?_take,bound,hit]⟩
    · exact (Round58.visible_exact _ _ _ l).mpr vis
  · rintro ⟨l,⟨⟨v,mem,vis⟩,hi⟩,hp⟩
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound : k < cut := by
      by_contra bad
      simp [List.getElem?_take,show ¬ k < cut by omega] at hit
    refine ⟨k,v,l,bound,?_,(Round58.visible_exact _ _ _ l).mp vis,hi,hp⟩
    simpa [List.getElem?_take,bound] using hit

/-- This is the obligation-5 output over ONE accepted witness; all 22 slots
are retained. index is the verifier's actual index, including kind 2's map. -/
def Covered' (z : Round56.Observation) (q : Fin 22 → Fin 262144)
    (kind : Nat) (id : CommitmentId) : Prop :=
  ∀ pos : Fin 22, Available' z.2.2.2 z.2.2.2.length id
    (AspisR1.OraclePortSelectedDraft.index q kind pos.val)

/-- Exact deterministic consumption before obligation 6 transports carriers.
No distinctness, Fin coercion, or Q22 distribution is inferred here. -/
theorem kernel_requirement (z : Round56.Observation) (q : Fin 22 → Fin 262144)
    (kind : Nat) (id : CommitmentId) :
    Covered' z q kind id ↔
      (Finset.univ.image fun pos : Fin 22 =>
        AspisR1.OraclePortSelectedDraft.index q kind pos.val) ⊆
      openedPositions z.2.2.2 z.2.2.2.length id := by
  simp only [Covered',available_exact,Finset.image_subset_iff,Finset.mem_univ,true_implies]

/-- On the kernel's OWN carrier, the consumed Prop is precisely subset.
The 22-cardinality and actual-execution transport are separate obligations. -/
theorem kernel_covered_iff (opened choice : Finset (Fin 262144)) :
    choice ∈ AspisRR.RootCoverage.covered 22 opened ↔
      choice ∈ AspisRR.RootCoverage.choices 22 ∧ choice ⊆ opened := by
  simp [AspisRR.RootCoverage.covered]

theorem available_implies (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State)
    (h : Round56.Available calls cut id root position address label) :
    Available' calls cut id position := by
  obtain ⟨k,v,l,hk,hv,vis,hi,_,hp,_,_⟩ := h
  exact ⟨k,v,l,hk,hv,vis,hi,hp⟩

theorem satisfier (x : Public) (l : Leaf) :
    Available' [Round56.shown x l] 1 l.instanceId l.position :=
  ⟨0,Round56.shown x l,l,by omega,by simp,Round56.visible_satisfier x l,rfl,rfl⟩

theorem violator (id : CommitmentId) (position : Nat) :
    ¬ Available' [] 0 id position := by
  rintro ⟨k,v,l,hk,_⟩
  omega

/-- Strictness as a predicate on data: changing the requested answer leaves
position availability true, while full Available is false. -/
theorem strictly_weaker (x : Public) (l : Leaf) :
    ∃ label, Available' [Round56.shown x l] 1 l.instanceId l.position ∧
      ¬ Round56.Available [Round56.shown x l] 1 l.instanceId l.root
        l.position l.address label := by
  obtain ⟨label,different⟩ := exists_ne l.label
  refine ⟨label,satisfier x l,?_⟩
  rintro ⟨k,v,m,bound,hit,vis,_,_,_,_,lab⟩
  have zero : k = 0 := by omega
  subst k
  simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
  subst v
  have eq : m = l := by
    simpa [Round56.shown,Round47.replay,SRun.erase,SEvent.erase] using vis.1
  subst m
  exact different lab.symm

#print axioms available_exact
#print axioms kernel_requirement
#print axioms kernel_covered_iff
#print axioms available_implies
#print axioms satisfier
#print axioms violator
#print axioms strictly_weaker
end AspisRR.Round69
end
