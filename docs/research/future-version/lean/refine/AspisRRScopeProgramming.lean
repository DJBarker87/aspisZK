import AspisRRTightScope

/-! A limit of S6': it restricts reads, and permits a call's OWN addresses.
A no-programming-at-honest-address theorem needs an additional programming
and source-grammar argument. This example is not a complete S1--S5 simulator. -/
set_option autoImplicit false
namespace AspisRR.ReadScope
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def ownProgrammingRecord (a : Bytes) (v : State) : CallRecord where
  reply := none
  table := fun _ => none
  log := [(a,v)]
  programmed := [(a,v)]
  conflict := false

def ownProgrammingSimulator (address : Public → Bytes) (v : State) : Simulator :=
  fun x _ => [(ownProgrammingRecord (address x) v,1)]

def emptyProgrammingDraws : Draws := ⟨[],[],⟨[],[]⟩⟩

/-- Counterexample to deriving no own-statement programming from S6' ALONE.
Instantiate address with `fun x => x.pubBytes` for the public statement read.
Each positive supported record contains that entry in BOTH programming and
its retained log. The additional S2/S3/source grammar obligations are not
asserted for this law; this theorem refutes the proposed S6'-only implication. -/
theorem scope_permits_own_programming (address : Public → Bytes) (v : State) :
    S6' (ownProgrammingSimulator address v) (fun x _ => [address x]) (fun _ _ => [])
      (fun _ _ _ => emptyProgrammingDraws) ∧
    (∀ x h, IsLaw (ownProgrammingSimulator address v x h)) ∧
    ∀ x h, ∃ ow ∈ ownProgrammingSimulator address v x h,
      0 < ow.2 ∧ (address x,v) ∈ ow.1.programmed ∧ (address x,v) ∈ ow.1.log := by
  constructor
  · intro x h ow hm hp av hav
    simp only [ownProgrammingSimulator,List.mem_singleton] at hm
    subst ow
    change av ∈ [(address x,v)] at hav
    have he := List.mem_singleton.mp hav
    subst av
    simp [footprint]
  · constructor
    · intro x h
      simp [IsLaw,ownProgrammingSimulator]
    · intro x h
      exact ⟨(ownProgrammingRecord (address x) v,1),by simp [ownProgrammingSimulator],by norm_num,
        by simp [ownProgrammingRecord],by simp [ownProgrammingRecord]⟩

#check @scope_permits_own_programming
#print axioms scope_permits_own_programming
end AspisRR.ReadScope
