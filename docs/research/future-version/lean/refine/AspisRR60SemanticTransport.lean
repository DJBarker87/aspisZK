import AspisRR60IndexedLocation

/-! Local indexed transport into the unchanged Round56 events. These lemmas
consume execution coordinates, not a new simulator contract. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round60
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59
attribute [local instance] Classical.propDecidable

/-- The actual first index supplies the alias event when the classified
owning leaf is at that index and has a different instance. Cached answers
are taken from LeafRead, never from the raw fallback. -/
theorem reuse_transport (H : Bytes → State) (z : Round56.Observation)
    (rs : List Read) (mapped : rs.map (received H) = z.1)
    (a : Bytes) (r : Read) (first : FirstAt rs a r) :
    ∃ (i : Nat), rs[i]? = some r ∧ z.1[i]? = some (a,H a) ∧
      ∀ (id : CommitmentId) (k : Nat) (v : Invocation SRun) (event : Nat)
        (t : Tree) (l : Leaf),
        z.2.2.2[k]? = some v → Round56.LeafRead z v event t l →
        Round56.readOffset v event = i → l.instanceId ≠ id → l.address = a →
        Round56.ReuseAt z id a := by
  obtain ⟨i,hit,logged,fresh,_⟩ := first_received H rs z.1 mapped a r first
  refine ⟨i,hit,logged,?_⟩
  intro id k v event t l atCall read offset different address
  refine ⟨k,v,event,t,l,atCall,read,different,address,?_⟩
  simpa only [offset] using fresh

/-- Distinct raw origins force strict precedence of the first address read
before a later owning read. Adversarial provenance is retained as the exact
original observation lookup; sampler/verifier origins cannot satisfy it. -/
theorem outside_transport (H : Bytes → State) (z : Round56.Observation)
    (rs : List Read) (mapped : rs.map (received H) = z.1)
    (a : Bytes) (r : Read) (first : FirstAt rs a r) :
    ∃ (i : Nat), rs[i]? = some r ∧ z.1[i]? = some (a,H a) ∧
      ∀ (v : Invocation SRun) (event : Nat) (id : CommitmentId) (t : Tree)
        (l : Leaf) (owner : Read),
        Round56.LeafRead z v event t l → l.instanceId = id → l.address = a →
        rs[Round56.readOffset v event]? = some owner → owner.address = a →
        owner.origin ≠ r.origin → z.2.2.1[i]? = some .adversary →
        Round56.OutsideAt z v id t a := by
  obtain ⟨i,hit,logged,fresh,minimal⟩ := first_received H rs z.1 mapped a r first
  refine ⟨i,hit,logged,?_⟩
  intro v event id t l owner read same address ownerAt ownerAddr different source
  have ownerLog : z.1[Round56.readOffset v event]? = some (a,H a) := by
    rw [← mapped,List.getElem?_map,ownerAt]
    simp [received,ownerAddr]
  have le := minimal (Round56.readOffset v event) (a,H a) ownerLog rfl
  have ne : i ≠ Round56.readOffset v event := by
    intro eq
    have atSame : rs[Round56.readOffset v event]? = some r := by simpa only [eq] using hit
    have sameRead : owner = r := Option.some.inj (ownerAt.symm.trans atSame)
    exact different (congrArg Read.origin sameRead)
  exact ⟨event,l,i,H a,read,same,address,by omega,logged,source,fresh⟩

#print axioms reuse_transport
#print axioms outside_transport
end AspisRR.Round60
end
