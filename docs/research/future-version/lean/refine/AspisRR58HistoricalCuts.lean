import AspisRR58AcceptedInformation

/-! Chronological cut and address/label projections of the same information
union. Terminal verifier queries cannot enlarge honest-call information. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round58
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- A chronological cut excludes every later call, not only later reads. -/
theorem information_prefix (before after : List Cell) (id : CommitmentId) (root : State) :
    information (before ++ after) before.length id root =
      information before before.length id root := by
  simp [information]

/-- Repeated calls contribute a set union; no deduplication of occurrence
coordinates or assumption of root/instance uniqueness is used. -/
theorem information_append (a b : List Cell) (id : CommitmentId) (root : State) :
    information (a ++ b) (a ++ b).length id root =
      information a a.length id root ∪ information b b.length id root := by
  ext l
  simp only [information,List.take_length,List.flatMap_append,List.filter_append,
    List.mem_toFinset,List.mem_append,Finset.mem_union]

theorem outside_information (source : VisitTrace.Origin) (log : List (Bytes × State))
    (id : CommitmentId) (root : State) :
    information (log.map (fun av => Cell.outside source av.1 av.2)) log.length id root = ∅ := by
  have taken : (log.map (fun av => Cell.outside source av.1 av.2)).take log.length =
      log.map (fun av => Cell.outside source av.1 av.2) := by
    have len : log.length = (log.map (fun av => Cell.outside source av.1 av.2)).length := by simp
    rw [len,List.take_length]
  simp only [information,taken,List.flatMap_map,Cell.visible]
  simp

/-- The precise terminal historical cut is before verifier work. Full-trace
and pre-verifier unions agree even though all verifier occurrences remain in
Round57's ledger and query budget. No reads or cache hits are erased. -/
theorem terminal_information (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (G : Trace SRun Outcome) (id : CommitmentId) (root : State) :
    let es := scan H (VisitTrace.experiment D d G)
    information es es.length id root = information (scan H G) (scan H G).length id root ∧
    information es (scan H G).length id root = information (scan H G) (scan H G).length id root := by
  intro es
  let log := (eval H (AspisR33.HitMass.verifier D d (eval H (VisitTrace.erase G)).2.forgery)).1
  have split : es = scan H G ++ log.map (fun av => Cell.outside .verifier av.1 av.2) := by
    simp only [es,VisitTrace.experiment,scan_seq,scan_lift_outside H .verifier (by decide),scan]
    simp only [List.append_nil,log]
  constructor
  · rw [split,information_append]
    have none := outside_information .verifier log id root
    simp only [List.length_map,none,Finset.union_empty]
  · rw [split,information_prefix]

/-- Labels AND addresses available on the fixed observers are exact images of
full instance-owned records, rather than private hash-log addresses. -/
def addresses (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset Bytes :=
  (information es cut id root).image Leaf.address

def labels (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset State :=
  (information es cut id root).image Leaf.label

theorem address_inventory (es : List Cell) (cut : Nat) (id : CommitmentId)
    (root : State) (address : Bytes) :
    address ∈ addresses es cut id root ↔ ∃ l,
      l.instanceId = id ∧ l.root = root ∧ l.address = address ∧
      ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧ Round56.Visible ⟨x,h,c,[]⟩ l := by
  simp only [addresses,Finset.mem_image,information_exact]
  constructor
  · rintro ⟨l,⟨hi,hr,history⟩,addr⟩; exact ⟨l,hi,hr,addr,history⟩
  · rintro ⟨l,hi,hr,addr,history⟩; exact ⟨l,⟨hi,hr,history⟩,addr⟩

theorem label_inventory (es : List Cell) (cut : Nat) (id : CommitmentId)
    (root : State) (label : State) :
    label ∈ labels es cut id root ↔ ∃ l,
      l.instanceId = id ∧ l.root = root ∧ l.label = label ∧
      ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧ Round56.Visible ⟨x,h,c,[]⟩ l := by
  simp only [labels,Finset.mem_image,information_exact]
  constructor
  · rintro ⟨l,⟨hi,hr,history⟩,lab⟩; exact ⟨l,hi,hr,lab,history⟩
  · rintro ⟨l,hi,hr,lab,history⟩; exact ⟨l,⟨hi,hr,history⟩,lab⟩

#print axioms information_prefix
#print axioms information_append
#print axioms outside_information
#print axioms terminal_information
#print axioms address_inventory
#print axioms label_inventory
end AspisRR.Round58
end
