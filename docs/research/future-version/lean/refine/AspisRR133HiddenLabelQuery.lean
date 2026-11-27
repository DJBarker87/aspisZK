import AspisRR132PreimageWindow

/-! Authorized conservative widening. The old Round131 definition is kept.
Inventories remain indexed by the cut, with the same literal window test. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace Round50
open OraclePortCompactDraft OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

/-- Before: adversary or sampler. After: also verifier, never simulator. -/
def QueryOrigin (origin : VisitTrace.Origin) : Prop :=
  Round80.NonHonest origin ∨ origin = .verifier

def HiddenLabelQuery (reads : List (VisitTrace.Origin × Bytes))
    (honest shown : Nat → List State) : Prop :=
  ∃ k origin input label, reads[k]? = some (origin,input) ∧
    QueryOrigin origin ∧ label ∈ honest k ∧ label ∉ shown k ∧
    Round56.SuppliedLabel input label

theorem old_included (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State) :
    Round131.HiddenLabelQuery reads honest shown → HiddenLabelQuery reads honest shown := by
  rintro ⟨k,o,a,l,read,origin,owned,unseen,hit⟩
  exact ⟨k,o,a,l,read,Or.inl origin,owned,unseen,hit⟩

/-- Exact same-instance historical owning inventory at the pre-verifier cut.
Symbolic enumeration only; there is no normalization over State. -/
def honestFor (z : Round56.Observation) (id : CommitmentId) : List State :=
  (Finset.univ.toList : List State).filter (fun label =>
    ∃ v event t l, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧ l.label = label)

/-- Terminal queries happen after this inventory cut. All retain verifier origin. -/
def terminalReads (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    List (VisitTrace.Origin × Bytes) := (Round64.terminal D z).1.map (fun av => (.verifier,av.1))

/-- Old PreimageAt implies the widened chronological input event on its exact
terminal trace, with the old same-instance KnownLabel visibility unchanged. -/
theorem preimage_included (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (candidate : Round56.Candidate D z p q kind k v)
    (preimage : Round64.PreimageAt D z p kind v id t) :
    HiddenLabelQuery (terminalReads D z) (fun _ => honestFor z id)
      (fun _ => Round132.shownFor z.2.2.2 id) := by
  obtain ⟨event,l,input,value,read,hi,logged,window,unseen⟩ :=
    Round132.preimage_terminal_window D z p q kind k v id t candidate preimage
  have mem : (VisitTrace.Origin.verifier,input) ∈ terminalReads D z :=
    List.mem_map.mpr ⟨(input,value),logged,rfl⟩
  obtain ⟨i,hitAt⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,.verifier,input,l.label,hitAt,Or.inr rfl,?_,unseen,window⟩
  simp only [honestFor,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
  exact ⟨v,event,t,l,read,hi,rfl⟩

/-- Whole old semantic preimage arm, retaining its instance witness. This
is an inclusion, not a uniform-label law or a campaign-inventory attachment. -/
theorem semantic_preimage_included (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation)
    (arm : Round56.Semantic D z (fun p _ kind v id t =>
      Round64.PreimageAt D z p kind v id t)) :
    ∃ id, HiddenLabelQuery (terminalReads D z) (fun _ => honestFor z id)
      (fun _ => Round132.shownFor z.2.2.2 id) := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,_,preimage⟩ := arm
  exact ⟨id,preimage_included D z p q kind k v id t candidate preimage⟩

#print axioms old_included
#print axioms preimage_included
#print axioms semantic_preimage_included
end AspisRR.Round133
