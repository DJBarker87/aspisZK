import AspisRR58AcceptedInformation
import AspisRR58HistoricalCuts

/-! Inverse location of actual first reads. All outside sources and ordinary
structured events remain present; location does not imply public visibility. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round59
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58
attribute [local instance] Classical.propDecidable

/-- Exact structured-event location, including an erased event's read width. -/
theorem call_read_location (x : Public) (k j : Nat) (events : List SEvent) (r : Read)
    (mem : r ∈ callLedger x k j events) :
    ∃ before e after, events = before ++ e :: after ∧
      r ∈ eventLedger x k (j + before.length) e := by
  induction events generalizing j with
  | nil => simp [callLedger] at mem
  | cons e es ih =>
    rcases List.mem_append.mp mem with hit | hit
    · exact ⟨[],e,es,rfl,by simpa using hit⟩
    · obtain ⟨before,e',after,eq,hit⟩ := ih (j+1) hit
      exact ⟨e::before,e',after,by simp [eq],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩

/-- Every appended raw read comes from one actual occurrence. No call-only
coordinate is substituted for an occurrence coordinate. -/
theorem drive_read_location (x0 : Public) (k : Nat) (s : PrefixState)
    (es : List Cell) (r : Read) (mem : r ∈ (drive x0 k s es).ledger) :
    r ∈ s.ledger ∨ ∃ before e after, es = before ++ e :: after ∧
      r ∈ occurrenceLedger (e.publicInput x0) (k + before.length) e.occurrence := by
  induction es generalizing k s with
  | nil => exact Or.inl mem
  | cons e es ih =>
    rcases ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) mem with hit | hit
    · rcases List.mem_append.mp hit with old | here
      · exact Or.inl old
      · exact Or.inr ⟨[],e,es,rfl,by simpa using here⟩
    · obtain ⟨before,e',after,eq,hit⟩ := hit
      exact Or.inr ⟨e::before,e',after,by simp [eq],by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit⟩

/-- Full data witness for a first definer. Ordinary events are not retyped as
commits; outside sampler/verifier reads are not retyped as adversary reads. -/
def Located (x0 : Public) (es : List Cell) (r : Read) : Prop :=
  (∃ before after source a v, es = before ++ .outside source a v :: after ∧
    r = ⟨a,v,.outside before.length⟩) ∨
  (∃ before after x h c pre e post, es = before ++ .call x h c :: after ∧
    c.privateRun.events = pre ++ e :: post ∧
    r ∈ eventLedger x before.length pre.length e ∧
    r.origin = eventOrigin before.length pre.length e)

/-- Inverse provenance on Round57's actual drive, not an assumed association. -/
theorem first_location (x0 : Public) (es : List Cell) (a : Bytes) (r : Read)
    (first : FirstAt (drive x0 0 Provenance.empty es).ledger a r) : Located x0 es r := by
  obtain ⟨pre,post,eq,addr,fresh⟩ := first
  have mem : r ∈ (drive x0 0 Provenance.empty es).ledger := by rw [eq]; simp
  rcases drive_read_location x0 0 Provenance.empty es r mem with impossible | located
  · cases impossible
  obtain ⟨before,e,after,eq,hit⟩ := located
  cases e with
  | outside source a v =>
    left
    exact ⟨before,after,source,a,v,eq,by simpa [Cell.occurrence,Cell.publicInput,occurrenceLedger] using hit⟩
  | call x h c =>
    right
    obtain ⟨pre,e,post,events,atEvent⟩ := call_read_location x before.length 0 c.privateRun.events r
      (by simpa [Cell.occurrence,Cell.publicInput,occurrenceLedger] using hit)
    have origin : r.origin = eventOrigin before.length pre.length e := by
      obtain ⟨av,_,same⟩ := List.mem_map.mp atEvent
      simpa using congrArg Read.origin same.symm
    exact ⟨before,after,x,h,c,pre,e,post,eq,events,by simpa using atEvent,origin⟩

#print axioms call_read_location
#print axioms drive_read_location
#print axioms first_location
end AspisRR.Round59
end
