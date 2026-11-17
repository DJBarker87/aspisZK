import contracts.RuntimeCpi_occurrence25

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Occurrence25
open Aeneas Aeneas.Std AspisX2

/-- Synthetic boundary test interpretation: every invocation rejects before
entry. This is NOT a validator instance, a host stub or a pinned source run. -/
def rejectingAttempt (parent : List Nat) (k : Nat) (i : Invocation) (s : State) : Attempt :=
  ⟨parent ++ [k], i.caller, i.instruction, i.infos, i.method.seeds,
    beforeInvoke i s, beforeInvoke i s, .error .InvalidArgument, none⟩

def rejectingObservation (parent : List Nat) (k : Nat) (op : Operation) (s : State) : Observation :=
  match op with
  | .silent result after => ⟨result, after, [], k, []⟩
  | .invoke i =>
    let a := rejectingAttempt parent k i s
    ⟨.error .InvalidArgument, a.after, [a], k + 1, actionsBefore i ++ [.attempt a]⟩

/-- Defined by an independent test interpreter, not by Conforms. -/
def rejectingStep : Step := fun parent k op s out => out = rejectingObservation parent k op s

theorem rejecting_step_total (parent : List Nat) (k : Nat) (op : Operation) (s : State) :
    ∃ out, rejectingStep parent k op s out := ⟨_, rfl⟩

theorem occurrence25_satisfier (read : Reads) :
    AspisContracts.RuntimeCpi.occurrence25 read rejectingStep := by
  intro parent k op s out h
  change out = rejectingObservation parent k op s at h
  subst out
  cases op with
  | silent result after => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | invoke i =>
    refine ⟨rejectingAttempt parent k i s, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,?_⟩
    · exact ⟨rfl,rfl⟩
    · intro h; cases h
    · simp only [rejectingObservation, rejectingAttempt, finish, List.append_nil]

/-- Incorrect observation interpreter: erases an invocation attempt. -/
def erasingStep : Step := fun parent k op s out =>
  out = { rejectingObservation parent k op s with segment := [] }

theorem occurrence25_violator (read : Reads) (i : Invocation) (s : State) :
    ¬ AspisContracts.RuntimeCpi.occurrence25 read erasingStep := by
  intro h
  have bad := h [] 0 (.invoke i) s
    { rejectingObservation [] 0 (.invoke i) s with segment := [] } rfl
  obtain ⟨a,ha,_⟩ := bad
  exact List.noConfusion ha

abbrev Signature := solana_pubkey.Pubkey × solana_instruction.Instruction ×
  Slice solana_account_info.AccountInfo × Option (Slice (Slice (Slice U8)))

def Attempt.signature (a : Attempt) : Signature :=
  (a.caller, a.instruction, a.infos, a.seeds)

def signatures : Operation → List Signature
  | .silent _ _ => []
  | .invoke i => [(i.caller,i.instruction,i.infos,i.method.seeds)]

def observedSignatures (outs : List Observation) : List Signature :=
  outs.flatMap (fun out => out.segment.map Attempt.signature)

def reachedSignatures (ops : List Operation) : List Signature := ops.flatMap signatures

theorem step_signatures (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 read step)
    (parent : List Nat) (k : Nat) (op : Operation) (s : State) (out : Observation)
    (observed : step parent k op s out) :
    out.segment.map Attempt.signature = signatures op := by
  have h := RuntimeCpiOccurrence25 parent k op s out observed
  cases op with
  | silent result after => rw [h.2.2.1]; rfl
  | invoke i =>
    obtain ⟨a,ha,_,_,hc,hi,hf,hs,_⟩ := h
    simp only [ha, List.map_cons, List.map_nil, signatures, Attempt.signature, hc,hi,hf,hs]

/-- Conditional ordered multiplicity for an OPERATIONAL DERIVATION.
This does not assert that SourceCall21 supplies that derivation. -/
theorem ordered_operational_correspondence26 (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 read step)
    (parent : List Nat) (k : Nat) (s : State) (ops : List Operation)
    (outs : List Observation) (endCursor : Nat) (after : State)
    (evaluation : Sequence step parent k s ops outs endCursor after) :
    observedSignatures outs = reachedSignatures ops := by
  induction evaluation with
  | nil => rfl
  | stop k s op out h _ =>
    simpa only [observedSignatures,reachedSignatures,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using step_signatures read step RuntimeCpiOccurrence25 parent k op s out h
  | next k s op out ops outs endCursor after h _ rest ih =>
    simp only [observedSignatures, reachedSignatures,List.flatMap_cons] at ih ⊢
    rw [step_signatures read step RuntimeCpiOccurrence25 parent k op s out h, ih]

/-- An invocation observation with an erased immediate segment is excluded.
This is a local boundary fact; it does not yet exclude erasedTransaction24. -/
theorem reached_invoke_not_erased26 (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 read step)
    (parent : List Nat) (k : Nat) (i : Invocation) (s : State) (out : Observation)
    (observed : step parent k (.invoke i) s out) : out.segment ≠ [] := by
  obtain ⟨a,ha,_⟩ := RuntimeCpiOccurrence25 parent k (.invoke i) s out observed
  rw [ha]
  exact List.cons_ne_nil _ _

/-- Index uniqueness is of an occurrence PATH, not of equal instruction values.
Existence of a settlement's path in the supplied tree is still a separate task. -/
theorem occurrence_pair_unique26 (path : List Nat) (ri ci rj cj : Nat)
    (first : path = [ri,ci]) (second : path = [rj,cj]) : ri = rj ∧ ci = cj := by
  simpa only [List.cons.injEq, List.nil.injEq, and_true] using first.symm.trans second

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @rejecting_step_total
#check @occurrence25_satisfier
#check @occurrence25_violator
#check @step_signatures
#check @ordered_operational_correspondence26
#check @reached_invoke_not_erased26
#check @occurrence_pair_unique26
#print axioms rejecting_step_total
#print axioms occurrence25_satisfier
#print axioms occurrence25_violator
#print axioms step_signatures
#print axioms ordered_operational_correspondence26
#print axioms reached_invoke_not_erased26
#print axioms occurrence_pair_unique26
end AspisRefine.Occurrence25
end
