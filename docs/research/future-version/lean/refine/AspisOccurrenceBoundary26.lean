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
    AspisContracts.RuntimeCpi.occurrence25 (fun _ _ _ _ => True) read rejectingStep := by
  constructor
  · intro parent k op s
    exact ⟨fun _ => ⟨_,rfl⟩, fun _ => True.intro⟩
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

/-- Independent successful test interpreter. Its callee has no descendants
and leaves accounts unchanged. It is not an actual validator instance. -/
def enteringAttempt (parent : List Nat) (k : Nat) (i : Invocation) (s : State) : Attempt :=
  let entry := beforeInvoke i s
  let f : Frame := ⟨i.instruction, i.infos, [], entry.accounts, entry.accounts,
    .ok (), .atom entry.accounts entry.accounts⟩
  ⟨parent ++ [k], i.caller, i.instruction, i.infos, i.method.seeds,
    entry, entry, .ok (), some f⟩

def enteringObservation (read : Reads) (parent : List Nat) (k : Nat)
    (op : Operation) (s : State) : Observation :=
  match op with
  | .silent result after => ⟨result, after, [], k, []⟩
  | .invoke i =>
    let a := enteringAttempt parent k i s
    ⟨(finish read i a).1, a.after, [a], k+1,
      actionsBefore i ++ [.attempt a] ++ (finish read i a).2⟩

def enteringStep (read : Reads) : Step := fun parent k op s out =>
  out = enteringObservation read parent k op s

theorem entering_step_total (read : Reads) (parent : List Nat) (k : Nat)
    (op : Operation) (s : State) : ∃ out, enteringStep read parent k op s out := ⟨_, rfl⟩

theorem entering_step_satisfier (read : Reads) :
    AspisContracts.RuntimeCpi.occurrence25 (fun _ _ _ _ => True) read (enteringStep read) := by
  constructor
  · intro parent k op s
    exact ⟨fun _ => ⟨_,rfl⟩, fun _ => True.intro⟩
  intro parent k op s out h
  change out = enteringObservation read parent k op s at h
  subst out
  cases op with
  | silent result after => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | invoke i =>
    refine ⟨enteringAttempt parent k i s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · intro _; exact ⟨_,rfl⟩

/-- Incorrect observation interpreter: erases an invocation attempt. -/
def erasingStep : Step := fun parent k op s out =>
  out = { rejectingObservation parent k op s with segment := [] }

theorem occurrence25_violator (read : Reads) (i : Invocation) (s : State) :
    ¬ AspisContracts.RuntimeCpi.occurrence25 (fun _ _ _ _ => True) read erasingStep := by
  intro h
  have bad := h.2 [] 0 (.invoke i) s
    { rejectingObservation [] 0 (.invoke i) s with segment := [] } rfl
  obtain ⟨a,ha,_⟩ := bad
  change ([] : List Attempt) = [a] at ha
  cases ha

/-- The coverage clause rules out losing a reached invoke by supplying no
observation. It does not derive Reached from SourceCall21. -/
theorem reached_invocation_attempt26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (i : Invocation) (s : State)
    (sourceReached : reached parent k (.invoke i) s) :
    ∃ out a, step parent k (.invoke i) s out ∧ out.segment = [a] ∧
      a.path = parent ++ [k] ∧ out.cursor = k+1 := by
  obtain ⟨out,ho⟩ := (RuntimeCpiOccurrence25.1 parent k (.invoke i) s).mp sourceReached
  obtain ⟨a,ha,hp,hc,_⟩ := RuntimeCpiOccurrence25.2 parent k (.invoke i) s out ho
  exact ⟨out,a,ho,ha,hp,hc⟩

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

theorem step_signatures (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (op : Operation) (s : State) (out : Observation)
    (observed : step parent k op s out) :
    out.segment.map Attempt.signature = signatures op := by
  have h := RuntimeCpiOccurrence25.2 parent k op s out observed
  cases op with
  | silent result after => rw [h.2.2.1]; rfl
  | invoke i =>
    obtain ⟨a,ha,_,_,hc,hi,hf,hs,_⟩ := h
    simp only [ha, List.map_cons, List.map_nil, signatures, Attempt.signature, hc,hi,hf,hs]

/-- Conditional ordered multiplicity for an OPERATIONAL DERIVATION.
This does not assert that SourceCall21 supplies that derivation. -/
theorem ordered_operational_correspondence26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (s : State) (ops : List Operation)
    (outs : List Observation) (endCursor : Nat) (after : State)
    (evaluation : Sequence step parent k s ops outs endCursor after) :
    observedSignatures outs = reachedSignatures ops := by
  induction evaluation with
  | nil => rfl
  | stop k s op out h _ =>
    simpa only [observedSignatures,reachedSignatures,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using step_signatures reached read step RuntimeCpiOccurrence25 parent k op s out h
  | next k s op out ops outs endCursor after h _ rest ih =>
    simp only [observedSignatures, reachedSignatures,List.flatMap_cons] at ih ⊢
    rw [step_signatures reached read step RuntimeCpiOccurrence25 parent k op s out h, ih]

/-- An invocation observation with an erased immediate segment is excluded.
This is a local boundary fact; it does not yet exclude erasedTransaction24. -/
theorem reached_invoke_not_erased26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (i : Invocation) (s : State) (out : Observation)
    (observed : step parent k (.invoke i) s out) : out.segment ≠ [] := by
  obtain ⟨a,ha,_⟩ := RuntimeCpiOccurrence25.2 parent k (.invoke i) s out observed
  rw [ha]
  exact List.cons_ne_nil _ _

/-- Index uniqueness is of an occurrence PATH, not of equal instruction values.
Existence of a settlement's path in the supplied tree is still a separate task. -/
theorem occurrence_pair_unique26 (path : List Nat) (ri ci rj cj : Nat)
    (first : path = [ri,ci]) (second : path = [rj,cj]) : ri = rj ∧ ci = cj := by
  simpa only [List.cons.injEq, and_true] using first.symm.trans second


def invocationCount : Operation → Nat
  | .invoke _ => 1
  | .silent _ _ => 0

def invocationCountList (ops : List Operation) : Nat := (ops.map invocationCount).sum

def attempts (outs : List Observation) : List Attempt := outs.flatMap Observation.segment

def paths (parent : List Nat) (k : Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => (parent ++ [k]) :: paths parent (k+1) n

private theorem paths_add (parent : List Nat) (k m n : Nat) :
    paths parent k (m+n) = paths parent k m ++ paths parent (k+m) n := by
  induction m generalizing k with
  | zero => simp [paths]
  | succ m ih =>
    simpa [paths, Nat.succ_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (congrArg (List.cons (parent ++ [k])) (ih (k+1)))

theorem step_cursor26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (op : Operation) (s : State) (out : Observation)
    (observed : step parent k op s out) : out.cursor = k + invocationCount op := by
  have h := RuntimeCpiOccurrence25.2 parent k op s out observed
  cases op with
  | silent result after => simpa [invocationCount] using h.2.2.2.1
  | invoke i => obtain ⟨a,_,_,hc,_⟩ := h; exact hc

theorem step_paths26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (op : Operation) (s : State) (out : Observation)
    (observed : step parent k op s out) :
    out.segment.map Attempt.path = paths parent k (invocationCount op) := by
  have h := RuntimeCpiOccurrence25.2 parent k op s out observed
  cases op with
  | silent result after => rw [h.2.2.1]; rfl
  | invoke i =>
    obtain ⟨a,ha,hp,_⟩ := h
    simp only [ha, List.map_cons, List.map_nil, hp, invocationCount, paths]

/-- Every observed attempt, including rejection, gets the next cursor. -/
theorem operational_cursor26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (s : State) (ops : List Operation)
    (outs : List Observation) (endCursor : Nat) (after : State)
    (evaluation : Sequence step parent k s ops outs endCursor after) :
    endCursor = k + invocationCountList ops := by
  induction evaluation with
  | nil => simp [invocationCountList]
  | stop k s op out h _ =>
    simpa [invocationCountList] using step_cursor26 reached read step RuntimeCpiOccurrence25 parent k op s out h
  | next k s op out ops outs ec after h _ rest ih =>
    rw [ih, step_cursor26 reached read step RuntimeCpiOccurrence25 parent k op s out h]
    simp [invocationCountList, Nat.add_assoc]

theorem operational_paths26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (parent : List Nat) (k : Nat) (s : State) (ops : List Operation)
    (outs : List Observation) (endCursor : Nat) (after : State)
    (evaluation : Sequence step parent k s ops outs endCursor after) :
    (attempts outs).map Attempt.path = paths parent k (invocationCountList ops) := by
  induction evaluation with
  | nil => rfl
  | stop k s op out h _ =>
    simpa [attempts, invocationCountList] using step_paths26 reached read step RuntimeCpiOccurrence25 parent k op s out h
  | next k s op out ops outs ec after h _ rest ih =>
    simp only [attempts] at ih
    simp only [attempts, List.flatMap_cons, List.map_append]
    rw [step_paths26 reached read step RuntimeCpiOccurrence25 parent k op s out h, ih,
      step_cursor26 reached read step RuntimeCpiOccurrence25 parent k op s out h]
    simpa [invocationCountList] using (paths_add parent k (invocationCount op) (invocationCountList ops)).symm

private theorem paths_lookup (parent : List Nat) (k n ci : Nat) (path : List Nat)
    (h : (paths parent k n)[ci]? = some path) : path = parent ++ [k+ci] := by
  induction n generalizing k ci with
  | zero => simp [paths] at h
  | succ n ih =>
    cases ci with
    | zero => simpa [paths] using h.symm
    | succ ci =>
      have hh : (paths parent (k+1) n)[ci]? = some path := by simpa [paths] using h
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k+1) ci hh

/-- Unique indices for each observed OPERATIONAL attempt, starting at an actual
root position supplied by transaction evaluation. No equality of instructions
is used. The supplied-root/emitted-evaluator instance is not established here. -/
theorem operational_attempt_attribution26 (reached : Reached) (read : Reads) (step : Step)
    (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step)
    (ri : Nat) (s : State) (ops : List Operation) (outs : List Observation)
    (endCursor : Nat) (after : State)
    (evaluation : Sequence step [ri] 0 s ops outs endCursor after)
    (ci : Nat) (a : Attempt) (lookup : (attempts outs)[ci]? = some a) :
    a.path = [ri,ci] ∧ ∃! index : Nat × Nat, a.path = [index.1,index.2] := by
  have hp := operational_paths26 reached read step RuntimeCpiOccurrence25 [ri] 0 s ops outs endCursor after evaluation
  have hh := congrArg (fun xs => xs[ci]?) hp
  simp only [List.getElem?_map, lookup, Option.map_some] at hh
  have ha := paths_lookup [ri] 0 (invocationCountList ops) ci a.path hh.symm
  simp only [Nat.zero_add, List.cons_append, List.nil_append] at ha
  refine ⟨ha, ⟨(ri,ci), ha, ?_⟩⟩
  intro index hi
  rcases index with ⟨rj,cj⟩
  obtain ⟨hr,hc⟩ := occurrence_pair_unique26 a.path rj cj ri ci hi ha
  exact Prod.ext hr hc

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @reached_invocation_attempt26
#print axioms reached_invocation_attempt26
#check @step_cursor26
#print axioms step_cursor26
#check @step_paths26
#print axioms step_paths26
#check @operational_cursor26
#print axioms operational_cursor26
#check @operational_paths26
#print axioms operational_paths26
#check @operational_attempt_attribution26
#print axioms operational_attempt_attribution26
#check @entering_step_total
#print axioms entering_step_total
#check @entering_step_satisfier
#print axioms entering_step_satisfier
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
