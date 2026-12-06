import AspisRR115OriginGate

/-! The additional test uses only logged producers and strict-prefix inputs.
No current answer, future oracle, or completed observation is an argument. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- State i is determined precisely when the absorb and all its advances
through i have answers in the strict prefix. The witness contains only data. -/
def Determined (log : List (Bytes × State)) (a : Bytes) (i : Nat) (v : State) : Prop :=
  ∃ states : Nat → State, (a,states 0) ∈ log ∧
    (∀ n, n < i → (Fixed.advanceInput (states n),states (n+1)) ∈ log) ∧ states i = v

/-- Eligible' plus absence of every prefix-determined squeeze of the decoded
chain. The existing selector and decoded block/kind/owner remain unchanged. -/
def EarliestEligible (f : Round105.Prefix) (s : Round105.Selection) : Prop :=
  Round110.Eligible' f s ∧
  ∀ (i : Fin 8) (v : State),
    Determined f.log (Round113.selectedAbsorb f s) i.val v →
    ∀ answer, (Fixed.challengeInput v,answer) ∉ f.log

/-- An actual stopped-prefix program computes the test. This does not evaluate
the current query, any undetermined state, or the suffix. -/
def checkProgram {O : Type} (j : Nat) (T : Trace SRun O) : Program Bytes State Bool :=
  bind (Round105.prefixProgram j T [] []) (fun f => .done
    (match f with
    | none => false
    | some p => match Round110.selector p with
      | none => false
      | some s => decide (EarliestEligible p s)))

theorem prefix_checkable {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (j : Nat) :
    (eval H (checkProgram j T)).2 =
      match ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut with
      | none => false
      | some p => match Round110.selector p with
        | none => false
        | some s => decide (EarliestEligible p s) := by
  simp only [checkProgram,eval_bind,eval]
  rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
    ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
      Round105.prefixProgram_eval H T j [] []]

/-- Prefix replay identifies any determined state; no all-eight freshness
or collision exclusion is assumed by this elementary lemma. -/
theorem determined_eq (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1) (a : Bytes) (i : Nat) (v : State)
    (known : Determined log a i v) : v = Round102.chainState H a i := by
  obtain ⟨states,start,steps,eq⟩ := known
  rw [← eq]
  exact Round110.prefixChain_states H log consistent a states i start steps i (le_refl _)

/-- In particular the selected current block is determined by the prefix. -/
theorem current_determined (f : Round105.Prefix) (s : Round105.Selection)
    (eligible : Round110.Eligible' f s) :
    ∃ v, Determined f.log (Round113.selectedAbsorb f s) s.block.val v ∧
      f.address = Fixed.challengeInput v := by
  obtain ⟨x,k,states,frame,na,start,steps,address⟩ :=
    Round113.selectedAbsorb_spec f s eligible
  exact ⟨states s.block.val,⟨states,start,steps,rfl⟩,address⟩

/-- All-eight absence at an earliest cut implies the new prefix test.
The premise is the deterministic receipt supplied by round 103, transported
to the selected chain by round 113; it is not an added game hypothesis. -/
theorem of_all_absent (H : Bytes → State) (f : Round105.Prefix) (s : Round105.Selection)
    (consistent : ∀ av ∈ f.log, av.2 = H av.1)
    (eligible : Round110.Eligible' f s)
    (absent : ∀ i : Fin 8, ∀ answer,
      (Fixed.challengeInput (Round102.chainState H (Round113.selectedAbsorb f s) i.val),answer)
        ∉ f.log) : EarliestEligible f s := by
  refine ⟨eligible,?_⟩
  intro i v known answer
  rw [determined_eq H f.log consistent _ i.val v known]
  exact absent i answer

/-- Once any determined squeeze of this chain is logged, no later prefix
with the same selected absorb can satisfy EarliestEligible. -/
theorem later_excluded (f g : Round105.Prefix) (s t : Round105.Selection)
    (sub : ∀ av ∈ f.log, av ∈ g.log)
    (eligible : Round110.Eligible' f s)
    (sameChain : Round113.selectedAbsorb f s = Round113.selectedAbsorb g t)
    (queried : ∃ answer, (f.address,answer) ∈ g.log) :
    ¬ EarliestEligible g t := by
  intro later
  obtain ⟨v,⟨states,start,steps,eq⟩,address⟩ := current_determined f s eligible
  have known : Determined g.log (Round113.selectedAbsorb g t) s.block.val v :=
    ⟨states,by rw [← sameChain]; exact sub _ start,
      (fun n hn => sub _ (steps n hn)),eq⟩
  obtain ⟨answer,hit⟩ := queried
  rw [address] at hit
  exact later.2 s.block v known answer hit

#print axioms prefix_checkable
#print axioms determined_eq
#print axioms current_determined
#print axioms of_all_absent
#print axioms later_excluded
end AspisRR.Round116
end
