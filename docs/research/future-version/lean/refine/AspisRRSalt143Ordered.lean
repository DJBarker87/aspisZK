import AspisRRSalt142Loop
import AspisRRSalt46Grammar

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt143
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46

/-- Retry exhaustion and a terminal error are distinct from acceptance. -/
inductive Exit where
  | accepted (attempt : Nat)
  | exhausted
  | terminal (attempt : Nat)
  deriving DecidableEq

/-- Execute the attempt before inspecting its verdict. Only rejection retries. -/
def orderedLoop (attempt : Nat → Program Bytes State (Option Bool)) :
    Nat → Nat → Program Bytes State Exit
  | k, 0 => bind (attempt k) fun v => .done <|
      match v with
      | none => .terminal k
      | some true => .accepted k
      | some false => .exhausted
  | k, r+1 => bind (attempt k) fun v =>
      match v with
      | none => .done (.terminal k)
      | some true => .done (.accepted k)
      | some false => orderedLoop attempt (k+1) r

/-- A family derives its salts and immediately consumes them in its nodeC tree.
No history-table fallback supplies a salt that has not been read. -/
def orderedFamily (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (f : Fin 3) (pay : Nat → Bytes) : Program Bytes State State :=
  bind (readList (famInputs P m s k f)) fun salts =>
    program nodeC (famAddr f.val pay (fun i => salts[i]?.getD 0)) 18 0

/-- Execute an adaptive squeeze plan and return every received answer in read
order. The plan chooses states, not the answer list passed to acceptance. -/
def receivedTranscript : Program State State Unit → Program Bytes State (List State)
  | .done _ => .done []
  | .ask st next => .ask (bytes st ++ [1]) fun c =>
      bind (receivedTranscript (next c)) fun cs => .done (c :: cs)

/-- One attempt constructs its acceptance input after the ordered family builds
and transcript reads. Private data is supplied separately from the salt tape.
`early = none` aborts; an early rejection does not build a tree. This is the
three-family stage model with adaptive squeezes, not a source refinement. -/
def orderedAttempt {Private : Type} (P : PubData)
    (privateInput : Nat → Nat → Private) (early : Private → Option Bool)
    (accept : Private → List State → Option Bool)
    (pay : Nat → Nat → Private → Nat → List State → Nat → Bytes)
    (transcript : Nat → Nat → Private → State → State → Program State State Unit)
    (m : Nat) (s : CallSeeds) (k : Nat) : Program Bytes State (Option Bool) :=
  let p := privateInput m k
  match early p with
  | none => .done none
  | some false => .done (some false)
  | some true =>
      bind (orderedFamily P m s k 0 (pay m k p 0 [])) fun r0 =>
      bind (orderedFamily P m s k 1 (pay m k p 1 [r0])) fun r1 =>
      bind (receivedTranscript (transcript m k p r0 r1)) fun cs =>
      bind (orderedFamily P m s k 2 (pay m k p 2 ([r0,r1] ++ cs))) fun _ =>
      .done (accept p cs)

/-- The corrected call places every acceptance decision inside its stage loop. -/
def orderedCall {Private : Type} (P : PubData)
    (privateInput : Nat → Nat → Private) (early : Private → Option Bool)
    (accept : Private → List State → Option Bool)
    (pay : Nat → Nat → Private → Nat → List State → Nat → Bytes)
    (transcript : Nat → Nat → Private → State → State → Program State State Unit)
    (m : Nat) (s : CallSeeds) : Program Bytes State Exit :=
  orderedLoop (orderedAttempt P privateInput early accept pay transcript m s) 0 7

/-- The old sampler is the salt-only specialisation of the retry mechanism.
This identifies its read log, not the ordered family execution with the old
sampler-then-code execution. No acceptance independence is assumed. -/
theorem legacy_instance (P : PubData) (acc : AccFn) (m : Nat)
    (s : CallSeeds) (H : Bytes → State) : ∀ r k,
    (eval H (orderedLoop (fun j => bind (readList (attemptInputs P m s j))
      (fun v => .done (some (acc m j v)))) k r)).1 =
      (eval H (loopR P acc m s k r)).1 := by
  intro r
  induction r with
  | zero =>
      intro k
      simp only [orderedLoop, loopR, eval_bind, readList_eval, eval, List.append_nil]
  | succ r ih =>
      intro k
      simp only [orderedLoop, loopR, eval_bind, readList_eval, eval]
      cases acc m k ((attemptInputs P m s k).map H) <;>
        simp only [eval, List.append_nil, ih]

/-- Read reordering is observable even when acceptance ignores both answers.
Thus ignoring the added acceptance input cannot by itself prove ordered-log
equality with the old batched execution. -/
theorem batching_changes_order (H : Bytes → State) :
    eval H (.ask ([] : Bytes) fun _ => .ask [0] fun _ => .done ()) ≠
      eval H (.ask [0] fun _ => .ask ([] : Bytes) fun _ => .done ()) := by
  intro h
  have e := congrArg (fun v : View Bytes State Unit => v.1.head?.map (fun p => p.1)) h
  simp [eval] at e

/-- A terminal error performs no retry, regardless of the remaining allowance. -/
theorem terminal_stops (attempt : Nat → Program Bytes State (Option Bool))
    (H : Bytes → State) (k r : Nat)
    (h : (eval H (attempt k)).2 = none) :
    eval H (orderedLoop attempt k r) = ((eval H (attempt k)).1, Exit.terminal k) := by
  cases r <;> simp [orderedLoop, eval_bind, h, eval]

#print axioms legacy_instance
#print axioms batching_changes_order
#print axioms terminal_stops
end AspisRR.RoundSalt143
end
