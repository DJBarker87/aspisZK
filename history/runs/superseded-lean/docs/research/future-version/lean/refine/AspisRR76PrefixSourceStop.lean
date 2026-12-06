import AspisRR68SavesStructured

/-! First missing source fact for the producing-prefix attachment. This is
NOT added to HonestCodeWellFormed3 or assumed by a transport theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round76
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Necessary row-zero receipt, deliberately weaker than the full chained
state attachment. The log is THIS call's actual Program reads, not history,
annotations, or a freely supplied path. Includes cached and rejected reads. -/
def Row0BeforeChallenge (x : Public) (log : List (Bytes × State)) : Prop :=
  ∀ (i : Nat) (s v : State), log[i]? = some (Fixed.challengeInput s,v) →
    ∃ (j : Nat) (c1 w : State), j < i ∧
      log[j]? = some (Fixed.semanticStartAddress x c1,w)

/-- Exact source attachment still owed by the code parameter. No conclusion
about Collision, queried, acceptance, or a probability law is assumed. -/
def CodeRow0BeforeChallenge {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    Row0BeforeChallenge x (eval (complete h.table H) (code seed x h)).1

/-- Nonempty local violator: a real challenge read with no producing prefix. -/
theorem row0_violator (x : Public) (s v : State) :
    ¬ Row0BeforeChallenge x [(Fixed.challengeInput s,v)] := by
  intro good
  obtain ⟨j,c1,w,lt,_⟩ := good 0 s v rfl
  omega

theorem start_ne_challenge (x : Public) (c1 t : State) :
    Fixed.semanticStartAddress x c1 ≠ Fixed.challengeInput t := by
  intro eq
  have len := congrArg List.length eq
  simp only [Fixed.semanticStartAddress,Fixed.challengeInput,
    AspisR1.RawTranscriptFrameBytes.publicInit,List.length_append,
    List.length_singleton,bytes_length] at len
  have domain : AspisR1.RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  rw [domain] at len
  omega

/-- Nonempty local satisfier. This guards ONLY the missing row-zero receipt;
it deliberately makes no assertion that s is derived from that receipt. -/
theorem row0_satisfier (x : Public) (c1 w s v : State)
    :
    Row0BeforeChallenge x
      [(Fixed.semanticStartAddress x c1,w),(Fixed.challengeInput s,v)] := by
  intro i t a hit
  cases i with
  | zero =>
    have eq := congrArg Prod.fst (Option.some.inj hit)
    exact False.elim (start_ne_challenge x c1 t eq)
  | succ i =>
    cases i with
    | zero => exact ⟨0,c1,w,by omega,rfl⟩
    | succ i => simp at hit

/-- Actual oracle Program, not a frame-address independence example. Its
returned private run is empty; provider/log conformance is NOT claimed. -/
def unprefixedCode (s : State) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .ask (Fixed.challengeInput s) fun _ =>
    .done (Round47.replay x h ⟨[],[],none⟩)

theorem code_violator (x : Public) (s : State) :
    ¬ CodeRow0BeforeChallenge (unprefixedCode s) := by
  intro good
  exact row0_violator x s s
    (good () x Provenance.empty.history (fun _ => s))

/-- HonestCodeWellFormed3 alone checks the returned private run. This shows
non-implication from that predicate ALONE, not from the provider/joint-law
premises together, and is not an accepted-context counterexample. -/
theorem old_honest_allows (s : State) :
    Round68.HonestCodeWellFormed3 (unprefixedCode s) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro seed x h H
    exact Round54.honest_satisfier.1 seed x h H
  · intro seed x h H
    exact Round54.honest_satisfier.2 seed x h H
  · intro seed x h H
    exact Round68.honest_satisfier.2 seed x h H

theorem code_satisfier : CodeRow0BeforeChallenge Round49.emptyCode := by
  intro seed x h H i s v hit
  simp [Round49.emptyCode,eval] at hit

#print axioms start_ne_challenge
#print axioms row0_violator
#print axioms row0_satisfier
#print axioms code_violator
#print axioms old_honest_allows
#print axioms code_satisfier
end AspisRR.Round76
end
