import AspisRR77TranscriptChained

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Shape fact only; no concrete oracle values are normalized. -/
theorem producing_ne_challenge (x : Public) (c1 s t : State)
    (payload : Nat → Bytes) (n : Nat) :
    producingInput x c1 payload n s ≠ Fixed.challengeInput t := by
  unfold producingInput
  split
  · exact Round76.start_ne_challenge x c1 t
  · split
    · intro eq
      have len := congrArg List.length eq
      simp [AspisR1.RawTranscriptFrameBytes.rowZero,Fixed.challengeInput,bytes_length] at len
    · split
      · intro eq
        have len := congrArg List.length eq
        simp [AspisR1.RawTranscriptFrameBytes.reseed,
          AspisR1.RawTranscriptFrameBytes.openingDomain,Fixed.challengeInput,bytes_length] at len
      · all_goals
          repeat' first | split
          all_goals
            intro eq
            first
            | have len := congrArg List.length eq
              simp [AspisR1.RawTranscriptFrameBytes.absorb,Fixed.openingAbsorbAddress,
                Fixed.challengeInput,bytes_length] at len
              omega
            | have tail := congrArg (fun a : Bytes => a.drop 32) eq
              simp [Fixed.advanceInput,Fixed.challengeInput,List.drop_append,bytes_length] at tail

def buildProgram (x : Public) (c1 : State) (payload : Nat → Bytes) :
    Nat → Program Bytes State State
  | 0 => .ask (Fixed.semanticStartAddress x c1) fun s => .done s
  | n+1 => bind (buildProgram x c1 payload n) fun s =>
      .ask (producingInput x c1 payload (n+1) s) fun t => .done t

def buildState (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) : Nat → State
  | 0 => H (Fixed.semanticStartAddress x c1)
  | n+1 => H (producingInput x c1 payload (n+1) (buildState H x c1 payload n))

def buildLog (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) : Nat → List (Bytes × State)
  | 0 => [(Fixed.semanticStartAddress x c1,buildState H x c1 payload 0)]
  | n+1 => buildLog H x c1 payload n ++
      [(producingInput x c1 payload (n+1) (buildState H x c1 payload n),
        buildState H x c1 payload (n+1))]

theorem build_eval (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) (n : Nat) :
    eval H (buildProgram x c1 payload n) =
      (buildLog H x c1 payload n,buildState H x c1 payload n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [buildProgram,eval_bind,ih,eval,buildLog,buildState]

theorem build_length (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) (n : Nat) :
    (buildLog H x c1 payload n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildLog,ih]

theorem chain_append (x : Public) (log tail : List (Bytes × State))
    (c1 : State) (payload : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 payload n j s) :
    ChainAt x (log ++ tail) c1 payload n j s := by
  induction chain with
  | start j s read =>
    exact .start j s (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)
  | step n j k s t prior earlier bound read ih =>
    exact .step n j k s t ih earlier bound
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)
  | resume32 n j k s t prior selected earlier read ih =>
    exact .resume32 n j k s t ih selected earlier
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]; exact read)

theorem build_chain (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) (n : Nat) (hn : n ≤ 88) :
    ChainAt x (buildLog H x c1 payload n) c1 payload n n (buildState H x c1 payload n) := by
  induction n with
  | zero => exact .start 0 _ rfl
  | succ n ih =>
    apply ChainAt.step n n (n+1) _ _
      (chain_append x _ _ c1 payload n n _ (ih (by omega))) (by omega) (by omega)
    simp [buildLog,List.getElem?_append,build_length]

theorem build_no_challenge (H : Bytes → State) (x : Public) (c1 : State)
    (payload : Nat → Bytes) (n : Nat) (s v : State) :
    (Fixed.challengeInput s,v) ∉ buildLog H x c1 payload n := by
  induction n with
  | zero =>
    simp only [buildLog,List.mem_singleton]
    intro eq
    exact Round76.start_ne_challenge x c1 s (congrArg Prod.fst eq).symm
  | succ n ih =>
    simp only [buildLog,List.mem_append,List.mem_singleton,not_or]
    refine ⟨ih,?_⟩
    intro eq
    exact producing_ne_challenge x c1 _ s payload (n+1) (congrArg Prod.fst eq).symm

/-- A genuine nonempty full chain through row 31 and all eight Q22 states.
Its returned private run is empty, so this guards satisfiability of the code
predicate; it does not claim provider conformance or acceptance. -/
def chainedCode (c1 : State) (payload : Nat → Bytes) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => bind (buildProgram x c1 payload 71) fun s =>
    .ask (Fixed.challengeInput s) fun _ => .done (Round47.replay x h ⟨[],[],none⟩)

theorem chained_satisfier (c1 : State) (payload : Nat → Bytes) :
    HonestCodeWellFormed4 (chainedCode c1 payload) := by
  constructor
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro seed x h H
      simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round54.honest_satisfier.1 seed x h H
    · intro seed x h H
      simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round54.honest_satisfier.2 seed x h H
    · intro seed x h H
      simpa [chainedCode,Round49.emptyCode,eval_bind,build_eval,eval] using Round68.honest_satisfier.2 seed x h H
  · intro seed x h H i s v hit
    let K := complete h.table H
    have he : (eval K (chainedCode c1 payload seed x h)).1 =
        buildLog K x c1 payload 71 ++
          [(Fixed.challengeInput (buildState K x c1 payload 71),
            K (Fixed.challengeInput (buildState K x c1 payload 71)))] := by
      simp [chainedCode,eval_bind,build_eval,eval]
    rw [he] at hit
    have mem := List.mem_of_getElem? hit
    rcases List.mem_append.mp mem with old | last
    · exact False.elim (build_no_challenge K x c1 payload 71 s v old)
    · have eq := congrArg Prod.fst (List.mem_singleton.mp last)
      have states : s = buildState K x c1 payload 71 := by
        have take := congrArg (fun a : Bytes => a.take 32) eq
        simp [Fixed.challengeInput,List.take_append,bytes_length] at take
        exact List.ofFn_injective take
      subst s
      have hi : i = 72 := by
        by_contra ne
        have before : i < (buildLog K x c1 payload 71).length := by
          have bound := (List.getElem?_eq_some_iff.mp hit).1
          simp only [List.length_append,List.length_singleton,build_length] at bound
          rw [build_length]
          omega
        rw [List.getElem?_append_left before] at hit
        exact build_no_challenge K x c1 payload 71 _ _ (List.mem_of_getElem? hit)
      subst i
      refine ⟨c1,payload,71,71,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_⟩
      rw [he]
      exact chain_append x _ _ c1 payload 71 71 _ (build_chain K x c1 payload 71 (by omega))

theorem satisfier_nonempty (H : Bytes → State) (c1 : State)
    (payload : Nat → Bytes) (x : Public) (h : History) :
    (eval H (chainedCode c1 payload () x h)).1.length = 73 := by
  simp [chainedCode,eval_bind,build_eval,eval,build_length]

#print axioms producing_ne_challenge
#print axioms build_eval
#print axioms build_length
#print axioms chain_append
#print axioms build_chain
#print axioms build_no_challenge
#print axioms chained_satisfier
#print axioms satisfier_nonempty
end AspisRR.Round77
end
