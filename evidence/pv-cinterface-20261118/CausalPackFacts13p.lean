import CausalPackPost13p

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude

theorem closedReplay_success_count13p (a : ArithFinal13p) (x : Public)
    (p : Publication) (H : Hash) (fuel n : Nat) (vs out : List State)
    (ok : (closedReplay13p a x p H fuel n vs).2 = .ok out) :
    (closedReplay13p a x p H fuel n vs).1.length = fuel ∧
      out.length = vs.length + fuel := by
  induction fuel generalizing n vs with
  | zero =>
    cases he : replayError13p a x p n vs with
    | some why => simp [closedReplay13p,he] at ok
    | none =>
      simp only [closedReplay13p,he] at ok
      cases ok
      simp [closedReplay13p,he]
  | succ k ih =>
    cases he : replayError13p a x p n vs with
    | some why => simp [closedReplay13p,he] at ok
    | none =>
      simp only [closedReplay13p,he] at ok ⊢
      obtain ⟨h1,h2⟩ := ih (n+1) (vs ++ [H (replayAddress13p x p n vs)]) ok
      simp only [List.length_cons,h1,List.length_append,List.length_nil] at *
      constructor <;> omega

/-- Node-copy errors also retain all 136 reads, because merging follows the
seven final blocks. Replay terminal paths retain exactly the closedReplay
prefix, as packPost13p_eval states, with no final block. -/
theorem packPost13p_count (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (vs : List State)
    (ok : (closedReplay13p a x p H 115 0 []).2 = .ok vs) :
    (eval H (packPost13p a x p)).1.length = 136 := by
  rw [packPost13p_eval]
  simp only [closedPack13p,ok,List.length_append,finalCode13p_count]
  have h := (closedReplay_success_count13p a x p H 115 0 [] vs ok).1
  omega

/-- A terminal replay returns the exact prefix ending at the failing check.
No read at that check or at any later check has happened. Together with the
closed recurrence this identifies addresses AND answers on every error path. -/
theorem replay_terminal_prefix13p (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (fuel n : Nat) (vs : List State) (why : PackError13p)
    (terminal : (closedReplay13p a x p H fuel n vs).2 = .error why) :
    let tr := (closedReplay13p a x p H fuel n vs).1
    tr.length ≤ fuel ∧
    replayError13p a x p (n+tr.length) (vs ++ tr.map Prod.snd) = some why := by
  induction fuel generalizing n vs with
  | zero =>
    cases he : replayError13p a x p n vs with
    | none => simp [closedReplay13p,he] at terminal
    | some err =>
      simp only [closedReplay13p,he,Except.error.injEq] at terminal
      subst err
      simpa [closedReplay13p,he] using he
  | succ k ih =>
    cases he : replayError13p a x p n vs with
    | some err =>
      simp only [closedReplay13p,he,Except.error.injEq] at terminal
      subst err
      simpa [closedReplay13p,he] using he
    | none =>
      simp only [closedReplay13p,he] at terminal ⊢
      have ht := ih (n+1) (vs ++ [H (replayAddress13p x p n vs)]) terminal
      obtain ⟨hle,hcheck⟩ := ht
      constructor
      · simp only [List.length_cons]; omega
      · simpa only [List.length_cons,List.map_cons,List.append_assoc,
          List.singleton_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcheck

/-- Pure interpreter driven by a finite answer sequence. Exhaustion is an
Option failure of THIS interpreter, not a new pack terminal outcome. -/
def answerRun13p {O : Type} : Program Bytes State O → List State → Option O
  | .done o,_ => some o
  | .ask _ k,v::vs => answerRun13p (k v) vs
  | .ask _ _,[] => none

theorem answerRun13p_eval {O : Type} (prog : Program Bytes State O) (H : Hash)
    (suffix : List State) :
    answerRun13p prog (((eval H prog).1.map Prod.snd) ++ suffix) =
      some (eval H prog).2 := by
  induction prog with
  | done o => rfl
  | ask addr k ih =>
    simpa only [eval,List.map_cons,List.cons_append,answerRun13p] using (ih (H addr))

def packFactor13p (a : ArithFinal13p) (x : Public) (p : Publication) :
    List State → Option PackResult13p := answerRun13p (packPost13p a x p)

/-- Privacy-composition factorisation: for fixed public arithmetic, x and p,
the complete result (certificate AND merged slots, or terminal error) factors
through precisely the received answers. There is no private-input premise. -/
theorem packPost13p_factorisation (a : ArithFinal13p) (x : Public)
    (p : Publication) (H : Hash) :
    packFactor13p a x p ((eval H (packPost13p a x p)).1.map Prod.snd) =
      some (eval H (packPost13p a x p)).2 := by
  simpa only [packFactor13p,List.append_nil] using
    answerRun13p_eval (packPost13p a x p) H []

/-- The next address is computed without H from the preceding answers. -/
def nextAsk13p {O : Type} : Program Bytes State O → List State → Option Bytes
  | .done _,_ => none
  | .ask addr _,[] => some addr
  | .ask _ k,v::vs => nextAsk13p (k v) vs

theorem nextAsk13p_eval {O : Type} (prog : Program Bytes State O) (H : Hash)
    (n : Nat) :
    nextAsk13p prog (((eval H prog).1.map Prod.snd).take n) =
      ((eval H prog).1[n]?).map Prod.fst := by
  induction prog generalizing n with
  | done o => simp [eval,nextAsk13p]
  | ask addr k ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [eval,List.map_cons,List.take_succ_cons,nextAsk13p,
        List.getElem?_cons_succ] using ih (H addr) n

def finalNextAddress13p (a : ArithFinal13p) (x : Public) (p : Publication)
    (replay earlierFinal : List State) : Option Bytes :=
  nextAsk13p (finalCode13p a x p replay) earlierFinal

/-- Each of the 21 final addresses uses x,p, the replayed answers, and ONLY
earlier final answers. In particular row39 is asked even though the final
fold is discarded; its absorb determines squeeze/advance addresses. -/
theorem final_reads_determined13p (a : ArithFinal13p) (x : Public) (p : Publication)
    (replay : List State) (H : Hash) (i : Nat) :
    finalNextAddress13p a x p replay
      (((eval H (finalCode13p a x p replay)).1.map Prod.snd).take i) =
      ((eval H (finalCode13p a x p replay)).1[i]?).map Prod.fst :=
  nextAsk13p_eval (finalCode13p a x p replay) H i

/-- Membership transports answers, without any slot indices. This does NOT
assert the outstanding publication-to-replay membership obligation. -/
theorem reread_answer13p {O : Type} (H : Hash) (publishing : Program Bytes State O)
    (addr : Bytes) (v : State) (mem : (addr,v) ∈ (eval H publishing).1) :
    H addr = v := (eval_answers8 H publishing (addr,v) mem).symm

/-- All terminal decisions are deterministic functions of the same received
prefix. Applying this to an actual honest publication still needs arithmetic
encoder/decoder agreement, not just address membership. -/
theorem replay_check_transport13p (a : ArithFinal13p) (x : Public) (p : Publication)
    (n : Nat) (vs ws : List State) (same : vs = ws) :
    replayError13p a x p n vs = replayError13p a x p n ws := congrArg _ same

#print axioms closedReplay_success_count13p
#print axioms packPost13p_count
#print axioms replay_terminal_prefix13p
#print axioms packPost13p_factorisation
#print axioms final_reads_determined13p
#print axioms reread_answer13p
#print axioms replay_check_transport13p
end PVSim.Causal
end
