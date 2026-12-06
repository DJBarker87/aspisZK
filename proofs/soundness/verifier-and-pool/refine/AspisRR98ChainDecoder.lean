import AspisRR98RootParser
import AspisRR77QueryReceipts

/-! Backward traversal of recorded producers. The decoder has no oracle,
current answer, accepted proof, or future history argument. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired Round77
attribute [local instance] Classical.propDecidable

def producer (log : List (Bytes × State)) (s : State) : Option Bytes :=
  if h : ∃ a, (a,s) ∈ log then some (Classical.choose h) else none

def predecessor (n : Nat) (a : Bytes) : Option State :=
  if n = 55 then BinRawByteCollisionTargets.trailing a else BinRawByteCollisionTargets.fixed 0 a

def traceBack (log : List (Bytes × State)) : Nat → Nat → State → Option Bytes
  | 0,_,s => producer log s
  | fuel+1,n,s => do
      let a ← producer log s
      let t ← predecessor n a
      traceBack log fuel (n-1) t

def rootPhase (kind : Nat) : Nat := if kind = 0 then 0 else if kind = 1 then 5 else 62

def decodeRoot (log : List (Bytes × State)) (a : Bytes) (kind : Nat) : Option State := do
  let s ← BinRawByteCollisionTargets.fixed 0 a
  let frame ← traceBack log (64-rootPhase kind) 64 s
  let (root,k) ← inputRoot frame
  if k = kind then some root else none

def buildAddress (H : Bytes → State) (x : Public) (c : State) (p : Nat → Bytes) : Nat → Bytes
  | 0 => Fixed.semanticStartAddress x c
  | n+1 => producingInput x c p (n+1) (buildState H x c p n)

theorem buildAddress_state (H : Bytes → State) (x : Public) (c : State)
    (p : Nat → Bytes) (n : Nat) : H (buildAddress H x c p n) = buildState H x c p n := by
  cases n <;> rfl

theorem buildAddress_mem (H : Bytes → State) (x : Public) (c : State)
    (p : Nat → Bytes) (n : Nat) :
    (buildAddress H x c p n,buildState H x c p n) ∈ buildLog H x c p n := by
  cases n with
  | zero => exact List.mem_singleton_self _
  | succ n => exact List.mem_append_right _ (List.mem_singleton_self _)

theorem recorded_previous (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded H log x c p (n+1)) : BuildRecorded H log x c p n := by
  exact fun av mem => recorded av (List.mem_append_left _ mem)

theorem predecessor_producing (x : Public) (c s : State) (p : Nat → Bytes)
    (n : Nat) (nonzero : n ≠ 0) :
    predecessor n (producingInput x c p n s) = some s := by
  by_cases reseed : n = 55
  · subst n
    simp only [predecessor,if_pos rfl,producingInput,
      show (55:Nat) ≠ 0 by omega,show (55:Nat) ≠ 1 by omega,if_false,if_true,
      RawTranscriptFrameBytes.reseed,BinRawByteCollisionTargets.trailing_frame]
  · rw [predecessor,if_neg reseed]
    apply BinRawByteCollisionTargets.prefix_of_take
    unfold producingInput
    split_ifs <;> try contradiction
    all_goals simp [RawTranscriptFrameBytes.rowZero,RawTranscriptFrameBytes.absorb,
      Fixed.openingAbsorbAddress,Fixed.advanceInput,List.append_assoc,List.take_append,bytes_length]

theorem producer_exact (log : List (Bytes × State)) (s : State) (a : Bytes)
    (read : (a,s) ∈ log)
    (unique : ∀ b, (b,s) ∈ log → b = a) : producer log s = some a := by
  have existsRead : ∃ b, (b,s) ∈ log := ⟨a,read⟩
  rw [producer,dif_pos existsRead,unique _ (Classical.choose_spec existsRead)]

theorem producer_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (recorded : BuildRecorded H log x c p n) : producer log (buildState H x c p n) = some (buildAddress H x c p n) := by
    apply producer_exact _ _ _ (recorded _ (buildAddress_mem H x c p n))
    intro b mem
    have val := consistent _ mem
    have right := recorded _ (buildAddress_mem H x c p n)
    rw [← buildAddress_state H x c p n] at right
    apply injective b _ (by simpa only [show buildState H x c p n = H b from val] using mem) right
    exact val.symm.trans (buildAddress_state H x c p n).symm

theorem traceBack_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (fuel n : Nat) (bound : fuel ≤ n) (recorded : BuildRecorded H log x c p n) :
    traceBack log fuel n (buildState H x c p n) =
      some (buildAddress H x c p (n-fuel)) := by
  induction fuel generalizing n with
  | zero => simpa only [traceBack,Nat.sub_zero] using producer_build H log x c p n consistent injective recorded
  | succ fuel ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [traceBack,producer_build H log x c p (n+1) consistent injective recorded]
      change (predecessor (n+1) (producingInput x c p (n+1) (buildState H x c p n))).bind _ = _
      rw [predecessor_producing x c _ p (n+1) (by omega)]
      change traceBack log fuel n (buildState H x c p n) = _
      simpa only [Nat.succ_sub_succ_eq_sub] using
        ih n (by omega) (recorded_previous H log x c p n recorded)

/-- Generic decoder correctness. Its recorded-prefix and parsed-frame premises
are local interfaces, not claimed accepted-run or source assumptions. -/
theorem decodeRoot_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (kind : Nat) (root : State)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (recorded : BuildRecorded H log x c p 64) (phase : rootPhase kind ≤ 64)
    (parsed : inputRoot (buildAddress H x c p (rootPhase kind)) = some (root,kind)) :
    decodeRoot log (Fixed.challengeInput (buildState H x c p 64)) kind = some root := by
  have leading : BinRawByteCollisionTargets.fixed 0
      (Fixed.challengeInput (buildState H x c p 64)) = some (buildState H x c p 64) := by
    apply BinRawByteCollisionTargets.prefix_of_take
    simp [Fixed.challengeInput,List.take_append,bytes_length]
  rw [decodeRoot,leading]
  change (traceBack log (64-rootPhase kind) 64 (buildState H x c p 64)).bind _ = _
  rw [traceBack_build H log x c p consistent injective (64-rootPhase kind) 64 (by omega) recorded,
    Nat.sub_sub_self phase]
  change (inputRoot (buildAddress H x c p (rootPhase kind))).bind _ = _
  rw [parsed]
  simp

theorem decodeRoot_pre_answer (log log' : List (Bytes × State)) (a a' : Bytes)
    (kind : Nat) (sameLog : log = log') (sameInput : a = a') :
    decodeRoot log a kind = decodeRoot log' a' kind := by rw [sameLog,sameInput]

#print axioms buildAddress_state
#print axioms buildAddress_mem
#print axioms recorded_previous
#print axioms predecessor_producing
#print axioms producer_exact
#print axioms producer_build
#print axioms traceBack_build
#print axioms decodeRoot_build
#print axioms decodeRoot_pre_answer
end AspisRR.Round98
end
