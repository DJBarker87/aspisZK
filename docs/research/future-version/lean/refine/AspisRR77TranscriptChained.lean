import AspisRR76PrefixSourceStop
import AspisRR50Authentication

/-! The authorized whole producing-chain clause. The client attachment is a
conformance item, not a theorem about Rust. No security event is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- State-producing inputs in source order. 0: public initialization;
1/2: row 0 absorb/advance; 3..54: rows 1..26 absorb/advance;
55: tag reseed of the row-26 advance answer; 56..63: rows 27..30;
64: row-31 absorb; 65..72: eight Q22 advances; 73..88: rows 32..39.
Squeezes do not update state. Payloads are the literal framed bytes on both semantic and opening rows. -/
def producingInput (x : Public) (c1 : State) (payload : Nat → Bytes)
    (n : Nat) (s : State) : Bytes :=
  if n = 0 then Fixed.semanticStartAddress x c1
  else if n = 1 then AspisR1.RawTranscriptFrameBytes.rowZero s
  else if n = 55 then AspisR1.RawTranscriptFrameBytes.reseed x.tag s
  else if n ≤ 54 then
    if n % 2 = 1 then AspisR1.RawTranscriptFrameBytes.absorb s ((n-1)/2) (payload ((n-1)/2))
    else Fixed.advanceInput s
  else if n ≤ 64 then
    if n % 2 = 0 then AspisR1.RawTranscriptFrameBytes.absorb s ((n-56)/2+27) (payload ((n-56)/2+27))
    else Fixed.advanceInput s
  else if 73 ≤ n ∧ n % 2 = 1 then
    AspisR1.RawTranscriptFrameBytes.absorb s ((n-73)/2+32) (payload ((n-73)/2+32))
  else Fixed.advanceInput s

/-- Exactly the phases whose state can be squeezed. Includes rejected calls,
early semantic challenges, all eight Q22 blocks, and final rho. -/
def ChallengePhase (n : Nat) : Prop :=
  (n ≤ 53 ∧ n % 2 = 1) ∨
  (56 ≤ n ∧ n ≤ 64 ∧ n % 2 = 0) ∨ (65 ≤ n ∧ n ≤ 71) ∨ (73 ≤ n ∧ n ≤ 87 ∧ n % 2 = 1)

/-- Each edge is an indexed earlier read in THIS log. The step uses the
previous edge's received answer, including cache hits. No freely supplied
oracle, conclusion about queried, or collision exclusion occurs here. -/
inductive ChainAt (x : Public) (log : List (Bytes × State))
    (c1 : State) (payload : Nat → Bytes) : Nat → Nat → State → Prop
  | start (j : Nat) (s : State)
      (read : log[j]? = some (Fixed.semanticStartAddress x c1,s)) :
      ChainAt x log c1 payload 0 j s
  | step (n j k : Nat) (s t : State)
      (prior : ChainAt x log c1 payload n j s)
      (earlier : j < k) (bound : n < 88)
      (read : log[k]? = some (producingInput x c1 payload (n+1) s,t)) :
      ChainAt x log c1 payload (n+1) k t
  | resume32 (n j k : Nat) (s t : State)
      (prior : ChainAt x log c1 payload n j s)
      (selected : 65 ≤ n ∧ n ≤ 71) (earlier : j < k)
      (read : log[k]? = some (producingInput x c1 payload 73 s,t)) :
      ChainAt x log c1 payload 73 k t

def LogTranscriptChained (x : Public) (log : List (Bytes × State)) : Prop :=
  ∀ (i : Nat) (s v : State), log[i]? = some (Fixed.challengeInput s,v) →
    ∃ (c1 : State) (payload : Nat → Bytes) (n j : Nat),
      ChallengePhase n ∧ j < i ∧ ChainAt x log c1 payload n j s

def TranscriptChained {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    LogTranscriptChained x (eval (complete h.table H) (code seed x h)).1

def HonestCodeWellFormed4 {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round68.HonestCodeWellFormed3 code ∧ TranscriptChained code

theorem chain_start_before (x : Public) (log : List (Bytes × State))
    (c1 : State) (payload : Nat → Bytes) (n j : Nat) (s : State)
    (chain : ChainAt x log c1 payload n j s) :
    ∃ k w, k ≤ j ∧ log[k]? = some (Fixed.semanticStartAddress x c1,w) := by
  induction chain with
  | start j s read => exact ⟨j,s,le_refl _,read⟩
  | step n j k s t prior earlier bound read ih =>
    obtain ⟨a,w,le,hit⟩ := ih
    exact ⟨a,w,by omega,hit⟩
  | resume32 n j k s t prior selected earlier read ih =>
    obtain ⟨a,w,le,hit⟩ := ih
    exact ⟨a,w,by omega,hit⟩

theorem chained_implies_row0 (x : Public) (log : List (Bytes × State))
    (good : LogTranscriptChained x log) : Round76.Row0BeforeChallenge x log := by
  intro i s v hit
  obtain ⟨c1,payload,n,j,_,lt,chain⟩ := good i s v hit
  obtain ⟨k,w,le,read⟩ := chain_start_before x log c1 payload n j s chain
  exact ⟨k,c1,w,by omega,read⟩

theorem unprefixed_violator (x : Public) (s : State) :
    ¬ HonestCodeWellFormed4 (Round76.unprefixedCode s) := by
  intro good
  apply Round76.code_violator x s
  intro seed y h H
  exact chained_implies_row0 y _ (good.2 seed y h H)

/-- Coverage audit: SAME event, all bytes, hence also transcript-domain inputs.
Consistency and the total-first-read budget are the existing Coll interface;
the operational consumer must obtain both from its actual shared run. -/
theorem transcript_collision_covered {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads
      (fun _ => none) v.1 ≤ Q)
    (a b : Bytes) (ha : (a,H a) ∈ v.1) (hb : (b,H b) ∈ v.1)
    (different : a ≠ b) (same : H a = H b) :
    AspisR1.BinCombinedMerkleCollision.Coll iv Q v := by
  rcases Round50.recorded_equal_or_collision iv Q H v consistent budget a b ha hb same with eq | coll
  · exact False.elim (different eq)
  · exact coll

#print axioms chain_start_before
#print axioms chained_implies_row0
#print axioms unprefixed_violator
#print axioms transcript_collision_covered
end AspisRR.Round77
end
