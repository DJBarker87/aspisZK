import AspisRRSalt144Sizes
import AspisRRSalt68Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt145
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt143 AspisRR.RoundSalt144
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Data only. In particular, publication factorisation is not a field. -/
structure OrderedData (Private : Type) where
  P : PubData
  publicInput : Nat → Public
  privateInput : Nat → Nat → Private
  early : Private → Option Bool
  accept : Private → List State → Option Bool
  pay : Nat → Nat → Private → Nat → List State → Nat → Bytes
  transcript : Nat → Nat → Private → State → State → Program State State Unit
  publish : Nat → CallSeeds → View Bytes State Exit → Input

def call {Private : Type} (D : OrderedData Private) (m : Nat) (s : CallSeeds) :=
  orderedCall D.P D.privateInput D.early D.accept D.pay D.transcript m s

/-- Failure publishes bottom. The whole executed call log is retained, including
rejected attempts and the attempt that terminates with an error. -/
def reply {Private : Type} (D : OrderedData Private) (m : Nat) (s : CallSeeds)
    (v : View Bytes State Exit) : Reply :=
  match v.2 with
  | .accepted _ => some (D.publish m s v)
  | .exhausted => none
  | .terminal _ => none

/-- The adversary receives only the reply, never the seed tape or internal log.
Its hash queries and submissions are unrestricted. -/
def campaign {Private : Type} (D : OrderedData Private) (tape : RTape) :
    {n : Nat} → CampN n → Nat → List Public → Nat → Program Bytes State Outcome
  | _, .submit p, m, xs, q => bind p fun f => .done ⟨f,xs,xs,q,m⟩
  | _, .ask a next, m, xs, q => .ask a fun v => campaign D tape (next v) m xs (q+1)
  | _, .call next, m, xs, q => bind (Round87.capture (call D m (tape m))) fun v =>
      campaign D tape (next (reply D m (tape m) v)) (m+1) (D.publicInput m :: xs) q

/-- Corrected ordered execution followed by the nodeC terminal verifier.
This is a model Program; indexed private provenance is not yet installed. -/
def orderedEnd {Private : Type} {n : Nat} (D : OrderedData Private)
    (seeds : Fin (8*n) → NZ) (C : CampN n) (dec : LiteralByteProtocol.Decoder) :=
  AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
    (campaign D (RoundSalt3.tapeOf seeds) C 0 [] 0)

/-- The reserved address inventory depends on public derivation data only. -/
def inventoryData {Private : Type} (D : OrderedData Private) : R3Data :=
  ⟨D.P, (fun _ _ _ => false), 0x12,
    (fun _ _ x _ => bytes x ++ [1]), (fun _ _ _ _ _ => []), (fun _ _ _ _ => none)⟩

def excluded {n : Nat} (seeds : Fin (8*n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State)
    (i : Fin (Fintype.card (DerivIndex n))) (replacement : State)
    (coins : EntropyCoins n) : Prop :=
  (coinCollision seeds values ∨ coinCollision seeds (Function.update values i replacement)) ∨
    entropyFailure n coins

/-- Complete, unnormalised joint experiment: the four coin draws and one
shared lazy oracle. The execution may depend on every coin. -/
def installedMean {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (score : (Fin (8*n) → NZ) → (Fin (Fintype.card (DerivIndex n)) → State) →
      State → EntropyCoins n → View Bytes State O → ℚ) : ℚ :=
  mean (fun seeds => mean (fun values => mean (fun replacement : State =>
    mean (fun coins : EntropyCoins n => lazyMean (p seeds coins)
      (Round102.install (derivAddress D seeds) values emptyTable)
      (score seeds values replacement coins)))))

/-- L1: exclusion on the actual installed execution, for every adaptive
program, with both factors two and the entropy term displayed separately. -/
theorem installed_exclusion {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n))) :
    installedMean D p (fun s v r c _ => ind (excluded s v i r c)) ≤
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16 := by
  unfold installedMean
  simp only [Round123.lazyMean_const]
  have indicator (s : Fin (8*n) → NZ)
      (v : Fin (Fintype.card (DerivIndex n)) → State) (r : State) (c : EntropyCoins n) :
      ind (excluded s v i r c) = ind
        ((coinCollision s v ∨ coinCollision s (Function.update v i r)) ∨ entropyFailure n c) := by
    by_cases h : ((coinCollision s v ∨ coinCollision s (Function.update v i r)) ∨
      entropyFailure n c)
    · simp only [excluded, ind, if_pos h]
    · simp only [excluded, ind, if_neg h]
  simp_rw [indicator]
  simpa only [combinedCollisionTerm, RoundSalt131.derivation_count,
    entropyTerm, mul_add] using two_world_exclusion_with_entropy n i

#print axioms installed_exclusion
end AspisRR.RoundSalt145
end
