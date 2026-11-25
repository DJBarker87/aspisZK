import AspisRRSalt151Preimage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149 AspisRR.RoundSalt151

def localOutcome {Private : Type} (D : OrderedData Private) (m : Nat) (f : Input) :
    Outcome := ⟨f,[D.publicInput m],[D.publicInput m],0,m+1⟩

/-- One actual call, its original unrestricted continuation, and the nodeC
terminal verifier, in that order. No diagnostic reads are in this program. -/
def localEnd {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :=
  AspisRR.experiment dec (RoundSalt68.terminal nodeC)
    (bind (Round87.capture (call D m.val (tapeOf s m.val))) fun p =>
      bind (post (reply D m.val (tapeOf s m.val) p)) fun f =>
        .done (localOutcome D m.val f))

/-- The retained Run is the actual END prefix. The selected-attempt build is
evaluated only afterwards as proof data; it is never sent to post. -/
def endObservation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    Program Bytes State (Observation × Run) :=
  bind (Round87.capture (call D m.val (tapeOf s m.val))) fun p =>
  bind (Round87.capture (post (reply D m.val (tapeOf s m.val) p))) fun z =>
  bind (Round87.capture (AspisRR.experiment dec (RoundSalt68.terminal nodeC)
    (.done (localOutcome D m.val z.2)))) fun t =>
  bind (forcedBuild D m.val (tapeOf s m.val) k.val) fun b =>
  .done ((b,p.2,z),(p.1 ++ z.1 ++ t.1,t.2))

/-- Exact output transport from the round-151 diagnostics to END followed by
diagnostics. Equality is for every complete oracle, not a fixed transcript. -/
theorem end_observation_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.1 =
      (eval H (observationProgram D s m k post)).2 := by
  have he := congrArg Prod.snd (call_projection D m.val (tapeOf s m.val) H)
  change (eval H (enrichedCall D m.val (tapeOf s m.val))).2.exit =
    (eval H (call D m.val (tapeOf s m.val))).2 at he
  simp only [endObservation,observationProgram,eval_bind,Round87.capture_eval,eval,he]

#print axioms end_observation_at
end AspisRR.RoundSalt152
end
