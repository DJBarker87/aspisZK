import AspisRRSalt28Generic
import AspisRRSalt25Equiv
import AspisRRSalt26Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- One actual challenge and tree stage, with its stage descriptor. -/
def step (D : R3Data) (tape : RTape) (h : History) (y : Yc) :
    Program Bytes State (Yc × RoundSalt26.Stage) :=
  bind (Round87.capture (midC D h.replies.length y)) fun mid =>
    bind (Round87.capture (programT D.tag (addrC D tape h h.replies.length y mid.2) TT3)) fun tree =>
      .done (updC y mid tree, ⟨y, mid.2, tree.2, tree.1⟩)

def chain (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (k : Nat) (y : Yc) (es : List SEvent) : Program Bytes State (JointCall SRun) :=
  bind (execute (step D tape h) (RoundSalt26.saves D tape h h.replies.length) k y es) fun r =>
    bind (finC D tape x h r.1) fun o =>
      .done { o with privateRun := { o.privateRun with events := r.2 } }

def callCode (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => chain D tape x h (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ []

def genR3S' {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR D.P D.acc tape) (callCode D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

/-- A stage of the plain execution is exactly a stage of the original chain. -/
theorem plain_eq (D : R3Data) (tape : RTape) (x : Public) (h : History) :
    ∀ (k : Nat) (y : Yc), plain (step D tape h) (finC D tape x h) k y =
      chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
        updC (finC D tape x h) k y := by
  intro k
  induction k with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    simp only [plain, step, chainProg, AspisRR.Round201.bind_assoc']
    apply congrArg (bind (Round87.capture (midC D h.replies.length y)))
    funext mid
    apply congrArg (bind (Round87.capture (programT D.tag (addrC D tape h h.replies.length y mid.2) TT3)))
    funext tree
    exact ih (updC y mid tree)

#print axioms plain_eq
end AspisRR.RoundSalt28
end
