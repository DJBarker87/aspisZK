import AspisRRSalt25Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt25
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round201 AspisRR.RoundSalt3 AspisRR.RoundSalt11

/-- The same stage reads, collecting leaf commits after each captured tree. -/
def chainS (D : R3Data) (tape : RTape) (x : Public) (h : History) :
    Nat → Yc → List SEvent → Program Bytes State (JointCall SRun)
  | 0, y, es =>
      bind (finC D tape x h y) fun r =>
        .done { r with privateRun := { r.privateRun with events := es } }
  | k + 1, y, es =>
      bind (Round87.capture (midC D h.replies.length y)) fun mid =>
        bind (Round87.capture (programT D.tag (addrC D tape h h.replies.length y mid.2) TT3)) fun tree =>
          chainS D tape x h k (updC y mid tree)
            (es ++ stageSaves D tape h h.replies.length y mid.2 tree.2 tree.1)

def callCodeR3S (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => chainS D tape x h (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ []

def genR3S {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR D.P D.acc tape) (callCodeR3S D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

/-- The private event collection has no effect on a call's query program or reply. -/
theorem chainS_reply (D : R3Data) (tape : RTape) (x : Public) (h : History) :
    ∀ (k : Nat) (y : Yc) (es : List SEvent),
      bind (chainS D tape x h k y es) (fun r => .done r.reply) =
      bind (chainProg D.tag TT3 (midC D h.replies.length)
        (addrC D tape h h.replies.length) updC (finC D tape x h) k y)
        (fun r => .done r.reply) := by
  intro k
  induction k with
  | zero => intro y es; rfl
  | succ k ih =>
    intro y es
    simp only [chainS, chainProg, Round201.bind_assoc']
    apply congrArg (bind (Round87.capture (midC D h.replies.length y)))
    funext mid
    apply congrArg (bind (Round87.capture (programT D.tag (addrC D tape h h.replies.length y mid.2) TT3)))
    funext tree
    exact ih _ _

#print axioms chainS_reply
end AspisRR.RoundSalt25
end
