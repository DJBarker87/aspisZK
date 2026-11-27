import AspisRR153Arms
import AspisRR133StoppedKernel
import AspisRR160Duplicate

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round164
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open Round154
attribute [local instance] Classical.propDecidable

/-- B counts the whole campaign's eligible hidden leaf answers. -/
def missingEps (B C_H k : Nat) : ℚ :=
  64 * ((C_H : ℚ) + k * Round133.C_V) * B / (2 : ℚ)^256

/-- Obligation 12 on the unchanged END experiment. No other charge is added. -/
def MissingWindowTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (B C_H k : Nat) : Prop :=
  MissingTarget T D (missingEps B C_H k)

def AverageMissingWindowTarget {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (B C_H k : Nat) : Prop :=
  AverageMissingTarget T D (missingEps B C_H k)

/-- Candidate fixed-address hidden-label attachment. Salt coverage alone does
not provide this: the covered values here are leaf answers, not leaf salts.
The certificate below must additionally handle publication and prior queries. -/
def FreshLabelInventory (T : Trace SRun (Outcome × Bool)) (B : Nat)
    (address : Fin B → Bytes) : Prop :=
  Function.Injective address ∧ ∀ H id label,
    label ∈ Round133.honestFor (run H T) id →
    ¬ Round59.KnownLabel (run H T).2.2.2 id label →
    ∃ i, label = H (address i)

def TerminalArm (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  Round56.Semantic D z (fun p _ kind call id tree =>
    Round64.PreimageAt D z p kind call id tree)

/-- Kept explicit, never inferred from stored-byte membership or acceptance.
The projection must be an issued suffix log in any application. -/
def StoredRouting (T : Trace SRun (Outcome × Bool))
    (issued : Round56.Observation → List (Bytes × State)) : Prop :=
  ∀ H, ∃ a, ((run H T).2.1.1.forgery.stored,a) ∈ issued (run H T)

/-- Exact END terminal projection; materialization retains the full campaign.
This program can depend on the installed labels through its publication. -/
def terminalProgram (T : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder) :
    Program Bytes State (Option (List (VisitTrace.Origin × Bytes))) :=
  bind (Round104.materialize T) (fun z => .done (some (Round133.terminalReads D z)))

/-- Structural stopped-history transport required in addition to pre-sampling.
q has no label parameter. Full cached answers and publication must be related
by the existing syntactic certificate, not by an assumed event-mass bound. -/
def TerminalTransport (T : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (B : Nat) (address : Fin B → Bytes)
    (relation : Bytes → Bytes → (State ≃ State) → Prop)
    (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
    (u : Table Bytes State) : Prop :=
  ∀ labels, Round132.StoppedCoverage relation (terminalProgram T D) q
    (Round102.install address labels emptyTable) u

theorem target_statement (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (B C_H k : Nat) :
    MissingWindowTarget T D B C_H k ↔
      mass T (Round64.MissingLabelSHA2 D) ≤
        64 * ((C_H : ℚ) + k * Round133.C_V) * B / (2 : ℚ)^256 := Iff.rfl

#print axioms target_statement
end AspisRR.Round164
end
