import E2EHarvestDriver
import E2EHarvestDomain
set_option autoImplicit false
noncomputable section
namespace AspisE2E.DriverReplay
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2

variable {R : Type}

open AspisV8R19.OracleFiniteSupport AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisE2E.CampaignConservation

def sampled (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (pad : EntryContext) (D : LiteralByteProtocol.Decoder) (d : Input) (k : Nat) :=
  sample driver contexts pad (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) k

def jointDomain (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (pad : EntryContext) (D : LiteralByteProtocol.Decoder) (d : Input) (k : Nat) :=
  domV D d (replayAdversary (project driver contexts) pad) k ∪
    support (sampled driver contexts pad D d k)

def wins (event : JointResult → Prop) (answer : Result JointResult) : Prop :=
  ∃ out, answer = .ok out ∧ event out

def winMass (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (event : JointResult → Prop) : ℚ :=
  lazyMean (sampled driver contexts pad D d k) (fun _ => none) fun v =>
    mean fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (wins event (finish D coins Q_P K pool ids (transactions v.2.1) v.2.2))
theorem win_law (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (event : JointResult → Prop)
    (g : Bytes → State) :
    campaignMass (jointDomain driver contexts pad D d k) g
      (fun H coins => wins event
        (eval H (run driver contexts transactions pad D d k Q_P K pool ids coins)).2) =
      winMass driver contexts transactions pad D d k Q_P K pool ids event := by
  let T := jointDomain driver contexts pad D d k
  have sub : support (sampled driver contexts pad D d k) ⊆ T :=
    fun _ h => Finset.mem_union_right _ h
  unfold winMass
  rw [← AspisRefine.Extension.finite_support_extension_law _ T sub g]
  simp only [campaignMass, extendWith_eq_ext, run, eval_bind, eval, sampled, T]

#print axioms win_law
theorem reserved_le_lazy (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (event : JointResult → Prop)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (g : Bytes → State) :
    let adv := replayAdversary (project driver contexts) pad
    let ts := fun H => transactions (eval H driver).2
    campaignMassPair (jointDomain driver contexts pad D d k) g
      (jointHit (reservedRun D d adv k Q_P K pool ids ts) (Q_P + 8064 * K) event) ≤
      winMass driver contexts transactions pad D d k Q_P K pool ids event := by
  rw [← win_law _ _ _ _ _ _ _ _ _ _ _ _ g]
  apply campaignMass_mono
  rintro H coins ⟨out,ran,_,hit⟩
  have view := run_exact driver contexts transactions pad D d contract k Q_P K pool ids (H,coins)
  exact ⟨out, (congrArg Prod.snd view).trans ran, hit⟩

theorem driver_budget (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (pad : EntryContext) (k Q : Nat) (H : Bytes → State)
    (bound : (eval H driver).1.length ≤ Q) (V : Model) :
    ownReads V id (replayAdversary (project driver contexts) pad) H k [] [] ≤ Q := by
  apply (replayAdversary_ownReads _ _ _ _ _ _).trans
  simpa only [project, eval_bind, eval, List.append_nil] using bound

#print axioms reserved_le_lazy
#print axioms driver_budget
end AspisE2E.DriverReplay
