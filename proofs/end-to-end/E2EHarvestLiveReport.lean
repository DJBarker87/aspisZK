import E2EHarvestInteractiveReceipt
import E2EHarvestReportProbability
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape finish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P K : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)

def present (ans : Result JointResult) : Report :=
  match ans.match with
  | .ok out => ⟨pick out.evidence, out.hits.zero⟩
  | _ => ⟨none,none⟩

def liveReport (coins : GSConcreteByteDecoderBank.RawCoins) : Program Bytes State Report :=
  AspisV8R19.OracleProgramOps.bind (receipt pad D d k driver ticks) fun r =>
    .done (present (finish D coins P K pool ids (tx r.1) r.2))

theorem live_finish (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = timeline flow a.1 (rustVerdict a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let adv := live flow pad n s w
    let ts := fun H => tx (eval H driver).2
    let old := reservedRun D d adv k P K pool ids ts a
    let r := (eval a.1 (receipt pad D d k driver ticks)).2
    finish D a.2 P K pool ids (tx r.1) r.2 = old.2 := by
  intro adv ts old r
  obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv k a
  have got : r = ((eval a.1 driver).2, campaignRunsV D d adv k a.1) :=
    (receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  rw [got]
  simp only [old, reservedRun, traceRun, traceFinder, traceSource, DriverReplay.finish,
    eval_bind, eval, replay_campaign D d contract, resolved, bind_ok, ts]

theorem live_returned (a : CampaignSample) (out : JointResult)
    (ran : let r := (eval a.1 (receipt pad D d k driver ticks)).2
      finish D a.2 P K pool ids (tx r.1) r.2 = .ok out)
    (sound : AspisE2E.PortH.G1.SharedRecovery.Sound out.hits) :
    let p := liveReport pad D d k P K driver ticks tx pool ids
    (reports p Report.collides a ↔ out.collision) ∧
    (reports p Report.opens a ↔ out.zero) := by
  intro p
  have result : (eval a.1 (p a.2)).2 = present (.ok out) := by
    simp only [p, liveReport, eval_bind, eval]
    exact congrArg present ran
  unfold reports
  rw [result]
  simp only [DriverReplay.finish] at ran
  obtain ⟨cache, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ ran
  have exactOut := Result.ok_injective h
  rw [← exactOut] at sound ⊢
  obtain ⟨co, ze⟩ := trace_reports _ _ _ _ _ _ _ sound
  exact ⟨co.symm, ze.symm⟩

def liveDomain := domV D d (live flow pad n s w) k ∪ support (receipt pad D d k driver ticks)

private theorem pure_tail_support {X Y : Type} (p : Program Bytes State X) (f : X → Y) :
    support (AspisV8R19.OracleProgramOps.bind p fun x => .done (f x)) = support p := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [AspisV8R19.OracleProgramOps.bind, support, ih]


theorem live_mass (event : Report → Prop) (g : Bytes → State) :
    let p := liveReport pad D d k P K driver ticks tx pool ids
    campaignMassPair (liveDomain flow pad n s D d k w driver ticks) g (reports p event) =
      reportProbability p event := by
  intro p
  let T := liveDomain flow pad n s D d k w driver ticks
  unfold campaignMassPair campaignMass reportProbability reports
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  have sub : support (p coins) ⊆ T := by
    unfold p liveReport
    rw [pure_tail_support]
    exact fun _ h => Finset.mem_union_right _ h
  rw [← AspisRefine.Extension.finite_support_extension_law (p coins) T sub g]
  simp only [extendWith_eq_ext, T]

#print axioms live_finish
#print axioms live_returned
#print axioms live_mass
end AspisE2E.Interactive
