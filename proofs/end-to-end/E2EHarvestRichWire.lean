import E2EHarvestRichReceipt
import E2EHarvestSubmitTrace
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


open AspisRefine.Payment AspisRefine AspisE2E.PortH.G3


open AspisE2E.PortH.G1.ReplyCut
open Aeneas.Std (Result)

namespace Rich
open AspisE2E.PortH.G1

open AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (QueryProgram)
open AspisX2
attribute [local irreducible] R0P.poseidonPermutation

theorem wire_shadow {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (n : Nat) (s : S) (pad : EntryContext) (Q B w : Nat)
    (room : Q + 2*B ≤ w) (H : Oracle) :
    let record := submitTrace dc lc R0P.poseidonPermutation choose update H n s []
    record.reads.length ≤ Q → record.slots.length ≤ B →
    let driver := projectedDriver dc lc choose update n s
    let select := fun x own => (choose x own).shaProgram R0P.poseidonPermutation
    let step := fun x (c : ShaCall Unit) a => (eval R0P.poseidonPermutation (update x c a)).2
    let flow := nextFlow (prepare dc lc) select step
    let initial : S × ShaHistory := (s,[])
    let ticks := List.map (frameTick (sourcePrep dc lc))
    let fs := (eval H driver).2
    let V := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let tape := runs flow pad n initial B w V H
    let actual := eval H (receipt pad D d B driver ticks)
    (∀ G V' label, Labelled.ownReads V' label (live flow pad n initial w) G B Labelled.History.empty ≤ w) ∧
    ticksCost (ticks fs) ≤ Q + 2*B ∧
    (receiptContexts dc lc pad fs).Sublist (tape.map Submission.context) ∧
    actual.2 = (fs,tape) ∧ ∃ post, actual.1 = (eval H driver).1 ++ post ∧ post.length ≤ 2696*B := by
  intro record reads slots driver select step flow initial ticks fs V tape actual
  have all := (canonicalShaCampaign_trace dc lc select step H n s []).2.2
  have aligned : ticks fs = timeline flow H (source H) n initial :=
    full_alignment select step dc lc H n s []
  obtain ⟨amount,len,kept⟩ := abort_accounts dc lc H pad fs all
  obtain ⟨own,admitted,_⟩ := submission_projection dc lc choose update H n s
  have cap : (layoutSlots dc lc fs).length ≤ B :=
    (congrArg List.length admitted).trans_le ((List.length_map _).trans_le slots)
  obtain ⟨cost,count,_⟩ := slot_accounting dc lc H fs
  have charged : ticksCost (ticks fs) ≤ Q + 2*B :=
    amount.trans_le (cost.trans (Nat.add_le_add (own.trans_le reads) (Nat.mul_le_mul_left _ cap)))
  have within := charged.trans room
  refine ⟨fun G V' label => live_budget flow pad n initial w G V' label B,charged,?_,
    receipt_exact flow pad n initial D d B w contract driver ticks H aligned within⟩
  unfold tape
  rw [live_exact flow pad n initial D d B w contract V H (ticks fs) aligned within]
  exact kept.trans ((render_spec pad H (rustVerdict H) V B (ticks fs) []).2
    (len.trans_le (count.trans cap))).sublist

#print axioms wire_shadow
end Rich
end AspisE2E.Interactive
