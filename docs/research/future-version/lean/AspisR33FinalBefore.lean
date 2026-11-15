import AspisR33FinalRun
import AspisRec40FinalBefore

/-! R33 phase 2c pointwise address follow. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. The prior is arbitrary, including early and repeated
prover queries. OLD generic lemmas retain every premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalBefore
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open FinalRun (L p hD addressProof)
theorem run_cells {W : Type}
    (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W)
    (decision : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact L →
      TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (prior : List (Addr L × State)) (hprior : ∀ q ∈ prior, q.2 = H q.1.toBytes)
    (hl : p.lbl 0 = 160)
    (he : p.enc ((addressProof D stored H pub pf).2 0) = PublicInitFrame.emptyRecord)
    (Q : Nat)
    (hQ : firstReads emptyTable (FinalRun.trace D stored extract decision H pub pf prior) ≤ Q)
    (hcoll : ¬ hitsBad (badColl p Q) emptyTable
      (FinalRun.trace D stored extract decision H pub pf prior))
    (n : Nat) (hn : n < 40) (j : Nat) (hlo : 32 ≤ j) (hj : j < n) :
    let π := addressProof D stored H pub pf
    let Hb := fun a : Addr L => H a.toBytes
    let tr := FinalRun.trace D stored extract decision H pub pf prior
    let c := UnifiedSteps.address p hD Hb pub π.1 π.2 n
    Before tr (UnifiedSteps.address p hD Hb pub π.1 π.2 j) c ∧
    Before tr (advanceA p (UnifiedRecords.absorbed p hD Hb pub π.1 π.2 j)) c ∧
    tableBefore emptyTable tr c (UnifiedSteps.address p hD Hb pub π.1 π.2 j) =
      some (UnifiedRecords.absorbed p hD Hb pub π.1 π.2 j) ∧
    tableBefore emptyTable tr c (advanceA p (UnifiedRecords.absorbed p hD Hb pub π.1 π.2 j)) =
      some (UnifiedRecords.previous p hD Hb pub π.1 π.2 (j + 1)) :=
  AspisRec40.FinalBefore.run_cells p hD extract decision (fun a => H a.toBytes) pub
    (addressProof D stored H pub pf).1 (addressProof D stored H pub pf).2 prior hprior
    hl he Q hQ hcoll n hn j hlo hj

#print axioms run_cells
end AspisR33.FinalBefore
end
