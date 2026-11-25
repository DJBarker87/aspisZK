import AspisRRKSC4Raw
import AspisRRKS105Frame
import LiteralLegacyRun

/-! Derive all ordinary completion reads from the actual nodeC run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

 theorem ordinary_sampler_reads {M Cv : Type} {L : Nat}
    (p : Params M Cv L) (hD : 5 ≤ p.D) (H : Addr L → State)
    (pub : UnifiedSampler.Public L) (root : State) (payload : Nat → M)
    (hl : p.lbl 0 = 160) (he : p.enc (payload 0) = PublicInitFrame.emptyRecord)
    (j : Nat) (hj : j < 26) :
    let a := UnifiedSteps.address p hD H pub root payload j
    let tr := (eval H (UnifiedSampler.samp p hD j
      (UnifiedRun.transcript p hD H pub root payload j) (UnifiedRun.message root payload j)).toProgram).1
    Read tr a ∧ Read tr (squeezeA p (H a)) ∧ Read tr (advanceA p (H a)) := by
  dsimp only
  by_cases hz : j = 0
  · subst j
    simp only [UnifiedRun.message, UnifiedRun.transcript]
    rw [UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
    dsimp only [FS.emptyPrefix]
    rw [UnifiedSteps.initial_address p hD H pub root payload hl he]
    simp only [Read, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      true_or, or_true, eq_self, and_self]
  · have message : UnifiedRun.message root payload j = .payload (payload j) := by
      cases j with | zero => omega | succ j => rfl
    rw [message, UnifiedSampler.row_ordinary p hD j hz (by omega) (by omega),
      UnifiedSteps.payload_address p hD H pub root payload j hz, DuplexSamplers.plain_eval]
    simp only [Read, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      true_or, or_true, eq_self, and_self]

def ordinaryPayload (pf : LiteralByteProtocol.Proof) : Nat → LiteralTranscript.BytesMessage :=
  UnifiedPayloadZero.payload ⟨PublicInitFrame.emptyRecord,
    by norm_num [PublicInitFrame.emptyRecord, SelectedTranscriptParams.D]⟩
    (fun j => LiteralLegacyRun.bytesOf (pf j))

attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

 theorem actual_ordinary_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    let i := input (canon P) H
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let Hb := fun a : Addr SelectedTranscriptParams.L => H a.toBytes
    let p := SelectedTranscriptParams.params
    let hD : 5 ≤ p.D := by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
    let root := LiteralLegacyRun.root i.proof
    let payload := ordinaryPayload i.proof
    Read run.1 (PublicInitFrame.addr i.statement.pubBytes i.statement.initFits root).toBytes ∧
      ∀ j, j < 26 →
      let a := UnifiedSteps.address p hD Hb i.statement root payload j
      Read run.1 a.toBytes ∧ Read run.1 (squeezeA p (H a.toBytes)).toBytes ∧
        Read run.1 (advanceA p (H a.toBytes)).toBytes := by
  dsimp only
  let C := canon P
  let i := input C H
  let Hb : Addr SelectedTranscriptParams.L → State := fun a => H a.toBytes
  let p := SelectedTranscriptParams.params
  have hD : 5 ≤ p.D := by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have valid : ∀ j < 33, LiteralTranscript.valid j (i.proof j) :=
    AspisRR.RoundKS20.canonical_valid separatedNode D P H accepted
  have liftRead (j : Nat) (hj : j < 33) (b : Addr SelectedTranscriptParams.L)
      (mem : Read (eval Hb (LiteralLegacyRun.legacyProtocol.chain Hb i.statement
        (LiteralLegacyRun.proof i.proof) j).toProgram).1 b) :
      Read (eval H (HitMass.original D (decision separatedNode) C)).1 b.toBytes := by
    apply AspisRR.RoundKS105.actual_chain_reads40 separatedNode D C H j (by omega) b.toBytes
    have eq : chainR33 (pr D) i.stored H i.statement i.proof j =
        (LiteralByteProtocol.protocol D).chain H i.statement i.proof j := by
      simpa only [pr, AspisRows40.Protocol.protocol] using
        (chain_first33 D (AspisRows40.Protocol.protocol D).extract i.stored H i.statement i.proof j hj)
    rw [eq, LiteralLegacyRun.chain_eval_eq D H i.statement i.proof valid j hj]
    change b.toBytes ∈ ((eval Hb (LiteralLegacyRun.legacyProtocol.chain Hb i.statement
      (LiteralLegacyRun.proof i.proof) j).toProgram).1.map (fun q => (q.1.toBytes, q.2))).map Prod.fst
    rw [List.map_map]
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨q, hq, congrArg Addr.toBytes eq⟩
  have hl : p.lbl 0 = 160 := rfl
  have he : p.enc (ordinaryPayload i.proof 0) = PublicInitFrame.emptyRecord := rfl
  constructor
  · apply liftRead 0 (by omega)
    change Read (eval Hb (DuplexSamplers.initial p
      (PublicInitFrame.addr i.statement.pubBytes i.statement.initFits (LiteralLegacyRun.root i.proof))
      (PublicInitFrame.row0 p hD) 0 liftChallenge).toProgram).1 _
    rw [DuplexSamplers.initial_eval]
    exact List.mem_cons_self ..
  · intro j hj
    have r := ordinary_sampler_reads p hD Hb i.statement (LiteralLegacyRun.root i.proof)
      (ordinaryPayload i.proof) hl he j hj
    have eq := UnifiedProtocol.chain_eq p hD (fun _ _ => (none : Option Unit)) Hb i.statement
      (LiteralLegacyRun.proof i.proof) j
    change LiteralLegacyRun.legacyProtocol.chain Hb i.statement (LiteralLegacyRun.proof i.proof) j = _ at eq
    dsimp only at r
    unfold ordinaryPayload at r
    rw [UnifiedPayloadZero.transcript_eq, UnifiedPayloadZero.message_eq] at r
    dsimp only [LiteralLegacyRun.proof] at eq
    rw [← eq] at r
    exact ⟨liftRead j (by omega) _ r.1, liftRead j (by omega) _ r.2.1,
      liftRead j (by omega) _ r.2.2⟩

#print axioms ordinary_sampler_reads
#print axioms actual_ordinary_reads
end AspisRR.RoundKSC4
end
