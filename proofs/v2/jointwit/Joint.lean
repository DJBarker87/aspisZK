import Pool6
import SplLedger
import Settlement
import WalletJoint

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Sound.Geom Sound.RO Sound.RO.Exchange Sound.IOP Sound.RO.Exchange.Strict.Run
open ZK3 ZK3.Honest ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Coupling Coupling.Twelve Coupling.Fifteen AspisV2Prover f5w24_prover
open ClientProof ClientProof.RealWallet10 ClientProof.RealWitness10
open ClientProof.Satisfier10 ClientProof.SatisfierSpend10 Complete
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model V2Model.Bridge
open Funds.UtxoConservation24 Funds2.RuntimeRows24 Funds5 Funds11 Funds11.NonVacuity
open Funds12 Funds12.Step3Discharge Refine.Rev
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
attribute [local irreducible] Construction.made Construction.published
  Fifteen.table Fourteen.Adaptive.oracle Runtime.execution Client.drive byteRun
  v2Geometry v2EquivF_comp Live.simCampaign wireAlgorithm
  Runtime.witness Runtime.input Payment.Pin3.relation

/-- A fresh run of the wallet on the recorded request. -/
def Fresh : Prop :=
  ∀ sv : AspisV2.SolanaDigest,
    let U := freshTable v2Geometry realPay (walletValid (fun _ _ => realPay)
      (fun _ _ => realArgs) realHonest ())
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z =>
      ¬ AcceptedPublication (walletInput (fun _ _ => realPay) (fun _ _ => realArgs) realHonest ())
        (VPub.pubV realPay) (some (VPub.slicesV realPay)) sv (H z) (z.2 0)) < 4208 / 10^12

private theorem fresh_run (lo hi : SharedLoPoints)
    (alloc : Arith.HonestDeviceAllocations lo hi) (valloc : VerifierAllocations) : Fresh := by
  intro sv
  exact (composed_real_withdrawal_joint lo hi alloc valloc sv).trans_lt (by norm_num)

variable {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    {sPre s0 s1 s2 s3 : Funds5P.State} {q : Funds10.Query}
    {payOffer : Payment.Public} {envOffer : Envelope} {proofOffer : Sound.RO.Exchange.Bytes}
    {full visible : Trace}
    (W : NativeThreeStepOnWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer full visible)

/-- One choice of the experiment, ledger, client, worker plans and
publication callback for the native three-event history. -/
theorem joint_native
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : Linked.Withdrawal.sysvarLivenessRow clk rent)
    (g : As2iGenesis24 p sys (.native vaultKey) ⟨vaultKey, true⟩ cb cl sPre s0)
    (unique : ∀ id acc, AcceptedW24On p q id acc → id = W.verKey ∧ acc = W.verAccounts)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : HonestDeviceAllocations10 w lo hi) (hash : AspisV2Client.f5w24_prover.Host)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    {meter : Meter 1 1 1 (Live.Tape Npriv Qpriv)} {U : ℕ}
    (cost : wireAccounted (native W).schedule (native W).build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    let G := native W
    let E := G.toExperiment
    let μ := simWorldLaw12 v2EquivF_comp Npriv Qpriv
    let answers := fun x : Keys 1 => wireAlgorithm G.build (publish G.schedule x)
    Expiry6.NotExpired W.ixWd ∧
    ∃ (rt : GenesisExecutedVisibleRuntime G (.native vaultKey))
      (events : TrialSample → List LedgerEvent24)
      (offers : TrialSample → Nat → Option (Fin 1)),
      GenesisOrderedNoteContext sparseLedgerMeter E (.native vaultKey) masterKey events offers (2^96 - 4096) 4096 ∧
      (∃ honest : HonestInputPrecondition10 (payOf E) args0 Qpriv,
        Closeout.PoolResult G args0 honest lo hi io mode w (.native vaultKey) rt.cpi
          events offers (2^96-4096) 4096 U) ∧
      Close E.observed E.simulated privacyLimitWithSeed ∧ privacyLimitWithSeed < dy 130 ∧
      (∀ x j, payOf E x j = realPay) ∧ Fresh ∧
      avg (fun x => mass μ (fun z => guessed x (answers x z))) ≤ level (Campaign.work Npriv Qpriv 1 U) ∧
      avg (fun x => mass μ (fun z => clash G.schedule x (answers x z))) ≤ level (Campaign.work Npriv Qpriv 1 U) ∧
      mass E.law (redirectOn E rt.cpi) ≤ 1 / (2 : ℝ)^160 ∧
      ∃ b ∈ E.law.support, E.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ ∧
        E.authorised b q 0 ∧ rt.cpi b q = (W.verKey, W.verAccounts) ∧
        (events b).length = 3 ∧ offers b 2 = some 0 ∧
        0 < Funds10.paid q.withdrawal ∧ 0 < Funds10.paid q.fee := by
  intro G E μ answers
  obtain ⟨rt, events, offers, auth, charge, empty, nonempty, expiry, reach⟩ :=
    settlement W sdk valloc height clear sysvar g unique
  let c := (invokedOn_of_acceptedOn W.acceptedOn).choose
  have honest : HonestInputPrecondition10 (payOf E) args0 Qpriv :=
    inputs G.pool W.depSalt s0 s3 [.deposit 1000000000,.checkpoint,.spend q] full (fun _ : Fin 1 => c)
  have ctx : GenesisOrderedNoteContext sparseLedgerMeter E (.native vaultKey) masterKey events offers (2^96 - 4096) 4096 :=
    ⟨auth, charge, sparseLedgerMeter_game modelPoseidon24Ops,
      sparse_paid E full nonempty (fun _ => List.Sublist.refl _) events (fun b => derivedExtW E b (offers b)) empty (by omega)⟩
  have result := Closeout.native_pool6 G args0 honest lo hi io mode w (extra1 full)
    (fun _ _ _ _ _ => PMF.pure fun _ phase _ =>
      ⟨fun _ => 0, List.finRange (Fourteen.Worker.count phase), List.mem_finRange⟩)
    (fun x z => ⟨clo, chi, hash, fun _ _ _ _ _ =>
      idealSubmit (oracleOf E args0 honest (extra1 full) x z) (Workspace.fresh w)⟩)
    (wallet_run G.pool W.depSalt s0 s3 [.deposit 1000000000,.checkpoint,.spend q] full (fun _ : Fin 1 => c)) alloc
    (fun _ _ _ _ _ _ plan => idealSubmit_published _ _ _ plan)
    cost pre cr vaultKey rt ctx
  have metered := wireAccounted_within cost
  refine ⟨expiry, rt, events, offers, ctx, ⟨honest,result⟩, result.privacy.2.1, result.privacy.2.2, fun _ _ => rfl,
    fresh_run lo hi (arithAlloc_of_alloc10 alloc) valloc,
    pre G.schedule μ (wireAlgorithm G.build) _ metered,
    cr G.schedule μ (wireAlgorithm G.build) _ metered, ?_, reach⟩
  · apply le_trans _ (mass_trace_eq_le_of_nonempty E full nonempty result.privacy.1)
    refine SimSound.yes_pure_decide_le E.law (redirectOn E rt.cpi) (fun b => (E.out b).1 = full) ?_
    rintro b ⟨d, _, ⟨mem, _⟩, _⟩
    by_contra miss
    have off : E.run b = ⟨s0, s0, []⟩ := ite_eq_right miss
    unfold Experiment.spends at mem
    rw [off] at mem
    simp [Funds10.logOf] at mem

theorem joint_spl {token inc sv} (a : SplPath p sys token inc masterKey sv cb rb cl)
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (alloc : HonestDeviceAllocations10 w lo hi) (hash : AspisV2Client.f5w24_prover.Host)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    {meter : Meter 1 1 2 (Live.Tape Npriv Qpriv)} {U : ℕ}
    (cost : wireAccounted a.experiment.schedule a.experiment.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    let G := a.experiment
    let E := G.toExperiment
    (∃ honest : HonestInputPrecondition10 (payOf E) args0 Qpriv,
      Closeout.PoolResult G args0 honest lo hi io mode w a.spec (a.runtime sdk valloc).cpi
        a.history a.indices (2^96-8192) 8192 U) ∧
    Close E.observed E.simulated privacyLimitWithSeed ∧ privacyLimitWithSeed < dy 130 ∧
    Fresh ∧ Expiry6.NotExpired a.send.ix ∧ Expiry6.NotExpired a.draw.ix ∧
    Funds10.Spent p a.second (Funds10.ident a.tr) ∧
    Funds10.Spent p a.finish (Funds10.ident a.tr) ∧ Funds10.Spent p a.finish (Funds10.ident a.wd) ∧
    Funds10.ident a.tr ≠ Funds10.ident a.wd ∧
    ∃ b ∈ E.law.support, E.run b = ⟨a.start,a.finish,a.events⟩ ∧
      E.authorised b a.tr 0 ∧ E.authorised b a.wd 1 ∧
      (a.history b).length = 5 ∧ a.indices b 2 = some 0 ∧ a.indices b 4 = some 1 ∧
      0 < Funds10.paid a.wd.withdrawal := by
  intro G E
  have honest : HonestInputPrecondition10 (payOf E) args0 Qpriv :=
    inputs G.pool a.salt a.start a.finish a.events a.full a.calls
  have result := Closeout.spl_pool6 G args0 honest lo hi io mode w (extra1 a.full)
    (fun _ _ _ _ _ => PMF.pure fun _ phase _ =>
      ⟨fun _ => 0, List.finRange (Fourteen.Worker.count phase), List.mem_finRange⟩)
    (fun x z => ⟨clo, chi, hash, fun _ _ _ _ _ =>
      idealSubmit (oracleOf E args0 honest (extra1 a.full) x z) (Workspace.fresh w)⟩)
    (wallet_run G.pool a.salt a.start a.finish a.events a.full a.calls) alloc
    (fun _ _ _ _ _ _ plan => idealSubmit_published _ _ _ plan)
    cost pre cr token sys inc sv (a.start sv.vaultKey) (a.runtime sdk valloc) (a.context sdk)
  obtain ⟨b,supp,hit,run⟩ := supported G.pool a.salt a.start a.finish a.events a.full a.calls a.tape a.replay
  have h : (E.out b).1 = a.full := hit
  have ht : E.trace b = a.full := h
  have tx := a.send.authorise (E := E) b 0 rfl rfl rfl
    ((a.spends b _).mpr ⟨h,.inl rfl⟩) rfl ht a.consistent
  have wd := a.draw.authorise (E := E) b 1 rfl rfl rfl
    ((a.spends b _).mpr ⟨h,.inr rfl⟩) rfl ht a.consistent
  obtain ⟨t⟩ := asq2_execution_of_processAtPhysicalW24 sdk (a.send.step inc)
  obtain ⟨u⟩ := asq2_execution_of_processAtPhysicalW24 sdk (a.draw.step inc)
  obtain ⟨prev,both,last,neq,live,live'⟩ := a.markers sdk
  refine ⟨⟨honest,result⟩, result.privacy.2.1,result.privacy.2.2,fresh_run lo hi (arithAlloc_of_alloc10 alloc) valloc,
    live,live',prev,both,last,neq,b,supp,run,authorised_of_asq2ExecutedCallAuth24 t tx,
    authorised_of_asq2ExecutedCallAuth24 u wd,?_,?_,?_,a.payout⟩
  · rw [show a.history b = a.ledger from ite_eq_left h]; rfl
  · exact ite_eq_left h
  · exact ite_eq_left h

#print axioms joint_spl
#print axioms joint_native
end V2.JointWitness
