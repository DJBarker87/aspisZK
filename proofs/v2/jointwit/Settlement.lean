import Native
import SettlementExpiry6

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Sound.RO Sound.RO.Exchange Sound.IOP Sound.RO.Exchange.Strict.Run
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model V2Model.Bridge
open Funds.BoundedCollision Funds.MerkleForest24 Funds.UtxoConservation24
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 Funds11 Funds11.NonVacuity
open Funds12 Funds12.Step3Discharge Refine.Rev
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local irreducible] byteRun

variable {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    {sPre s0 s1 s2 s3 : State} {q : Query}
    {payOffer : Payment.Public} {envOffer : Envelope} {proofOffer : Sound.RO.Exchange.Bytes}
    {full visible : Trace}
    (W : NativeThreeStepOnWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer full visible)

def native : TrialGame 1 :=
  game ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩ W.depSalt s0 s3 q full
    (invokedOn_of_acceptedOn W.acceptedOn).choose

/-- Agreement on the visible prefix suffices for the full wallet trace. -/
theorem replay_full :
    let c := (invokedOn_of_acceptedOn W.acceptedOn).choose
    c.recorded full ∧ Payment.validate (offerOfCall c).pay = some (offerOfCall c).pay.toStatement := by
  intro c
  obtain ⟨inv, actual⟩ := (invokedOn_of_acceptedOn W.acceptedOn).choose_spec
  have sub : visible.Sublist full := W.traceCut ▸ List.take_sublist visible.length full
  have cons : Refine.Fwd8.TraceConsistent full := by
    rw [← W.traceRun]
    exact fun {_ _ _} => byteRun_consistent _ _ _ _ _ _
  have logged := (W.replayVisibleOn c inv actual).2.2
  have recd := Call.recorded_of_actual actual
    (call_logged_of_sublist sub (fun _ _ _ => cons) logged)
  exact ⟨recd, (canonical_offer_of_acceptedOn (acceptedW24_of_acceptedW24On W.acceptedOn)
    inv cons recd).2.2⟩

/-- The same experiment supplies the physical history and the ordered
ledger. On every other trace both histories are empty. -/
theorem settlement
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : Linked.Withdrawal.sysvarLivenessRow clk rent)
    (g : As2iGenesis24 p sys (.native vaultKey) ⟨vaultKey, true⟩ cb cl sPre s0)
    (unique : ∀ id acc, AcceptedW24On p q id acc → id = W.verKey ∧ acc = W.verAccounts) :
    let G := native W
    let E := G.toExperiment
    ∃ (rt : GenesisExecutedVisibleRuntime G (.native vaultKey))
      (events : TrialSample → List LedgerEvent24)
      (offers : TrialSample → Nat → Option (Fin 1)),
      (∀ b, ∃ lanes cks, AuthenticatedHistoryPostW24 E (.native vaultKey) masterKey b
        (E.run b).initial (E.run b).final lanes cks (E.run b).events (events b) (offers b)) ∧
      (∀ b, charge24 (ledgerQueries24 modelPoseidon24Ops (events b)
        (derivedExtW E b (offers b))) ≤ 4096) ∧
      (∀ b, (E.out b).1 ≠ full → events b = []) ∧ full ≠ [] ∧ Expiry6.NotExpired W.ixWd ∧
      ∃ b ∈ E.law.support, E.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ ∧
        E.authorised b q 0 ∧ rt.cpi b q = (W.verKey, W.verAccounts) ∧
        (events b).length = 3 ∧ offers b 2 = some 0 ∧ 0 < paid q.withdrawal ∧ 0 < paid q.fee := by
  intro G E
  have hProcDep : AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) :=
    process_instruction_as2d height clear sysvar W.depLen W.depMagic W.depCall
  have hProcCk : AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) :=
    process_instruction_as2c height clear sysvar W.ckLen W.ckMagic W.ckCall
  have hProcWd : AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) :=
    process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall
  have hStepDep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s0 s1 (.deposit 1000000000) := by
    refine ⟨W.aDep, W.ixDep, hProcDep, W.depEntry, ?_⟩
    rw [W.depMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.depLink
  have hStepCk : processAtPhysicalW24 p sys (.native vaultKey) cb cl s1 s2 .checkpoint := by
    refine ⟨W.aCk, W.ixCk, hProcCk, W.ckEntry, ?_⟩
    rw [W.ckMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.ckLink
  have hStepWd : processAtPhysicalW24 p sys (.native vaultKey) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd, hProcWd, W.wdEntry, ?_⟩
    rw [W.wdMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  have hPhys3 : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s3
      [.deposit 1000000000, .checkpoint, .spend q] :=
    .poolRoot hStepDep (.poolRoot hStepCk (.poolRoot hStepWd (.nil s3)))

  let c := (invokedOn_of_acceptedOn W.acceptedOn).choose
  have inv : InvokedOn W.verKey W.verAccounts q c :=
    (invokedOn_of_acceptedOn W.acceptedOn).choose_spec.1
  obtain ⟨recorded, valid⟩ := replay_full W
  have asks : ∀ b, (E.out b).1.Sublist (E.trace b) := fun _ => List.Sublist.refl _
  have on : ∀ b, (E.out b).1 = full →
      E.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
    fun _ h => ite_eq_left h
  have off : ∀ b, (E.out b).1 ≠ full → E.run b = ⟨s0, s0, []⟩ :=
    fun _ h => ite_eq_right h
  have spent : ∀ b q', q' ∈ E.spends b → (E.out b).1 = full ∧ q' = q := by
    intro b q' mem
    unfold Experiment.spends at mem
    by_cases h : (E.out b).1 = full
    · rw [on b h] at mem
      exact ⟨h, by simpa [logOf, queries] using mem⟩
    · rw [off b h] at mem
      simp [logOf] at mem
  have genesis : ∀ b, ∃ before,
      As2iGenesis24 G.pool.pid G.pool.sys (.native vaultKey) G.pool.vault G.pool.cb G.pool.cl
        before (E.run b).initial := by
    intro b
    refine ⟨sPre, ?_⟩
    by_cases h : (E.out b).1 = full
    · rw [on b h]; exact g
    · rw [off b h]; exact g
  have hist : ∀ b, PhysicalHistoryW24 p sys (.native vaultKey) cb cl
      (E.run b).initial (E.run b).final (E.run b).events := by
    intro b
    by_cases h : (E.out b).1 = full
    · rw [on b h]; exact hPhys3
    · rw [off b h]; exact .nil _
  have cpiEq : ∀ b, q ∈ E.spends b →
      cpiOfGenesis E sdk genesis hist b q = (W.verKey, W.verAccounts) := by
    intro b mem
    obtain ⟨idEq, accEq⟩ := unique _ _
      (acceptedW24On_of_genesis_history E sdk genesis hist b q mem)
    exact Prod.ext idEq accEq
  have rt : GenesisExecutedVisibleRuntime G (.native vaultKey) :=
    { sdk := sdk, alloc := valloc, genesis := genesis, history := hist
      roLoggedVisible := by
        intro b q' mem
        obtain ⟨h, rfl⟩ := spent b q' mem
        dsimp only
        intro d hd
        rw [cpiEq b mem] at hd
        have eq : d = c := invokedOn_unique hd inv
        change d.recorded (E.out b).1
        rw [eq, h]
        exact recorded
      submittedOfSpend := by
        intro b q' mem
        obtain ⟨_, rfl⟩ := spent b q' mem
        refine ⟨0, c, ?_, rfl⟩
        rw [cpiEq b mem]
        exact inv }
  have auth : ∀ b, q ∈ E.spends b → E.authorised b q 0 := by
    intro b mem
    obtain ⟨i, hi⟩ := rt.toExecutedVisibleRuntime.authorised_of_spend asks b q mem
    exact (Subsingleton.elim i 0) ▸ hi
  let laneLeaves := singleDepositLanes24 W.depOwner depositAmt1000 W.depAsset W.depSalt
  let pub := publicPaymentOfValidated (offerOfCall c).pay _ valid
  let ledger : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pub]
  let events : TrialSample → List LedgerEvent24 := fun b => if (E.out b).1 = full then ledger else []
  let offers : TrialSample → Nat → Option (Fin 1) :=
    fun b idx => if (E.out b).1 = full ∧ idx = 2 then some 0 else none
  refine ⟨rt, events, offers, ?_, ?_, fun _ h => ite_eq_right h, ?_,
    Expiry6.process_instruction_asq2_not_expired hProcWd W.wdMagic, ?_⟩
  · intro b
    by_cases h : (E.out b).1 = full
    · have hQMem : q ∈ E.spends b := by
        unfold Experiment.spends
        rw [on b h]
        simp [logOf, queries]
      have hAuth0 := auth b hQMem
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l; by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := as2d_execution_of_processAtPhysicalW24 hStepDep
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, by change 1000000000 = 1000 * 1000000; omega⟩
      have hStep1 : AuthenticatedHistoryPostW24 E (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryPostW24.deposit (E := E)
          (spec := VaultCustodySpec.native (p := E.pool.pid) vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          .nil hStepDep hDepLink
        rw [hLanes0] at h0; exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := as2c_execution_of_processAtPhysicalW24 hStepCk; exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryPostW24 E (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := asq2_execution_of_processAtPhysicalW24 sdk hStepWd; exact ⟨exec, W.wdMatch exec⟩
      have hExecAuthG : Asq2ExecutedCallAuth24 E b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun exec ver acc vec d hVerIdx hFwd _ hRun hDeref hVerAt _ => ?_⟩
        obtain ⟨hK, hA⟩ := W.wdForward exec ver acc vec hVerIdx hFwd hRun

        have hd : InvokedOn W.verKey W.verAccounts q d :=
          ⟨vec, hK ▸ hA ▸ hRun, hDeref, hK ▸ hA ▸ hVerAt⟩
        obtain ⟨i, mt, _, recd⟩ := rt.toExecutedVisibleRuntime.matchesCall_and_recorded_of_spend
          asks hQMem (c := d) (by rw [show rt.cpi b q = _ from cpiEq b hQMem]; exact hd)
        have hi : i = 0 := Subsingleton.elim _ _
        exact ⟨hi ▸ mt, recd⟩
      have step := AuthenticatedHistoryPostW24.spend hStep2 hStepWd hSpendLink hExecAuthG valid
      rw [on b h, show events b = ledger from ite_eq_left h,
        show offers b = (fun i => if i = 2 then some 0 else none) by funext i; simp [offers, h]]
      exact ⟨_, _, step⟩
    · rw [off b h, show events b = [] from ite_eq_right h,
        show offers b = (fun _ => none) by funext i; simp [offers, h]]
      exact ⟨_, _, .nil⟩
  · intro b
    by_cases h : (E.out b).1 = full
    · rw [show events b = ledger from ite_eq_left h]
      apply charge24_le_of_3event
      intro l
      by_cases hl : l = 0
      · right; subst l; simp [laneLeaves, singleDepositLanes24]
      · left; simp [laneLeaves, singleDepositLanes24, hl]
    · rw [show events b = [] from ite_eq_right h, charge24_empty]; omega
  · intro nil
    apply W.trVisNe
    rw [← W.traceCut, nil, List.take_nil]
  · obtain ⟨b, supp, hit, run⟩ := supported G.pool W.depSalt s0 s3 [.deposit 1000000000, .checkpoint, .spend q] full (fun _ : Fin 1 => c) W.wTape W.traceRun
    have mem : q ∈ E.spends b := by
      unfold Experiment.spends
      rw [show E.run b = _ from run]
      simp [logOf, queries]
    have h : (E.out b).1 = full := hit
    refine ⟨b, supp, run, auth b mem, cpiEq b mem, ?_, ?_, ?_, ?_⟩
    · rw [show events b = ledger from ite_eq_left h]; rfl
    · exact ite_eq_left ⟨h, rfl⟩
    · obtain ⟨plan, eq, _, amt⟩ := W.qWdNative; simp [paid, eq, amt]
    · obtain ⟨plan, eq, _, amt⟩ := W.qFeeNative; simp [paid, eq, amt]

#print axioms replay_full
#print axioms settlement
end V2.JointWitness
