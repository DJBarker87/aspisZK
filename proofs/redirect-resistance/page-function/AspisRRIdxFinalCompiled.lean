import AspisRRIdxFinalTable

/-! Step (2) of job ix3: Final compiled-schedule redirect-resistance theorem with the
attempt index (`WireI`), functional model call `Fmodel`, uniform wallet nonces
(`walletMu`, `walletNu`), gate-free `OwnCampaign`, transaction contexts as submissions,
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`.

Replacing `effects.mu` and `effects.nu` in a `CompiledPayment` by `(muTag s walletNu,
nuTag s walletNu)` leaves `compiledRow` and `compiledRows` unchanged (`compiledRow_retagPayment`,
`compiledRows_retagSchedule`); only `side` changes (`retagSchedule_side` / `sideTag`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxFinal

open Classical V1Close
open scoped BigOperators
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.RrFinalM2 ManySpend.RrFix
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisRRAvgDom AspisRRFastDec
open AspisRRIdxGame AspisRRIdxLaw

attribute [local irreducible] Finset.univ Fintype.card

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section RetagCompiled

/-- Replace the wallet law fields `(mu, nu)` in `SourceEffects` by the `s`-tagged law. -/
def retagEffects (s : Equiv.Perm State) (e : Compile.SourceEffects) : Compile.SourceEffects :=
  { e with mu := muTag s walletNu, nu := nuTag s walletNu }

/-- Replace the wallet law fields `(mu, nu)` in a `CompiledPayment` by the `s`-tagged law. -/
def retagPayment (s : Equiv.Perm State) (c : CompiledPayment) : CompiledPayment :=
  { c with effects := retagEffects s c.effects }

/-- Replace the wallet law fields `(mu, nu)` in every payment of a compiled schedule. -/
def retagSchedule (s : Equiv.Perm State) (schedule : List CompiledPayment) : List CompiledPayment :=
  schedule.map (retagPayment s)

theorem retagSchedule_length (s : Equiv.Perm State) (schedule : List CompiledPayment) :
    (retagSchedule s schedule).length = schedule.length :=
  List.length_map ..

/-- Replacing `effects.mu` and `effects.nu` does not change `compiledRow`. -/
theorem compiledRow_retagPayment (s : Equiv.Perm State) (c : CompiledPayment) :
    compiledRow (retagPayment s c) = compiledRow c :=
  rfl

/-- Replacing `effects.mu` and `effects.nu` across a schedule does not change `compiledRows`. -/
theorem compiledRows_retagSchedule (s : Equiv.Perm State) (schedule : List CompiledPayment)
    (i : Fin schedule.length) :
    compiledRows (retagSchedule s schedule)
      ⟨i.val, by rw [retagSchedule_length]; exact i.isLt⟩ =
    compiledRows schedule i := by
  let idx : Fin (retagSchedule s schedule).length :=
    ⟨i.val, by rw [retagSchedule_length]; exact i.isLt⟩
  have hget : (retagSchedule s schedule)[idx] = retagPayment s schedule[i.val] :=
    List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := idx.isLt)
  unfold compiledRows
  exact Eq.trans (congrArg compiledRow hget) (compiledRow_retagPayment s _)

/-- `finite_compiled_schedule_side` for the retagged schedule `retagSchedule s schedule`
yields `ScheduleSide` with the `s`-tagged wallet law `(muTag s walletNu, nuTag s walletNu)`. -/
theorem retagSchedule_side (s : Equiv.Perm State)
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true) :
    let sched_s := retagSchedule s schedule
    let fb_s : Fin sched_s.length := ⟨fallback.val, by rw [retagSchedule_length]; exact fallback.isLt⟩
    let en_s : Nat → Fin sched_s.length := fun k =>
      ⟨(entry k).val, by rw [retagSchedule_length]; exact (entry k).isLt⟩
    Multi.ScheduleSide (compiledRows sched_s) fb_s en_s (muTag s walletNu) (nuTag s walletNu) 0 := by
  dsimp only
  refine finite_compiled_schedule_side (retagSchedule s schedule)
    ⟨fallback.val, by rw [retagSchedule_length]; exact fallback.isLt⟩
    (fun k => ⟨(entry k).val, by rw [retagSchedule_length]; exact (entry k).isLt⟩)
    ?_ platform reserve trailing
    ?_ ?_ ?_ (muTag s walletNu) (nuTag s walletNu) ?_ ?_ (wallet_keysTag s) 0 (le_refl 0)
  · intro i j hij
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hj : j.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact j.isLt
    have h1 := compiledRows_retagSchedule s schedule ⟨i.val, hi⟩
    have h2 := compiledRows_retagSchedule s schedule ⟨j.val, hj⟩
    have hpub : (compiledRows schedule ⟨i.val, hi⟩).publicInput =
        (compiledRows schedule ⟨j.val, hj⟩).publicInput := by
      rw [← h1, ← h2]
      exact hij
    have heq := distinct hpub
    exact Fin.ext (congrArg (fun x : Fin schedule.length => x.val) heq)
  · intro i
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hget : (retagSchedule s schedule)[i] = retagPayment s schedule[i.val] :=
      List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := i.isLt)
    rw [hget]
    exact returned ⟨i.val, hi⟩
  · intro i material key
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hget : (retagSchedule s schedule)[i] = retagPayment s schedule[i.val] :=
      List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := i.isLt)
    rw [hget]
    exact weights_total ⟨i.val, hi⟩ material key
  · intro i query
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hget : (retagSchedule s schedule)[i] = retagPayment s schedule[i.val] :=
      List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := i.isLt)
    rw [hget]
    exact evaluation_total ⟨i.val, hi⟩ query
  · intro i
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hget : (retagSchedule s schedule)[i] = retagPayment s schedule[i.val] :=
      List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := i.isLt)
    rw [hget]
    rfl
  · intro i
    have hi : i.val < schedule.length := by rw [← retagSchedule_length s schedule]; exact i.isLt
    have hget : (retagSchedule s schedule)[i] = retagPayment s schedule[i.val] :=
      List.getElem_map (f := retagPayment s) (l := schedule) (i := i.val) (h := i.isLt)
    rw [hget]
    rfl

end RetagCompiled

section CompiledIdxFinal

/-- Step (2): Final compiled-schedule redirect-resistance theorem with the attempt index
(`WireI`), functional model call `Fmodel`, uniform wallet nonces (`walletMu`, `walletNu`),
real Rust verifier (`rustVerdict`), and concrete fast randomised decoder `extFast`,
at any single carrier `dom` containing `idxTableCarrier`. -/
theorem redirect_resistance_idx_final_compiled_of_dom
    {W : Type}
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = walletNu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D d0 pad rest own b A ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_idx_final_table_of_dom (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D d0 pad x0 interp hok rest own b dom A
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hA hdom

/-- Step (2) at the canonical single union carrier `idxTableCarrier`. -/
theorem redirect_resistance_idx_final_compiled
    {W : Type}
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = walletNu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let dom := idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_idx_final_compiled_of_dom schedule fallback entry distinct platform reserve
    trailing returned weights_total evaluation_total hmu hnu
    initial simInitial cost charges serialize exposed D d0 pad x0 interp hok rest own b
    (idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D d0 pad rest own b A)
    A ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    hpos hw hs hc hm hinit hA (Finset.Subset.refl _)

end CompiledIdxFinal

#check @compiledRow_retagPayment
#check @compiledRows_retagSchedule
#check @retagSchedule_side
#check @redirect_resistance_idx_final_compiled_of_dom
#check @redirect_resistance_idx_final_compiled
#print axioms compiledRow_retagPayment
#print axioms compiledRows_retagSchedule
#print axioms redirect_resistance_idx_final_compiled_of_dom
#print axioms redirect_resistance_idx_final_compiled

end AspisRRIdxFinal
