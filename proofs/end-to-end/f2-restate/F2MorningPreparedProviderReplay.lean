import F2MorningPreparedProvider

/-! The prepared public simulator and the original MultiRpl provider
produce the same counted driver and KDF-only extraction programs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.TableEnv
open ManySpend ManySpend.Multi ManySpend.AdaptivePublic
open PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open AspisE2E.F2Count AspisE2E.F2Reduction
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisE2E.F2WitnessIdeal (KQ)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script := Explicit AspisRR.Public (ManySpend.Witness F) Request Pub Bytes State Unit

variable {m : Nat} (rows : Fin m → Row Compile.maskPivot F E)
variable (fallback : Fin m) (entry : Nat → Fin m) (admit : Request → Bool)
variable (ready : Nat → Fin 16 → Bool) (serialize : Serializer8)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (x0 : AspisRR.Public) (initial simInitial : WalletStore)
variable (cost : Request → CallCost) (charges : Request → CallCharges)
variable (exposed : Pub → List Bytes)
variable (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)

private theorem selectedCall_ready_eq (P : V1Close.PublicProtocol Compile.maskPivot F E)
    {old new : AspisRR.Public → Nat → Fin 16 → Bool}
    (serialize : Serializer8) (i : Nat) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : SimulatorTape P) (h : ∀ k < 8, old x k = new x k) :
    selectedCall P old serialize i x st pc tape = selectedCall P new serialize i x st pc tape := by
  unfold selectedCall
  rw [publicCode_ready P old new serialize x st pc tape h]

/-- The public callback proof compares only the admitted request's eight
readiness rows. The real-proving fields are never inspected. -/
theorem table_prepared_driver
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (hAdmit : ∀ r, (admit r = true) ↔ Allowed (schedulePolicy rows entry) r)
    (hReady : ∀ j x k, k < 8 → (rows j).ready x k = ready k)
    (v : WView Bytes State (MultiTable.Seed rows)) (p : Script) :
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let PP := preparedProvider (MultiTable.protocols rows) entry admit ready serialize x0 initial simInitial
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    (advTree RP Env () x0 v p).toKQ (Function.uncurry (pubOracle RP.base ())) =
      (advTree PP Env () x0 v p).toKQ (preparedPublicAnswers admit) := by
  intro RP PP Env
  have ho : Function.uncurry (pubOracle RP.base ()) = preparedPublicAnswers admit := by
    funext q
    rcases q with ⟨⟨⟩,r⟩
    have hd := AspisRR.Indep.decide_eq_of_iff (RP.base.allowedDecidable () r) (inferInstance : Decidable (admit r = true))
      (hAdmit r).symm
    change (if @decide _ (RP.base.allowedDecidable () r) = true then some r.publicInput else none) =
      (if admit r = true then some r.publicInput else none)
    rw [hd]
    cases h : admit r <;> simp [h]
  rw [ho]
  unfold advTree
  apply compileJ_public_face RP PP Env (fun _ r => (hAdmit r).symm) rfl rfl (fun _ _ _ _ => rfl)
  rintro i ⟨⟩ r ss h
  have ha := (hAdmit r).mpr h
  have hx : (preparedPublicAnswers admit ((),r)).getD x0 = r.publicInput := by
    simp only [preparedPublicAnswers, ha, ↓reduceIte, Option.getD]
  rw [hx]
  calc
    _ = selectedCall (rows (entry r.note)).protocol (rows (entry r.note)).ready serialize i r.publicInput ss
          (v.simSamplerCoins i).simCoins ((v.simSamplerCoins i).tapes (entry r.note)) :=
        simPhaseCall_selected rows fallback entry hdistinct serialize i r ss h RP rfl
          (v.simSamplerCoins i) (v.simCodeCoins i)
    _ = selectedCall (rows (entry r.note)).protocol (fun _ => ready) serialize i r.publicInput ss
          (v.simSamplerCoins i).simCoins ((v.simSamplerCoins i).tapes (entry r.note)) :=
        selectedCall_ready_eq _ serialize i r.publicInput ss _ _ (hReady (entry r.note) r.publicInput)
    _ = _ := rfl

theorem table_prepared_probe
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (hAdmit : ∀ r, (admit r = true) ↔ Allowed (schedulePolicy rows entry) r)
    (hReady : ∀ j x k, k < 8 → (rows j).ready x k = ready k)
    (v : WView Bytes State (MultiTable.Seed rows)) (p : Script)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) :
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let PP := preparedProvider (MultiTable.protocols rows) entry admit ready serialize x0 initial simInitial
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    ((advTree RP Env () x0 v p).toKQ (Function.uncurry (pubOracle RP.base ()))).bind
      (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse) D interp hok coins RP) =
    ((advTree PP Env () x0 v p).toKQ (preparedPublicAnswers admit)).bind
      (contactExt AspisRREnv.realSourceParser (ManySpend.RplPrem.toInput parse) D interp hok coins PP) := by
  intro RP PP Env
  have he := table_prepared_driver rows fallback entry admit ready serialize side x0 initial
    simInitial cost charges exposed D parse hdistinct hAdmit hReady v p
  change (advTree RP Env () x0 v p).toKQ (Function.uncurry (pubOracle RP.base ())) =
    (advTree PP Env () x0 v p).toKQ (preparedPublicAnswers admit) at he
  rw [he]
  exact congrArg _ (funext (contactExt_public_face RP PP _ _ D interp hok coins rfl))

#print axioms table_prepared_driver
#print axioms table_prepared_probe
end AspisE2E.F2Morning.Probe
