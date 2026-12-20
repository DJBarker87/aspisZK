import F2AverageReplayLaw
import F2AverageSiteObserved
import F2AverageSiteBudget

/-! Residual misses after charging the actual owner replay and accepted prefixes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall HonestCall.Rev2
open AspisE2E.F2Night
open AspisE2E.F2Law AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.F2Count (forget)
open AspisE2E.F2CountExt (PState inducedKDF extFastQ)
open AspisE2E.F2Fac (routed)
open AspisRR.RealAssemble (cTbl)
open AspisWX (firstContactPos)
open AspisRR.RealWitnessGame (pubOracle wview)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRefine.Stage2 (EntryContext)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRRIdxGame AspisRRIdxFinal AspisRRIdxLaw
open AspisRRPageOut3Final7 (walletPostProg7Map)
open AspisRRPageOut2Call (pageOutMaskWrap2)
open AspisRR.TableEnv (modelEnvT)
open AspisRREnv AspisRRRustCtx AspisRRFastDec
open PTOP.R2L.Fix31Live (aCap)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.Quick ManySpend.PublicCampaign
open AspisRRPage (RplWire)
open AspisRROwnFree
open AspisRRPageOut (i2_tryReserveContents_of_c pageOutBudget)
open ManySpend.RrFix (TypedPublic publicSchedule fixedFallback fixedEntry)
open PTOP.Satisfier (F walletMu walletNu wallet_product)
open PTOP.R2L.Asm2 (payloadSerializer)
open PTOP.R2L.S8 (compactProofVecOfPublication)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] compactProofVecOfPublication

open WitnessHardnessN1 F2Morning
open UtxoConservation (epsP2Coll)
attribute [local irreducible] observe observationWords firstObservation firstWords keySet
  scheduleTraceKey drawLaw Finset.univ

theorem schedule_sites {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20) :
    ∀ (s : Equiv.Perm State) (coins : Bank.Coins),
    let Ω := Σ i, TapeDraw sched i
    let L := F2Keyed.Law.sigmaD Phi (drawLaw sched rest b dom s coins)
    let key := fun w : Ω => scheduleTraceKey sched hnonempty w.1
    let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins
    let inputs := fun w : Ω => qs R0P.poseidonPermutation
      (observeWidth Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
        A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
        hdistinct hreturned hwt het hmu hnu s coins w)
    let logs := fun w : Ω => journalSites (run R0P.poseidonPermutation
      (observeWidth Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
        A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
        hdistinct hreturned hwt het hmu hnu s coins w)).2.1
    let decode := decodeSite (ManySpend.RplPrem.toInput rustParser) D interp hok coins R0P.poseidonPermutation
    ∀ (N : Nat) (_hN : N ≤ 2^113+2^33)
      (A : Fin (2^20) → Type) (raux : ∀ i, Ω → A i)
      (_hUnif : ∀ i, KeyUniformIndep L (fun w => key w i) (raux i))
      (rep : ∀ i, A i → Ω)
      (t : Nat) (rs : ∀ i, A i → Finset Ω) (_hr : ∀ i a, (rs i a).card ≤ t)
      (F : Ω → Prop)
      (_hCollRed : ∀ w ∈ L.weights.map Prod.fst,
        RunNullifierCollision ((List.finRange (2^20)).map (key w)) (obs w).cands → F w)
      (_hCR : Poseidon2CR4Bound L.mass N epsP2Coll F),
      let z := L.mass (siteMiss key raux inputs rep N logs decode rs obs F)
      let c := (replayCharge L raux inputs rep N).sum
      let d := (extraCharge L raux inputs rep N logs decode rs).sum
      L.mass (omitted key raux inputs rep N obs F) ≤ d + z ∧
      L.mass (obsWin obs) ≤ L.mass F + c + d + z ∧
      c ≤ 2^20 * ((min 8000 (N+1):Nat)/p8) ∧
      d ≤ 2^20 * (((t*b.submissions:Nat):ℚ)/p8) ∧
      (min 8000 (N+1) + t*b.submissions ≤ 2^95*N + 2^11 →
        L.mass (obsWin obs) ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 + z) := by
  intro s coins Ω L key obs inputs logs decode N hN A raux hUnif rep t rs hr F hCollRed hCR z c d
  have h := schedule_replay Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu b dom rest hm s coins N hN A raux hUnif rep F hCollRed hCR
  obtain ⟨he,hd⟩ := extra_bound L key raux inputs rep N logs decode rs b.submissions t
    (fun w => observed_sites_le Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins w R0P.poseidonPermutation b (hC w.1)) hr hUnif
  rw [Nat.cast_pow,Nat.cast_ofNat] at hd
  have hz := (site_split L key raux inputs rep N logs decode rs obs F
    (observe_honestNF_scheduleTraceKey Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu b dom rest hm s coins) hCollRed
    (fun w => observed_touch Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins w)
    (fun w => observed_site Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins w)).trans (add_le_add he le_rfl)
  have hall : L.mass (obsWin obs) ≤ L.mass F + c + d + z := by
    rw [add_assoc (L.mass F + c)]
    exact h.1.trans (add_le_add le_rfl hz)
  refine ⟨hz,hall,h.2.1,hd,fun hcap => hall.trans (add_le_add ?_ le_rfl)⟩
  exact (add_le_add (add_le_add hCR.2.2 le_rfl) le_rfl).trans
    (site_budget N t b.submissions hN c d h.2.1 hd hcap)

#print axioms schedule_sites
end AspisE2E.F2Average
