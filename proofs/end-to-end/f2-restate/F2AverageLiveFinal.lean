import F2AverageLivePlan

/-! Direct public-plan charge for the native receipt projection. -/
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
attribute [local irreducible] Routing.excess Routing.wide cutLoss siteMiss observe observationWords firstObservation firstWords keySet
  scheduleTraceKey drawLaw Finset.univ

open F2Reduction

open Routing

open Native
open F2Night (ScheduleRecipe DeliveryDigest)
open AspisR1.SpendRelation (Wspend)

open ManySpend.RrFinalM2 (tableLawExp)
open ManySpend.FiniteLaw

theorem schedule_live {I S UA W Aux : Type}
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
    (_hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20) :
    ∀ (s : Equiv.Perm State) (coins : Bank.Coins),
    let Ω := Σ i, TapeDraw sched i
    let L := F2Keyed.Law.sigmaD Phi (drawLaw sched rest b dom s coins)
    let key := fun w : Ω => scheduleTraceKey sched hnonempty w.1
    let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu s coins
    let tbl := fun w : Ω => routed (sched w.1) (hnonempty w.1)
    let actual := fun w : Ω =>
      if hi : w.1 ∈ Phi.weights.map Prod.fst then
        let i := w.1
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi)
          (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        F2Fac.actual (sched i) (hnonempty i) (sideTag side0 s) initial simInitial cost charges
          (payloadSerializer compactProofVecOfPublication) exposed
      else fun _ => none
    ∀ (QA QP e NH : Nat) (_hQ : QA ≤ QP)
      (_hp : QP ≤ 2^112) (_he : e ≤ 2^20) (_hb : NH ≤ 2^112)
      (A J : Fin (2^20) → Type)
    (H : I → List Aeneas.Std.U8 → DeliveryDigest) (ctrl : Policy) (choose : Live.Propose)
    (n : Nat) (hist : List Receipt) (raw : I → Native.Tape n)
    (r : ∀ i, Fin (sched i).length → Receipt)
    (fb : Fin (2^20) → PreparedWalletPlan) (extra : ∀ u, I → A u)
    (adv : ∀ u, WalletBuilderAux dom b.calls (A u) → Routing.Tree (J u))
    (ext : ∀ u, J u × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))),
      let N := QP + 8000*e + NH
      let p := Live.plans sched hnonempty H r fb
      let view := fun u i => (p u i,extra u i)
      let raux := fun u => walletBuilderAux sched dom b.calls (view u)
      let RD := fun u => (preparedWalletBuilder (fun a => a.1.1) (adv u) (ext u)).rd
      ∀ (_hOuter : ∀ u, KeyUniformIndep Phi (fun i => scheduleTraceKey sched hnonempty i u) (view u))
      (F : Ω → Prop)
      (_hCollRed : ∀ w ∈ L.weights.map Prod.fst,
        RunNullifierCollision ((List.finRange (2^20)).map (key w)) (obs w).cands → F w)
      (_hCR : Poseidon2CR4Bound L.mass N epsP2Coll F),
      ∀ (_hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst, (obs w).cands =
          (RD i).realCands (raux i w) (actual w))
        (_hadv : ∀ i a o H, (((RD i).adv a).kdfQs o H).length ≤ QA)
        (_hext : ∀ i r H, (qs H ((RD i).ext r)).length ≤ 8000 * e)
        (_hROM : ∀ i, KDFRandomOracle L (fun w => key w i) (raux i) (RD i).toSim.toQAlg),
      let B := Provider.bad sched hnonempty p
      let R := fun w => obsWin obs w ∧ ¬ F w
      let Z := cutLoss key raux RD (fun _ w => F2Fac.answer (tbl w)) obs R QA
      let allowance := (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100
      let slack := L.mass (fun w => B w.1 ∧ ¬ Z w)
      L.mass Z + slack = Phi.mass B ∧
      L.mass (obsWin obs) ≤ L.mass F + epsB4 (2^20) N + L.mass Z ∧
      L.mass (obsWin obs) + slack + Provider.margin N ≤ allowance + Phi.mass B ∧

      (let M := Live.missing sched H ctrl choose n hist raw r
       Phi.mass B ≤ Phi.mass M ∧
       (Phi.mass M = 0 →
         L.mass (obsWin obs) ≤ L.mass F + epsB4 (2^20) N ∧ L.mass (obsWin obs) ≤ allowance) ∧
       ∀ {Err : Type} (prep : HonestCall.Law (Except Err I))
          (weight : ℚ) (_hw : 0 < weight)
          (_hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
            weight * tableLawExp Phi g),
        weight * (L.mass (obsWin obs) + slack + Provider.margin N) ≤
          weight * allowance + prep.mass (Live.onReady M) ∧
        (prep.mass (Live.onReady M) ≤ weight * (Provider.margin N + slack) →
          L.mass (obsWin obs) ≤ allowance)) := by
  intro s coins Ω L key obs tbl actual QA QP e NH hQ hp he hb A J H ctrl choose n hist raw
    r fb extra adv ext N p view raux RD hOuter F hCollRed hCR hReal hadv hext hROM B R Z allowance slack
  have hh := schedule_provider Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu b dom rest _hC hm s coins QA QP e NH hQ hp he hb
      A J p extra adv ext hOuter F hCollRed hCR hReal hadv hext hROM
  have eq : L.mass Z + slack = Phi.mass B := hh.1
  have heps : L.mass (obsWin obs) ≤ L.mass F + epsB4 (2^20) N + L.mass Z := hh.2.1
  have htotal : L.mass (obsWin obs) + slack + Provider.margin N ≤ allowance + Phi.mass B :=
    hh.2.2.1
  refine ⟨eq,heps,htotal,?_⟩
  intro M
  have hB : Phi.mass B ≤ Phi.mass M :=
    Live.charge Phi sched hnonempty H ctrl choose n hist raw r fb hreturned
  refine ⟨hB,fun hz => ?_,?_⟩
  · have hslack : 0 ≤ slack := AspisRR.RealHidden.mass_nonneg _ _
    have hN : N ≤ 2^113+2^33 :=
      (Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul_left 8000 he)) hb).trans (by norm_num)
    have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hN
    have hr : 0 ≤ Provider.margin N := by
      have hpos := sub_nonneg.mpr hq
      unfold Provider.margin
      positivity
    constructor <;> linarith only [hslack,hz,eq,hB,heps,htotal,hr]
  intro Err prep weight hw hReady
  have ha : prep.mass (Live.onReady M) = weight * Phi.mass M :=
    Live.ready_charge Phi sched H ctrl choose n hist raw r prep weight hReady
  have hwit := mul_le_mul_of_nonneg_left (htotal.trans (add_le_add le_rfl hB)) hw.le
  rw [mul_add weight allowance,← ha] at hwit
  refine ⟨hwit,fun hd => ?_⟩
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add,mul_add] at hwit
  rw [mul_add] at hd
  linarith only [hwit,hd]

#print axioms schedule_live
end AspisE2E.F2Average
