import F2AverageReadyAdmission

/-! The residual witness charge with stopped entropy on the exact
schedule and the prepared wallet reduction. -/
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

theorem schedule_stopped {I S UA W Aux : Type}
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
    (salts : Fin (2^20) → I → List Key) (extra : ∀ u, I → A u)
    (fallback : Fin (2^20) → PreparedWalletPlan)
    (rows : Fin (2^20) → ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List Aeneas.Std.U8 → DeliveryDigest)
    (fill : HonestCall.Law RawFillCell) (c : Policy) (n : Nat)
    (hist : List Receipt) (raw : I → Native.Tape n)
    (adv : ∀ u, WalletBuilderAux dom b.calls (A u) → Routing.Tree (J u))
    (ext : ∀ u, J u × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))),
      let N := QP + 8000*e + NH
      let view := fun u => prepareWalletTapeView sched hnonempty (rows u) H
        (fun i => scheduleTraceKey sched hnonempty i u) (salts u) (extra u) (fallback u)
      let raux := fun u => walletBuilderAux sched dom b.calls (view u)
      let RD := fun u => (preparedWalletBuilder (fun a => a.1.1) (adv u) (ext u)).rd
      ∀ (_hOuter : ∀ u, KeyUniformIndep Phi (fun i => scheduleTraceKey sched hnonempty i u) (view u))
      (rep : ∀ u, WalletBuilderAux dom b.calls (A u) → Ω)
      (t : Nat) (rs : ∀ u, WalletBuilderAux dom b.calls (A u) → Finset Ω)
      (_hr : ∀ i a, (rs i a).card ≤ t)
      (F : Ω → Prop)
      (_hCollRed : ∀ w ∈ L.weights.map Prod.fst,
        RunNullifierCollision ((List.finRange (2^20)).map (key w)) (obs w).cands → F w)
      (_hCR : Poseidon2CR4Bound L.mass N epsP2Coll F),
      let R := siteMiss key raux inputs rep N logs decode rs obs F
      let costR := (replayCharge L raux inputs rep N).sum
      let costD := (extraCharge L raux inputs rep N logs decode rs).sum
      ∀ (_hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst, (obs w).cands =
          (RD i).realCands (raux i w) (actual w))
        (_hadv : ∀ i a o H, (((RD i).adv a).kdfQs o H).length ≤ QA)
        (_hext : ∀ i r H, (qs H ((RD i).ext r)).length ≤ 8000 * e)
        (_hROM : ∀ i, KDFRandomOracle L (fun w => key w i) (raux i) (RD i).toSim.toQAlg)
        (m d : Nat),
      let Z := cutLoss key raux RD (fun _ w => F2Fac.answer (tbl w)) obs R QA
      let E := Routing.excess L key raux RD tbl obs R QA (fun _ _ => Routing.reject) m d
      let focus := fun (w : Ω) (u : Fin (2^20)) => firstKey (obs w).cands = key w u ∧
        let S := (RD u).ans (raux u w) ((RD u).table (raux u w) (key w u))
        ∃ q, Sum.inr (q,S q) ∈ path S (adv u (raux u w)) ∧
          failedAt (sched w.1) (hnonempty w.1) (rows u w.1) (H w.1) (key w u)
            (salts u w.1) (fallback u) q
      let B := fun w => ∃ u, focus w u
      let M := fun w : Ω => ∃ u, focus w u ∧
        prepared (sched w.1) (hnonempty w.1) (rows u w.1) (H w.1) (key w u) (salts u w.1) = none
      let K := fun w : Ω => ∃ u, focus w u ∧
        matchedFailure (sched w.1) (rows u w.1) (H w.1) (key w u)
          (receipts (controller c) n hist (raw w.1))
      let X := fun w : Ω => refused c n hist (raw w.1)
      let unused := L.mass (fun w => X w ∧ ¬ (E w ∧ K w))
      let unmatched := L.mass (fun w => E w ∧ M w ∧ ¬ K w)
      let ready := L.mass (fun w => E w ∧ B w ∧ ¬ M w)
      let loss := 1 - (entropyCampaignLaw fill 2 (controller c) n hist).mass clean +
        Native.delta Phi fill c n hist raw - unused + unmatched + ready
      let a := ((2^20:Nat):ℚ)*((leaves m d:ℚ)/p8)
      let base := L.mass F + costR + costD + epsB4 (2^20) N + a
      let allowance := (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100
      L.mass Z ≤ a + loss ∧
      L.mass (obsWin obs) ≤ base + loss ∧
      (min 8000 (N+1) + t*b.submissions + leaves m d ≤ 2^95*N + 2^11 →
        base ≤ allowance) ∧
      (allowance < L.mass (obsWin obs) → allowance - base < loss) := by
  intro s coins Ω L key obs inputs logs decode tbl actual QA QP e NH hQ hp he hb A J
    salts extra fallback rows H fill c n hist raw adv ext N view raux RD hOuter rep t rs hr
    F hCollRed hCR R costR costD hReal hadv hext hROM m d Z E focus B M K X unused unmatched ready
    loss a base allowance
  have hN : N ≤ 2^113+2^33 :=
    (Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul_left 8000 he)) hb).trans (by norm_num)
  have hR (i : Fin (2^20)) (w : Ω) (hw : w ∈ L.weights.map Prod.fst) :
      (obs w).cands = (RD i).realCands (raux i w) (F2Fac.answer (tbl w)) := by
    have hi := (F2Law.joint_support Phi (drawLaw sched rest b dom s coins) w hw).1
    rw [hReal i w hw]
    simp only [actual,dite_eq_left hi,F2Fac.actual_eq,tbl]
  have hw := wallet_stopped A J Phi sched hnonempty rest b dom s coins salts extra fallback rows H
    fill c n hist raw adv ext obs R QA m d hOuter hR
  have hz : L.mass Z ≤ a + loss := hw.2.1
  have hj := wallet_charge A J Phi sched hnonempty rest b dom s coins salts extra fallback rows H
    adv ext obs R QA m d hOuter hR
  have hUnif := hj.1
  have h := schedule_sites Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu b dom rest hC hm s coins N hN (fun u => WalletBuilderAux dom b.calls (A u)) raux hUnif rep t rs hr F hCollRed hCR
  have hcut := (schedule_cut Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
      A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
      hdistinct hreturned hwt het hmu hnu b dom rest hC hm s coins 0 QA QP e NH (by omega) hp he hb
      (fun u => WalletBuilderAux dom b.calls (A u)) raux hUnif rep t rs hr F hCollRed hCR).1 (fun _ => F2Fac.Query) (fun _ => F2Fac.Table) J RD
      (fun _ w => F2Fac.answer (tbl w)) hR (fun u a pk nf f => (hj.2.1 u a pk nf f).symm ▸ Nat.zero_le 0) hadv hext hROM
  have hall : L.mass (obsWin obs) ≤ base + loss := by
    unfold base
    rw [add_assoc (L.mass F + costR + costD + epsB4 (2^20) N)]
    exact hcut.2.1.trans (add_le_add le_rfl hz)
  refine ⟨hz,hall,fun hcap => ?_,fun hbad => sub_lt_iff_lt_add'.mpr (hbad.trans_le hall)⟩
  exact (add_le_add (add_le_add (add_le_add (add_le_add hCR.2.2 le_rfl) le_rfl) le_rfl)
    le_rfl).trans (route_budget N t b.submissions _ hN costR costD h.2.2.1 h.2.2.2.1 hcap)

#print axioms schedule_stopped
end AspisE2E.F2Average
