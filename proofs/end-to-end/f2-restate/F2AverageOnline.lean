import F2AverageScanTouch

/-! An online read for every successful candidate of F2Law.observe.
All input data of observeWidth remain visible in the tree parameter. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Average
open AspisE2E.F2Night

open Classical HonestCall HonestCall.Rev2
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

section Observe

variable {I S UA W Aux : Type}
variable (Phi : HonestCall.Law I)
variable (sched : I → List CompiledPayment)
variable (hnonempty : ∀ i : I, 0 < (sched i).length)
variable (aux : I → Aux)
variable (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
variable (s0 : S)
variable (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
variable (htz : I3.StdU16TrailingZerosAdopted16Nov)
variable (A_avail : Nat → Fin 16 → Bool)
variable (rngCap : Nat → Nat)
variable (initial simInitial : WalletStore)
variable (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
variable (exposed : AspisRRPage.RplWire → List Bytes)
variable (D : LiteralByteProtocol.Decoder) (d0 : Input)
variable (x0 : AspisRR.Public)
variable (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp)
variable (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
variable (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
variable (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
variable (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
variable (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
variable (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
variable (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
variable (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
variable (s : Equiv.Perm State) (c' : Bank.Coins)
variable (ω : Σ i, TapeDraw sched i)

set_option hygiene false in
local notation "Tree" => observeWidth Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω

set_option hygiene false in
local notation "Original" => observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
  A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
  hdistinct hreturned hwt het hmu hnu s c' ω


attribute [local irreducible] observe observeWidth widthWitness R0P.poseidonPermutation

theorem observed_touch (x : AspisRR.Public) (w : SpendRelation.Wspend)
    (h : (x,w) ∈ (Original).cands) :
    ownerState w.sk ∈ qs R0P.poseidonPermutation Tree := by
  have hm : (x,w) ∈ (run R0P.poseidonPermutation Tree).1.1 := by
    rw [observeWidth_eq]
    exact h
  rw [observeWidth] at hm ⊢
  by_cases hi : ω.1 ∈ Phi.weights.map Prod.fst
  · simp only [dite_eq_left hi,run_map,qs_map] at hm ⊢
    exact width_touch _ _ _ _ _ _ _ _ _ _ _ _ _ x w hm
  · simp only [dite_eq_right hi,run,List.not_mem_nil] at hm

theorem observed_online (x : AspisRR.Public) (w : SpendRelation.Wspend)
    (h : (x,w) ∈ (Original).cands) :
    ∃ j : Fin 8000, run R0P.poseidonPermutation (readKey j.val Tree) = w.sk ∧
      (qs R0P.poseidonPermutation (readKey j.val Tree)).length = j.val := by
  exact readKey_mem _ _ _ (observed_touch Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
    A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
    hdistinct hreturned hwt het hmu hnu s c' ω x w h)
    8000 (observeWidth_queries_le Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz
    A_avail rngCap initial simInitial cost charges exposed D d0 x0 interp hok own camp
    hdistinct hreturned hwt het hmu hnu s c' ω R0P.poseidonPermutation)

#print axioms observed_touch
#print axioms observed_online
end Observe
end AspisE2E.F2Average
