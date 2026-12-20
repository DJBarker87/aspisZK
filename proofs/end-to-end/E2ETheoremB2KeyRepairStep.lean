import E2ETheoremB2ChronoStep

/-!
# E2ETheoremB2KeyRepairStep — User-Identity Masking (`userMaskPlan`) and Owner-Key `QAlg` (`pkPlanProbeQAlg`)

Isolated first half of the F-1/F-2/F-8 repair:
1. User-identity masking (`userMaskIndex`, `userMaskPlan`) replacing value-based `traceMaskIndex`.
2. Roster, protocol, admission, driver, and handed-nullifier lemmas for arbitrary `NU : Nat` and
   arbitrary nonempty schedule length `0 < (sched i).length` (eliminating `fixedEntry` clamping).
3. Owner-key-parametric `QAlg` (`pkPlanProbeQAlg`, `observePkProbeQAlg`) reconstructing
   `userMaskPlan` from a `ks u`-independent view `view u i : ViewAux` and challenger-supplied
   `pk := R0P.ownerKey (key i u)`.
4. `abstract_pk_chronological_witness_bound` and `observe_pk_abstract_step`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB2Repair

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std
open ProverAspis PVQM31
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open PVSim.Causal PVSim.Prelude
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.S8 PTOP.R2L.Asm2
open PTOP.R2L.Fix31Live (aCap)
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealAssemble
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Final7
open AspisRRPageOut3PrepProg (prepareViewProgTracked)
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4)
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.F2Keyed AspisE2E.F2Count AspisE2E.F2Law
open AspisE2E.F2Night
open AspisE2E.F2Fac (Plan Matches mask typed routed)
open AspisE2E.F2Morning
open AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe
open AspisE2E.TheoremB2 (campaignDemand_covers_compiled)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. User-identity masking (`userMaskIndex`, `userMaskPlan`) and roster reconstruction -/

/-- Select schedule rows by **user identity** (`ownerOf row = u`), never by key value equality.
Accidental key collisions (`ks u = ks v` for `u ≠ v`) never flip row selection. -/
def userMaskIndex {m NU : Nat} (ownerOf : Fin m → Fin NU) (u : Fin NU) (row : Fin m) : Option Nat :=
  if ownerOf row = u then some row.val else none

/-- Canonical user-identity masked `PreparedWalletPlan` for user `u` at scenario `i`. -/
def userMaskPlan {I : Type} {NU : Nat} (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (u : Fin NU) (i : I) : PreparedWalletPlan :=
  ⟨traceMaskSalts (sched i),
    mask (sched i) (hnonempty i) (userMaskIndex (ownerOf i) u)⟩

theorem userMask_matches {NU : Nat} (cs : List CompiledPayment)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ row : Fin cs.length, I3.CompileReturn32 cs[row].payment cs[row].compiled)
    (hRowKey : ∀ row : Fin cs.length, traceInputKey cs[row].compiled = keys (ownerOf row))
    (row : Fin cs.length) :
    Matches (traceMaskSalts cs) (keys u) (typed cs[row]) (userMaskIndex ownerOf u row) := by
  unfold userMaskIndex
  split
  · rename_i he
    have hk : traceInputKey cs[row].compiled = keys u := (hRowKey row).trans (congrArg keys he)
    apply trace_matches cs[row] (hReturn row) (keys u) (traceMaskSalts cs) row.val hk
    rw [traceMaskSalts, List.getElem?_map, List.getElem?_eq_getElem row.isLt]
    rfl
  · trivial

theorem restoreRow_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (j : Fin cs.length) :
    restoreRow ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) j = typed cs[j] :=
  F2Fac.fill_erase _ _ _ _ (userMask_matches cs ownerOf keys u hReturn hRowKey j)

theorem restoreRows_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j)) :
    restoreRows ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) = publicSchedule cs := by
  apply List.ext_getElem
  · simp only [restoreRows, List.length_ofFn, publicSchedule_length]
    rfl
  · intro i hp hc
    simp only [restoreRows, List.getElem_ofFn, publicSchedule, List.getElem_map]
    exact restoreRow_userMask cs hn ownerOf keys u hReturn hRowKey
      ⟨i, by simpa only [publicSchedule_length] using hc⟩

theorem restoreProtocols_userMask {NU : Nat} (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (hGuards : ∀ j : Fin cs.length, cs[j].effects.earlyGuard = eg ∧
      cs[j].effects.traceGuard = tg ∧ cs[j].effects.guard4 = g4) :
    restoreProtocols eg tg g4 ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) = protSigOfCompiled cs := by
  refine congrArg (Sigma.mk cs.length) (funext fun j => ?_)
  change protOfPublic eg tg g4 (restoreRow _ _ j) = (compiledRows cs j).protocol
  rw [restoreRow_userMask cs hn ownerOf keys u hReturn hRowKey j]
  exact (compiledRow_protocol_eq_protOfPublic eg tg g4 cs[j]
    (hGuards j).1 (hGuards j).2.1 (hGuards j).2.2).symm

theorem routedRow_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (r : Request) :
    routedRow ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) r =
      if Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r then
        some (fixedEntry cs.length hn r.note) else none := by
  let j := fixedEntry cs.length hn r.note
  let p : PreparedWalletPlan := ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
  let nfs := (traceMaskSalts cs).map (R0P.nullifierHash (keys u))
  change (if (sourcePublicCheck r.publicInput && publicEq r.publicInput
      (Compile.sourcePublic (restoreRow p nfs j))) = true then some j else none) =
    (if Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r then some j else none)
  have hrow : restoreRow p nfs j = typed cs[j] :=
    restoreRow_userMask cs hn ownerOf keys u hReturn hRowKey j
  rw [hrow]
  have htest : (sourcePublicCheck r.publicInput && publicEq r.publicInput
      (Compile.sourcePublic (typed cs[j]))) = true ↔
      Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r := by
    rw [Bool.and_eq_true, publicEq_true]
    rfl
  by_cases h : Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r
  · rw [ite_eq_left (htest.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (htest.mp hh)), ite_eq_right h]

theorem preparedAdmit_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (r : Request) :
    preparedAdmit ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
      ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) r = true ↔
        Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r := by
  unfold preparedAdmit
  rw [routedRow_userMask cs hn ownerOf keys u hReturn hRowKey r]
  split <;> simp_all <;> rfl

section PageRoute
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal publicPagePost

theorem preparedPagePost_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (j : Fin cs.length) (w : WireI) :
    publicPagePost prepareViewProgTracked
      (restoreRow ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
        ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) j) w =
      walletPostProg7Map cs[j] w := by
  rw [restoreRow_userMask cs hn ownerOf keys u hReturn hRowKey j]
  exact publicPagePost_eq prepareViewProgTracked cs[j] w

theorem preparedPageRoute_userMask {NU : Nat} (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (hReturn : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (hdistinct : Function.Injective (fun j : Fin cs.length => (compiledRows cs j).publicInput))
    (r : Request) (dec : Decidable (Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r)) :
    preparedPageRoute ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
        ((traceMaskSalts cs).map (R0P.nullifierHash (keys u))) r =
      if @decide _ dec then some
        (walletPostProg7Map cs[(lookup (compiledRows cs) (fixedFallback cs.length hn) r.publicInput).val])
      else none := by
  unfold preparedPageRoute
  rw [routedRow_userMask cs hn ownerOf keys u hReturn hRowKey r]
  by_cases h : Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r
  · have e := allowed_lookup (compiledRows cs) (fixedFallback cs.length hn)
      (fixedEntry cs.length hn) hdistinct r h
    rw [ite_eq_left h, ite_eq_left (@decide_eq_true _ dec h)]
    exact (congrArg some (funext (preparedPagePost_userMask cs hn ownerOf keys u hReturn hRowKey
      (fixedEntry cs.length hn r.note)))).trans
        (congrArg (fun j : Fin cs.length => some (walletPostProg7Map cs[j])) e.symm)
  · have hn' : ¬ @decide _ dec = true := fun ht => h (@of_decide_eq_true _ dec ht)
    rw [ite_eq_right h, ite_eq_right hn']
    rfl

theorem observe_userMask_hDriver {S UA W : Type} {NU : Nat}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (ownerOf : Fin cs.length → Fin NU) (keys : Fin NU → Key) (u : Fin NU)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit) (s : Equiv.Perm State)
    (hreturned : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled)
    (hRowKey : ∀ j : Fin cs.length, traceInputKey cs[j].compiled = keys (ownerOf j))
    (hdistinct : Function.Injective (fun j : Fin cs.length => (compiledRows cs j).publicInput))
    (dec : ∀ r, Decidable (Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r)) :
    let plan : PreparedWalletPlan := ⟨traceMaskSalts cs, mask cs hn (userMaskIndex ownerOf u)⟩
    OwnDriver.compile (MW := ManySpend.Witness F) (fun y => (tag s y).val) (fun _ _ => ())
      ownDrv (pubOf d0) adm
      (OwnDriver.pageWrapPublic rngCap (aCap A_avail) ioOk ioNext
        (preparedPageRoute plan (plan.salts.map (R0P.nullifierHash (keys u)))) drv 0 (availState s0)) () 0 =
    observeExplicitAt cs hn availState ioOk ioNext s0 A_avail rngCap d0 ownDrv drv
      (fun _ r => Allowed (schedulePolicy (compiledRows cs) (fixedEntry cs.length hn)) r) (fun _ => dec) s := by
  dsimp only [observeExplicitAt]
  apply congrArg (fun d => OwnDriver.compile (MW := ManySpend.Witness F) (fun y => (tag s y).val) (fun _ _ => ())
    ownDrv (pubOf d0) adm d () 0)
  symm
  apply OwnDriver.pageWrap_eq_public
  intro r
  exact preparedPageRoute_userMask cs hn ownerOf keys u hreturned hRowKey hdistinct r (dec r)

end PageRoute

/-- Per-tape handed-nullifier coverage for arbitrary `NU : Nat` and arbitrary nonempty schedule
length `0 < (sched i).length` (no `2^20` clamping artefact). -/
theorem observe_common_hHon_userKey {I : Type} {NU : Nat}
    (sched : I → List CompiledPayment) (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key) (i : I)
    (hRowKey : ∀ row : Fin (sched i).length, traceInputKey (sched i)[row].compiled = key i (ownerOf i row))
    (side0 : Multi.ScheduleSide (compiledRows (sched i))
      (fixedFallback (sched i).length (hnonempty i))
      (fixedEntry (sched i).length (hnonempty i)) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (s : Equiv.Perm State) (c' : Bank.Coins)
    (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (hreturned : ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (v : WView Bytes State (MultiTable.Seed (compiledRows (sched i)))) :
    let rows := compiledRows (sched i)
    let fb := fixedFallback (sched i).length (hnonempty i)
    let en := fixedEntry (sched i).length (hnonempty i)
    let RPL_s := MultiRpl.provider rows fb en (sideTag side0 s) initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    ∀ u ∈ ((witnessPacket RPL_s Env x0 p v ()).1.2).filterMap AspisRREnv.realSourceParser.parse,
      ∃ j : Fin NU, ∃ salt : Key,
        u.nullifier = R0P.nullifierHash (key i j) salt := by
  intro rows fb en RPL_s Env u hu
  let d_v : TapeDraw sched i := ⟨(), v.oracle, v.simSamplerCoins, v.simCodeCoins, v.simSamplerCoins, v.simCodeCoins, v.ownCoins⟩
  have hHanded : (witnessPacket RPL_s Env x0 p v ()).1.2 =
      (firstObservation RPL_s Env AspisRREnv.realSourceParser () x0 (forget realKDF p)
        (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c') d_v).handed := by
    dsimp only [firstObservation]
    unfold witnessAdversaryFirst
    rw [qeval_bind_done]
    have hTrace := qeval_erase (pubOracle RPL_s.base ()) realKDF (advTree RPL_s Env () x0 v p)
    unfold advTree at hTrace
    rw [erase_compileJ] at hTrace
    exact (congrArg Prod.snd hTrace).symm
  rw [hHanded] at hu
  let salts : Fin NU → List Key := fun _ => traceMaskSalts (sched i)
  apply firstObservation_honestNF_of_traceRoster (RP := RPL_s) (E := Env)
    (cs := sched i) (hn := hnonempty i) (salts := salts) (keys := key i)
  · exact F2Fac.actual_eq _ _ _ _ _ _ _ _ _
  · exact hreturned
  · intro row _ _
    refine ⟨ownerOf i row, row.val, hRowKey row, ?_⟩
    simp only [salts, traceMaskSalts, List.getElem?_map, List.getElem?_eq_getElem row.isLt]
    rfl
  · exact hu

/-! ## 2. Owner-key-parametric `QAlg` (`pkPlanProbeQAlg`) and repaired chronological bound -/

/-- A capped post-challenge `QAlg` that reconstructs user `u`'s `PreparedWalletPlan` from
the pre-challenge auxiliary view `a` (independent of `ks u`) and the challenger's public
owner key `pk := R0P.ownerKey (ks u)`. -/
def pkPlanProbeQAlg {Aux : Type}
    (salts : Aux → List Key)
    (planOf : Aux → Key → PreparedWalletPlan)
    (probe : Aux → PreparedWalletPlan → List Key → KQ (Option (Key × List Answer)))
    (N : Nat) : QAlg Aux where
  salts := salts
  prog := fun a pk nfs => (capQueries none N (probe a (planOf a pk) nfs)).map resultKey

theorem pkPlanProbeQAlg_count {Aux : Type}
    (salts : Aux → List Key)
    (planOf : Aux → Key → PreparedWalletPlan)
    (probe : Aux → PreparedWalletPlan → List Key → KQ (Option (Key × List Answer)))
    (N : Nat) :
    (pkPlanProbeQAlg salts planOf probe N).QCountLe N := by
  intro a pk nfs F
  change (qs F ((capQueries none N (probe a (planOf a pk) nfs)).map resultKey)).length ≤ N
  rw [AspisE2E.F2WitnessIdeal.qs_map]
  exact capQueries_count F none N _

theorem pkPlanProbeQAlg_output_eq_capped {Aux1 Aux2 : Type}
    (salts1 : Aux1 → List Key)
    (planOf1 : Aux1 → Key → PreparedWalletPlan)
    (probe1 : Aux1 → PreparedWalletPlan → List Key → KQ (Option (Key × List Answer)))
    (plan2 : Aux2 → PreparedWalletPlan)
    (probe2 : Aux2 → List Key → KQ (Option (Key × List Answer)))
    (N : Nat) (k : Key) (a1 : Aux1) (a2 : Aux2)
    (hplan : planOf1 a1 (R0P.ownerKey k) = plan2 a2)
    (hsalts : salts1 a1 = (plan2 a2).salts)
    (hprobe : ∀ nfs, probe1 a1 (plan2 a2) nfs = probe2 a2 nfs) :
    ((pkPlanProbeQAlg salts1 planOf1 probe1 N).toAlg.output k a1).1 =
    ((cappedPreparedProbeQAlg plan2 probe2 N).toAlg.output k a2).1 := by
  unfold pkPlanProbeQAlg cappedPreparedProbeQAlg preparedProbeQAlg QAlg.toAlg
    AspisE2E.WitnessHardnessN1.KeyRecoveryAlg.output
  simp only [hplan, hsalts, hprobe]

/-- The repaired capped post-challenge `QAlg` for `observe` over `ObserveCommon`: receives
the pre-challenge view `a.1.1 : ViewAux` (independent of `ks u`), `aux : Aux`, common tape
`a.2`, and challenger owner key `pk := R0P.ownerKey (ks u)`, reconstructs the user-masked
`PreparedWalletPlan` via `planOf a.1.1 pk`, and runs `postChallengeProbe` capped at `QA + 100`. -/
def observePkProbeQAlg {I S UA W ViewAux Aux : Type}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (hc1 : 1 ≤ b.calls) (dom : Finset Bytes)
    (outside : Bytes → State)
    (s : Equiv.Perm State) (c' : Bank.Coins) (QA : Nat) :
    QAlg ((ViewAux × Aux) × ObserveCommon Phi sched dom b) :=
  pkPlanProbeQAlg
    (fun a => saltsOf a.1.1)
    (fun a pk => planOf a.1.1 pk)
    (fun a pl nfs =>
      postChallengeProbe hc1 pl nfs a.2.2
        realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        A_avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
        rngCap (aCap A_avail) ioOk ioNext (availState s0)
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        (fun x => (tag s x).val) (pubOf d0) adm D rustParser interp hok c')
    (QA + 100)

/-- Generalized `observePacketCollision` for arbitrary `NU : Nat` and arbitrary per-user key
vector `key : I → Fin NU → Key`. -/
def observePacketCollisionFor {I S UA W Aux : Type} {NU : Nat}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (key : I → Fin NU → Key)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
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
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (z : Σ _ : I, ObserveCommon Phi sched dom b) : Prop :=
  if hi : z.1 ∈ Phi.weights.map Prod.fst then
    let seed := projectROMCoins (protSigOfCompiled (sched z.1))
      (campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) z.1 hi) z.2.2
    let v := restoreView (protSigOfCompiled (sched z.1)).2 dom b.calls
      { rest z.1 with outside := outside } z.2.1 seed
    let side0 := finite_compiled_schedule_side (sched z.1)
      (fixedFallback (sched z.1).length (hnonempty z.1))
      (fixedEntry (sched z.1).length (hnonempty z.1)) (hdistinct z.1 hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned z.1 hi) (hwt z.1 hi) (het z.1 hi) walletMu walletNu
      (hmu z.1 hi) (hnu z.1 hi) wallet_product 0 (le_refl 0)
    let RP := MultiRpl.provider (compiledRows (sched z.1))
      (fixedFallback (sched z.1).length (hnonempty z.1))
      (fixedEntry (sched z.1).length (hnonempty z.1)) (sideTag side0 s)
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1))) D rustParser
    let p := observeExplicitAt (sched z.1) (hnonempty z.1) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched z.1)) (aux z.1)) (drv (publicSchedule (sched z.1)) (aux z.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1))
        (fixedEntry (sched z.1).length (hnonempty z.1))) r)
      (fun _ _ => Classical.propDecidable _) s
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      D interp hok c' ((List.finRange NU).map (key z.1)) ()
      (witnessPacket RP Env x0 p v ())
  else False

section AbstractStep

attribute [local irreducible] originalWitnessTest witnessPacket packetWin campaignEscapes Law.sigmaD
attribute [local irreducible] cappedPreparedProbeQAlg packetProbe packetCollision postChallengeProbe
attribute [local irreducible] MultiRpl.provider restoreView

/-- Abstract-row chronological witness bound for `pkPlanProbeQAlg`, supporting arbitrary
`NU : Nat`, arbitrary nonempty schedules `0 < m i`, and `ownerKey`-dependent `planOf`. -/
theorem abstract_pk_chronological_witness_bound {I W UA ViewAux Aux : Type} {D n : Nat}
    [Nonempty (Fin D)] (hn : 0 < n)
    (Phi : Law I)
    (m : I → Nat) (hm : ∀ i, 0 < m i)
    (rows : ∀ i, Fin (m i) → Row Compile.maskPivot F E)
    (fb : ∀ i, Fin (m i))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : ∀ i, Multi.ScheduleSide (rows i) (fb i) (fixedEntry (m i) (hm i)) mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : Request → CallCost) (charges : Request → CallCharges)
    (serialize : Serializer8) (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (dom : Finset Bytes) (outside : Bytes → State)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (rows i)))
    (wallet : Law PC50)
    (avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u0 : UA)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → ManySpend2.AspisPublication.Publication)
    (admFn : EntryContext → Bool)
    (p : ∀ i, Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (NU QA : Nat) (key : I → Fin NU → Key) (aux : I → Aux)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (xs : I → List TypedPublic)
    (cover : ∀ i, ∀ j, (rowDraw (MultiTable.protocols (rows i) j)).Covered D)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (fun j => (rows i j).publicInput))
    (hAvail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j x k, k < 8 → (rows i j).ready x k = avail k)
    (hCalls : ∀ i ∈ Phi.weights.map Prod.fst, CallsBelow n (forget realKDF (p i)))
    (hSalts : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      saltsOf (view u i) = (planOf (view u i) (R0P.ownerKey (key i u))).salts)
    (hx : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      let pl := planOf (view u i) (R0P.ownerKey (key i u))
      restoreRows pl (pl.salts.map (R0P.nullifierHash (key i u))) = xs i)
    (hTag : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      let pl := planOf (view u i) (R0P.ownerKey (key i u))
      restoreProtocols eg tg g4 pl (pl.salts.map (R0P.nullifierHash (key i u))) =
        (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig))
    (hAdmit : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst, ∀ r,
      let pl := planOf (view u i) (R0P.ownerKey (key i u))
      preparedAdmit pl (pl.salts.map (R0P.nullifierHash (key i u))) r = true ↔
        Allowed (schedulePolicy (rows i) (fixedEntry (m i) (hm i))) r)
    (hDriver : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      let pl := planOf (view u i) (R0P.ownerKey (key i u))
      OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) (ownDrv (xs i) (aux i)) pubOfFn admFn
        (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
          (preparedPageRoute pl (pl.salts.map (R0P.nullifierHash (key i u))))
          (drv (xs i) (aux i)) 0 u0) () 0 = p i)
    (hWithin : ∀ i ∈ Phi.weights.map Prod.fst, OwnDriver.Within (ownDrv (xs i) (aux i)) (drv (xs i) (aux i)) QA)
    (hHon : ∀ i ∈ Phi.weights.map Prod.fst, ∀ c : (↥dom → State) × ROMCoins D n,
      let RP := MultiRpl.provider (rows i) (fb i) (fixedEntry (m i) (hm i)) (side i)
        initial simInitial cost charges serialize exposed
      let Env := modelEnvT (F := F) (MultiTable.Seed (rows i)) dec parse
      let v := restoreView (MultiTable.protocols (rows i)) dom n { rest i with outside := outside }
        c.1 (projectROMCoins (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig) (cover i) c.2)
      ∀ w ∈ ((witnessPacket RP Env x0 (p i) v ()).1.2).filterMap AspisRREnv.realSourceParser.parse,
        ∃ j : Fin NU, ∃ salt : Key, w.nullifier = R0P.nullifierHash (key i j) salt)
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (fun i => (view u i, aux i)))
    (hROM : ∀ u,
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      let A := pkPlanProbeQAlg
        (fun a : (ViewAux × Aux) × ((↥dom → State) × ROMCoins D n) => saltsOf a.1.1)
        (fun a pk => planOf a.1.1 pk)
        (fun a pl nfs => postChallengeProbe hn pl nfs a.2.2 eg tg g4
          (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
          avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
          (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
          tagFn pubOfFn admFn dec parse interp hok coins)
        (QA + 100)
      KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
        (fun z => key z.1 u) (fun z => ((view u z.1, aux z.1), z.2)) A)
    (hCR :
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      (Law.sigmaD Phi (fun _ => common)).mass (fun z =>
        let RP := MultiRpl.provider (rows z.1) (fb z.1) (fixedEntry (m z.1) (hm z.1)) (side z.1)
          initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed (rows z.1)) dec parse
        let v := restoreView (MultiTable.protocols (rows z.1)) dom n { rest z.1 with outside := outside }
          z.2.1 (projectROMCoins (⟨m z.1, MultiTable.protocols (rows z.1)⟩ : ProtSig) (cover z.1) z.2.2)
        packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput parse)
          dec interp hok coins ((List.finRange NU).map (key z.1)) ()
          (witnessPacket RP Env x0 (p z.1) v ())) ≤ epsP2Coll (QA + 100)) :
    let L := fun i => MultiRpl.lawInd (MultiTable.protocols (rows i)) dom n (rest i) wallet
    let RP := fun i => MultiRpl.provider (rows i) (fb i) (fixedEntry (m i) (hm i)) (side i)
      initial simInitial cost charges serialize exposed
    let Env := fun i => modelEnvT (F := F) (MultiTable.Seed (rows i)) dec parse
    (Law.sigmaD Phi L).mass (fun z =>
      originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput parse)
        dec interp hok coins () x0 (p z.1) z.2) ≤
      (epsB4 NU (QA + 100) + epsP2Coll (QA + 100)) +
      (Law.sigmaD Phi L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle }) := by
  intro L RP Env
  let common := bind (uniformLaw (↥dom → State)) (fun H =>
    push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
  let J := Law.sigmaD Phi L
  let W := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput parse)
      dec interp hok coins () x0 (p z.1) z.2
  let packet := fun i (d : Draw Unit Bytes State (MultiTable.Seed (rows i))) =>
    witnessPacket (RP i) (Env i) x0 (p i) (wview { d with oracle := fixedOutside dom outside d.oracle }) ()
  let W' := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    packetWin (fun _ : Unit => (RP z.1).base) (ManySpend.RplPrem.toInput parse)
      dec interp hok coins () (packet z.1 z.2)
  let escape := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
      { z.2 with oracle := fixedOutside dom outside z.2.oracle }
  have hPointwise (z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i))) (h : W z) : W' z ∨ escape z := by
    have hf : z.2.family = () := Subsingleton.elim _ _
    have hr := originalWitnessTest_sha_or_packetWin (RP z.1) (Env z.1) x0 (p z.1)
      (ManySpend.RplPrem.toInput parse) dec interp hok coins z.2 dom
      (fixedOutside dom outside z.2.oracle) (fixedOutside_agree dom outside z.2.oracle) h
    simpa only [W', escape, packet, hf] using hr
  have hSHA : J.mass W ≤ J.mass W' + J.mass escape :=
    (AspisRR.RealComposition.mass_mono J W (fun z => W' z ∨ escape z) hPointwise).trans
      (AspisRR.RealComposition.mass_or_le J W' escape)
  let replay := fun i (c : (↥dom → State) × ROMCoins D n) =>
    let v := restoreView (MultiTable.protocols (rows i)) dom n { rest i with outside := outside }
      c.1 (projectROMCoins (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig) (cover i) c.2)
    witnessPacket (RP i) (Env i) x0 (p i) v ()
  let A : QAlg ((ViewAux × Aux) × ((↥dom → State) × ROMCoins D n)) :=
    pkPlanProbeQAlg
      (fun a => saltsOf a.1.1)
      (fun a pk => planOf a.1.1 pk)
      (fun a pl nfs => postChallengeProbe hn pl nfs a.2.2 eg tg g4
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        tagFn pubOfFn admFn dec parse interp hok coins)
      (QA + 100)
  have hBound : J.mass W' ≤ epsB4 NU (QA + 100) + epsP2Coll (QA + 100) := by
    apply common_packet_bound_dep (fun i => (RP i).base) (ManySpend.RplPrem.toInput parse)
      dec interp hok coins Phi L common packet replay
      (fun i hi test => fixedOutside_common_hLaw (rows i) (fb i) (fixedEntry (m i) (hm i)) serialize
        (cover i) (side i) initial simInitial cost charges exposed (hdistinct i hi) dec parse x0
        (p i) dom n (hCalls i hi) (rest i) outside wallet test)
      NU (QA + 100) key (fun _ => ViewAux × Aux) (fun u i => (view u i, aux i)) (fun _ => A)
      (fun z hz => hHon z.1 (joint_support Phi (fun _ => common) z hz).1 z.2)
      ?_ hOuter (fun _ => pkPlanProbeQAlg_count _ _ _ (QA + 100)) hROM hCR
    intro u z hz
    have hi := (joint_support Phi (fun _ => common) z hz).1
    let pl := planOf (view u z.1) (R0P.ownerKey (key z.1 u))
    have hCore := observe_common_hOut_core hn (hm z.1) (rows z.1) (fb z.1) pl (aux z.1) (key z.1 u)
      dom outside z.2 (xs z.1) (hx u z.1 hi) eg tg g4 (hTag u z.1 hi) (cover z.1) (hAdmit u z.1 hi)
      (hdistinct z.1 hi) (rest z.1) avail serialize (hAvail z.1 hi) (side z.1) x0 initial simInitial
      cost charges exposed rngCap aC ioOk ioNext u0 drv ownDrv tagFn pubOfFn admFn (p z.1)
      (hDriver u z.1 hi) (hCalls z.1 hi) dec parse interp hok coins QA (hWithin z.1 hi)
    have hEq := pkPlanProbeQAlg_output_eq_capped
      (fun a : (ViewAux × Aux) × ((↥dom → State) × ROMCoins D n) => saltsOf a.1.1)
      (fun a pk => planOf a.1.1 pk)
      (fun a pl' nfs => postChallengeProbe hn pl' nfs a.2.2 eg tg g4
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        tagFn pubOfFn admFn dec parse interp hok coins)
      (fun a : (PreparedWalletPlan × Aux) × ((↥dom → State) × ROMCoins D n) => a.1.1)
      (fun a nfs => postChallengeProbe hn a.1.1 nfs a.2.2 eg tg g4
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        avail serialize x0 initial simInitial rngCap aC ioOk ioNext u0
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        tagFn pubOfFn admFn dec parse interp hok coins)
      (QA + 100) (key z.1 u) ((view u z.1, aux z.1), z.2) ((pl, aux z.1), z.2)
      rfl (hSalts u z.1 hi) (fun _ => rfl)
    exact hEq.trans hCore
  calc
    J.mass W ≤ J.mass W' + J.mass escape := hSHA
    _ ≤ (epsB4 NU (QA + 100) + epsP2Coll (QA + 100)) + J.mass escape :=
      add_le_add hBound (le_refl (J.mass escape))

end AbstractStep

private theorem protSigOfCompiled_eq_multiTable (cs : List CompiledPayment) :
    protSigOfCompiled cs = (⟨cs.length, MultiTable.protocols (compiledRows cs)⟩ : ProtSig) := rfl

private theorem packetCollision_v_heq {m D n : Nat}
    (rows : Fin m → Row Compile.maskPivot F E) (fb : Fin m) (en : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fb en mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (keys : List Key)
    (p : Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (Q : Fin m → V1Close.PublicProtocol Compile.maskPivot F E)
    (hPQ : MultiTable.protocols rows = Q)
    (dom : Finset Bytes)
    (restP : MultiCampaign.Rest (MultiTable.protocols rows))
    (restQ : MultiCampaign.Rest Q) (hrest : HEq restP restQ)
    (outside : Bytes → State) (H : ↥dom → State)
    (cP : ∀ j, (rowDraw (MultiTable.protocols rows j)).Covered D)
    (cQ : ∀ j, (rowDraw (Q j)).Covered D)
    (t : ROMCoins D n)
    (vQ : WView Bytes State (MultiTable.Seed rows))
    (hvQ : HEq vQ (restoreView Q dom n { restQ with outside := outside } H
      (projectROMCoins (⟨m, Q⟩ : ProtSig) cQ t))) :
    let RP := MultiRpl.provider rows fb en side initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec rustParser
    let vP := restoreView (MultiTable.protocols rows) dom n { restP with outside := outside } H
      (projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cP t)
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      dec interp hok coins keys () (witnessPacket RP Env x0 p vP ()) =
    packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
      dec interp hok coins keys () (witnessPacket RP Env x0 p vQ ()) := by
  subst hPQ
  cases hrest
  have hc : cP = cQ := funext fun j => Subsingleton.elim _ _
  subst hc
  have hv : vQ = restoreView (MultiTable.protocols rows) dom n { restP with outside := outside } H
      (projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cP t) := eq_of_heq hvQ
  rw [hv]

/-- Specialization of `abstract_pk_chronological_witness_bound` to `observe` on `restrictLaw Phi`
using user-identity masking `userMaskPlan` and `pkPlanProbeQAlg`. -/
theorem observe_pk_abstract_step {I S UA W ViewAux Aux : Type} {NU : Nat}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (hc1 : 1 ≤ b.calls)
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
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (fun o c x w => (ownDrv (publicSchedule (sched i)) (aux i) o c x w).sha realKDF) b
        ((drv (publicSchedule (sched i)) (aux i)).project realKDF))
    (QA : Nat)
    (hWithin : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) (aux i)) (drv (publicSchedule (sched i)) (aux i)) QA)
    (hRowKey : ∀ i ∈ Phi.weights.map Prod.fst, ∀ row : Fin (sched i).length,
      traceInputKey (sched i)[row].compiled = key i (ownerOf i row))
    (hPlanOf : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      planOf (view u i) (R0P.ownerKey (key i u)) = userMaskPlan sched hnonempty ownerOf u i)
    (hSaltsOf : ∀ u, ∀ i ∈ Phi.weights.map Prod.fst,
      saltsOf (view u i) = traceMaskSalts (sched i))
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (hOuter : ∀ u : Fin NU, KeyUniformIndep Phi (fun i => key i u) (fun i => (view u i, aux i)))
    (hROM : ∀ u : Fin NU,
      KDFRandomOracle (Law.sigmaD Phi (fun _ => observeCommonLaw Phi sched dom b s))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (observePkProbeQAlg Phi sched saltsOf planOf availState ioOk ioNext s0 A_avail rngCap
          initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA))
    (hCR : (Law.sigmaD Phi (fun _ => observeCommonLaw Phi sched dom b s)).mass
      (observePacketCollisionFor Phi sched hnonempty key aux availState ioOk ioNext s0
        contents_exact htz A_avail rngCap initial simInitial cost charges exposed
        D d0 x0 interp hok rest ownDrv drv b dom outside
        hdistinct hreturned hwt het hmu hnu s c') ≤ epsP2Coll (QA + 100)) :
    let wallet_s : Law PC50 := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
    let L := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      MultiRpl.lawInd (MultiTable.protocols (compiledRows (sched x.1))) dom b.calls (rest x.1) wallet_s
    let side0 := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      finite_compiled_schedule_side (sched x.1)
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) (hdistinct x.1 x.2)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned x.1 x.2) (hwt x.1 x.2) (het x.1 x.2) walletMu walletNu
        (hmu x.1 x.2) (hnu x.1 x.2) wallet_product 0 (le_refl 0)
    let RP := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      MultiRpl.provider (compiledRows (sched x.1)) (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) (sideTag (side0 x) s)
        initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched x.1))) D rustParser
    let p := fun x : { i : I // i ∈ Phi.weights.map Prod.fst } =>
      observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
          (fixedEntry (sched x.1).length (hnonempty x.1))) r)
        (fun _ _ => Classical.propDecidable _) s
    (Law.sigmaD (restrictLaw Phi) L).mass (fun z =>
      originalWitnessTest (RP z.1) (Env z.1) (ManySpend.RplPrem.toInput rustParser)
        D interp hok c' () x0 (p z.1) z.2) ≤
      (epsB4 NU (QA + 100) + epsP2Coll (QA + 100)) +
      (Law.sigmaD (restrictLaw Phi) L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle }) := by
  let D_cov : Nat := campaignDemand Phi (fun i => protSigOfCompiled (sched i))
  let _ : Nonempty (Fin D_cov) := Fin.pos_iff_nonempty.mp (campaignDemand_pos Phi (fun i => protSigOfCompiled (sched i)))
  let wallet_s : Law PC50 := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s)
  let side0 : ∀ x : { i : I // i ∈ Phi.weights.map Prod.fst },
      Multi.ScheduleSide (compiledRows (sched x.1))
        (fixedFallback (sched x.1).length (hnonempty x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1)) walletMu walletNu 0 :=
    fun x => finite_compiled_schedule_side (sched x.1)
      (fixedFallback (sched x.1).length (hnonempty x.1))
      (fixedEntry (sched x.1).length (hnonempty x.1)) (hdistinct x.1 x.2)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
      (hreturned x.1 x.2) (hwt x.1 x.2) (het x.1 x.2) walletMu walletNu
      (hmu x.1 x.2) (hnu x.1 x.2) wallet_product 0 (le_refl 0)
  have hCR_sub :
      (Law.sigmaD (restrictLaw Phi) (fun _ => observeCommonLaw Phi sched dom b s)).mass
        (fun z =>
          let RP := MultiRpl.provider (compiledRows (sched z.1.1))
            (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
            (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0 z.1) s)
            initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
          let Env := modelEnvT (F := F) (MultiTable.Seed (compiledRows (sched z.1.1))) D rustParser
          let p := observeExplicitAt (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0 A_avail rngCap d0
            (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1)) (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
            (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
              (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
            (fun _ _ => Classical.propDecidable _) s
          let v := restoreView (MultiTable.protocols (compiledRows (sched z.1.1))) dom b.calls
            { rest z.1.1 with outside := outside } z.2.1
            (projectROMCoins (⟨(sched z.1.1).length, MultiTable.protocols (compiledRows (sched z.1.1))⟩ : ProtSig)
              (campaignDemand_covers_compiled Phi sched z.1.1 z.1.2) z.2.2)
          packetCollision (fun _ : Unit => RP.base) (ManySpend.RplPrem.toInput rustParser)
            D interp hok c' ((List.finRange NU).map (key z.1.1)) ()
            (witnessPacket RP Env x0 p v ())) ≤ epsP2Coll (QA + 100) := by
    have hr := restrictLaw_sigmaD_mass Phi (fun _ => observeCommonLaw Phi sched dom b s)
      (observePacketCollisionFor Phi sched hnonempty key aux availState ioOk ioNext s0
        contents_exact htz A_avail rngCap initial simInitial cost charges exposed
        D d0 x0 interp hok rest ownDrv drv b dom outside
        hdistinct hreturned hwt het hmu hnu s c')
    refine le_trans (le_of_eq ?_) (hr.le.trans hCR)
    congr 1
    funext z
    simp only [observePacketCollisionFor, dite_eq_left z.1.2]
    exact packetCollision_v_heq (compiledRows (sched z.1.1))
      (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
      (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0 z.1) s)
      initial simInitial cost charges exposed D x0 interp hok c'
      ((List.finRange NU).map (key z.1.1))
      (observeExplicitAt (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1)) (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
        (fun _ _ => Classical.propDecidable _) s)
      (protSigOfCompiled (sched z.1.1)).2 rfl dom (rest z.1.1) (rest z.1.1) HEq.rfl outside z.2.1
      (campaignDemand_covers_compiled Phi sched z.1.1 z.1.2)
      (campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) z.1.1 z.1.2) z.2.2
      _ HEq.rfl
  exact abstract_pk_chronological_witness_bound (D := D_cov) (n := b.calls) hc1
    (restrictLaw Phi)
    (fun x => (sched x.1).length) (fun x => hnonempty x.1)
    (fun x => compiledRows (sched x.1))
    (fun x => fixedFallback (sched x.1).length (hnonempty x.1))
    (fun x => sideTag (side0 x) s)
    initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    D rustParser x0 interp hok c'
    dom outside (fun x => rest x.1) wallet_s A_avail rngCap (aCap A_avail) ioOk ioNext (availState s0)
    realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    drv ownDrv (fun y => (tag s y).val) (pubOf d0) adm
    (fun x => observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1))) r)
      (fun _ _ => Classical.propDecidable _) s)
    NU QA
    (fun x => key x.1) (fun x => aux x.1)
    (fun u x => view u x.1) saltsOf planOf
    (fun x => publicSchedule (sched x.1))
    (fun x j => campaignDemand_covers_compiled Phi sched x.1 x.2 j)
    (fun x _ => hdistinct x.1 x.2)
    (fun x _ => observe_traceMask_hAvail (sched x.1) A_avail (hA_avail x.1 x.2))
    (fun x _ => observeExplicitAt_callsBelow (sched x.1) (hnonempty x.1) availState ioOk ioNext s0
      A_avail rngCap d0 (ownDrv (publicSchedule (sched x.1)) (aux x.1))
      (drv (publicSchedule (sched x.1)) (aux x.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1))) r)
      (fun _ _ => Classical.propDecidable _) s b (hC x.1 x.2))
    (fun u x _ => by
      rw [hPlanOf u x.1 x.2, hSaltsOf u x.1 x.2]
      rfl)
    (fun u x _ => by
      dsimp only
      rw [hPlanOf u x.1 x.2]
      exact restoreRows_userMask (sched x.1) (hnonempty x.1) (ownerOf x.1) (key x.1) u
        (hreturned x.1 x.2) (hRowKey x.1 x.2))
    (fun u x _ => by
      dsimp only
      rw [hPlanOf u x.1 x.2]
      exact (restoreProtocols_userMask realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        (sched x.1) (hnonempty x.1) (ownerOf x.1) (key x.1) u
        (hreturned x.1 x.2) (hRowKey x.1 x.2) (hguards x.1 x.2)).trans
          (protSigOfCompiled_eq_multiTable (sched x.1)))
    (fun u x _ r => by
      dsimp only
      rw [hPlanOf u x.1 x.2]
      exact preparedAdmit_userMask (sched x.1) (hnonempty x.1) (ownerOf x.1) (key x.1) u
        (hreturned x.1 x.2) (hRowKey x.1 x.2) r)
    (fun u x _ => by
      dsimp only
      rw [hPlanOf u x.1 x.2]
      exact observe_userMask_hDriver (sched x.1) (hnonempty x.1) (ownerOf x.1) (key x.1) u
        availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
        s (hreturned x.1 x.2) (hRowKey x.1 x.2) (hdistinct x.1 x.2) (fun _ => Classical.propDecidable _))
    (fun x _ => hWithin x.1 x.2)
    (fun x _ c => observe_common_hHon_userKey sched hnonempty ownerOf key x.1 (hRowKey x.1 x.2)
      (side0 x) initial simInitial cost charges exposed D x0 interp hok s c' _ (hreturned x.1 x.2) _)
    (fun u => restrictLaw_keyUniformIndep Phi (fun i => key i u) (fun i => (view u i, aux i)) (hOuter u))
    (fun u => restrictLaw_kdfRandomOracle Phi (observeCommonLaw Phi sched dom b s)
      (fun i => key i u) (fun i => (view u i, aux i))
      (observePkProbeQAlg Phi sched saltsOf planOf availState ioOk ioNext s0 A_avail rngCap
        initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA) (hROM u))
    hCR_sub

#print axioms userMask_matches
#print axioms restoreRows_userMask
#print axioms observe_common_hHon_userKey
#print axioms pkPlanProbeQAlg_count
#print axioms abstract_pk_chronological_witness_bound
#print axioms observe_pk_abstract_step

end AspisE2E.TheoremB2Repair
