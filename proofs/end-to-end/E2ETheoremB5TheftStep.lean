import E2ETheoremB2KeyRepairStep
import E2ETheoremB5Scan

/-!
# E2ETheoremB5TheftStep — Abstract Multi-Submission Reduction under `Bounded.CollisionBound`

Wires `E2ETheoremB5Scan` (`allAcceptedScan5`, `theftCollisionQueries`,
`theftPacketWin5_imp_keyRec_or_boundedWins`) into `ObserveCommon` and proves:
- `common_theft_packet_bound_dep_b5`,
- `abstract_theft_pk_chronological_witness_bound_b5`,
- `observe_theft_pk_abstract_step_b5`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std
open ProverAspis PVQM31
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisR1.SpendRelation AspisWideTower CompPoly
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
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealSwap
open AspisRR.TableEnv (modelEnvT)
open AspisRREnv AspisRR.Seam3.Generic
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Final7
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4 epsKeyRec mass_exists_fin_le)
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.F2Keyed AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2Law
open AspisE2E.F2Night (traceInputKey traceInputSalt)
open AspisE2E.F2Morning AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe
open AspisE2E.TheoremB2 (campaignDemand_covers_compiled)
open AspisE2E.TheoremB2Repair
open AspisE2E.Bounded

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD R0P.poseidonPermutation R0P.ownerKey R0P.nullifierHash
  fastScan5 fastScan5Inputs theftCollisionQueries allAcceptedScan5 extFast resultKey resultLearned

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ScriptK := Explicit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Pub Bytes State Unit

/-- Mirror of `E2ETheoremB5TheftModel.protectedInputs` (definitionally equal). -/
def protectedInputsStep (cs : List CompiledPayment) (extra : List (Key × Key)) : List (Key × Key) :=
  cs.map (fun c => (traceInputKey c.compiled, traceInputSalt c.compiled)) ++ extra

/-! ## 1. Submission-Count Bound and `scrubJ` Invariance -/

private theorem countAcceptedList5_append {Public Request Publication Q A Ctx : Type}
    (L1 L2 : List (HonestCall.Entry Public Request Publication Q A Ctx)) :
    countAcceptedList5 (L1 ++ L2) = countAcceptedList5 L1 + countAcceptedList5 L2 := by
  simp [countAcceptedList5, List.filter_append, List.length_append]

private theorem countAcceptedList5_embed_external {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (origin : Origin) (p : HonestCall.Program Q A R) (H : Q → A) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
      countAcceptedList5 (entries ((embed (external RP.base origin p st ss)).runFrom H s).journal) = 0 := by
  induction p with
  | done _ => intro _ _ _; rfl
  | ask q next ih =>
    intro st ss s
    simp only [external, embed, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, countAcceptedList5, List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
    exact ih (effective s.patches H q) _ _ _

private theorem countAcceptedList5_plift {Public Request Publication Q A Ctx R : Type}
    [DecidableEq Q]
    (origin : Origin) (p : HonestCall.Program Q A R) (H : Q → A) :
    ∀ (s : OracleState Q A),
      countAcceptedList5 (entries ((plift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) origin p).runFrom H s).journal) = 0 := by
  induction p with
  | done _ => intro _; rfl
  | ask q next ih =>
    intro s
    simp only [plift, HonestCall.lift, embed, runFrom_read_eq, entries_inl, entries_append,
      entries_hitList, List.nil_append, countAcceptedList5, List.filter_cons, isAcceptedEntry5,
      Bool.false_eq_true, ↓reduceIte]
    exact ih (effective s.patches H q) _

private theorem countAcceptedList5_simPhaseCall {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) (H : Q → A) (s : OracleState Q A) :
    countAcceptedList5 (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = 0 := by
  simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
    entries_map_inr, List.append_nil]
  have h1 : countAcceptedList5 (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).journal) = 0 :=
    countAcceptedList5_plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc) H s
  set r1 := (plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s
  have h2 : countAcceptedList5 (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .code) (RP.simulateP.code i c r x r1.result.1 r1.result.2 cc)).runFrom H r1.final).journal) = 0 :=
    countAcceptedList5_plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .code) _ H r1.final
  change (List.filter isAcceptedEntry5
    (HonestCall.Entry.event (.samplerStarts i) :: (entries r1.journal ++
      HonestCall.Entry.event (.codeStarts i) ::
        entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
          (Ctx := Ctx) (.simulator i .code) (RP.simulateP.code i c r x r1.result.1 r1.result.2 cc)).runFrom H r1.final).journal))).length = 0
  simp only [List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.length_append]
  change countAcceptedList5 (entries r1.journal) + countAcceptedList5 _ = 0
  rw [h1, h2]

private theorem pscheduled_countAccepted5_le {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (q k n : Nat) (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      CampBounded q k n C →
      countAcceptedList5 (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom
        d.oracle s).journal) ≤ k := by
  induction C with
  | stop _ => intro _ _ _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
  | ask qry next ih =>
    intro q k n c st ss i j o s hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      simp only [pscheduled, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
        List.nil_append, countAcceptedList5, List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
      exact ih (effective s.patches d.oracle qry) q' k n c _ _ i j o _ (hB (effective s.patches d.oracle qry))
  | call r deliver next ih =>
    intro q k n c st ss i j o s hB
    cases n with
    | zero => exact False.elim hB
    | succ n' =>
      simp only [pscheduled, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        countAcceptedList5_append]
      have hCall0 : countAcceptedList5 (entries ((pcheckedCall RP World.simulated d i c r st ss).runFrom
          d.oracle s).journal) = 0 := by
        unfold pcheckedCall
        dsimp only
        split
        · simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, List.append_nil]
          change (List.filter isAcceptedEntry5 (HonestCall.Entry.event _ :: HonestCall.Entry.event _ :: _)).length = 0
          simp only [List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
          exact countAcceptedList5_simPhaseCall RP i c r _ ss _ _ d.oracle s
        · simp only [PTrace.runFrom, entries_inl, countAcceptedList5, List.filter_cons, List.filter_nil,
            isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          rfl
      rw [hCall0, Nat.zero_add]
      change (List.filter isAcceptedEntry5 (HonestCall.Entry.event _ :: _)).length ≤ k
      simp only [List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
      exact ih _ q k n' c _ _ (i + 1) j o _ (hB _)
  | prove _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ hB
    exact False.elim hB
  | submit code next ih =>
    intro q k n c st ss i j o s hB
    cases k with
    | zero => exact False.elim hB
    | succ k' =>
      rcases hB with ⟨_, q2, _, _, hNext⟩
      simp only [pscheduled, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        countAcceptedList5_append]
      rw [countAcceptedList5_embed_external RP .requester code d.oracle st ss s, Nat.zero_add]
      rw [countAcceptedList5_embed_external RP (.verifier j) _ d.oracle _ _ _, Nat.zero_add]
      change (List.filter isAcceptedEntry5 (HonestCall.Entry.event (.submitted j _ _) :: _)).length ≤ k' + 1
      have hStep : ∀ (b_v : Bool) (xs : List (HonestCall.Entry Public Request Publication Q A Ctx)),
          countAcceptedList5 xs ≤ k' →
          (List.filter isAcceptedEntry5 (HonestCall.Entry.event (.submitted j
            (PTrace.runFrom d.oracle (embed (external RP.base Origin.requester code st ss)) s).result.1 b_v) :: xs)).length ≤ k' + 1 := by
        intro b_v xs hxs
        cases b_v
        · simp only [List.filter_cons, isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
          exact hxs.trans (Nat.le_succ k')
        · simp only [List.filter_cons, isAcceptedEntry5, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ hxs
      exact hStep _ _ (ih _ q2 k' n c _ _ i (j + 1) o _ (hNext _))
  | advance proposed next ih =>
    intro q k n c st ss i j o s hB
    simp only [pscheduled, PTrace.runFrom, entries_inl, countAcceptedList5, List.filter_cons,
      isAcceptedEntry5, Bool.false_eq_true, ↓reduceIte]
    exact ih q k n (E.contextStep c proposed) st ss i j o s hB

private theorem simJournal_countAccepted5_le {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (q k n : Nat) (hB : CampBounded q k n C) :
    countAcceptedList5 (entries (simJournal RP E ctx C d)) ≤ k :=
  pscheduled_countAccepted5_le RP E d C q k n ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty hB

private theorem scrub_isAcceptedEntry5 {Public Request Publication Q A Ctx : Type}
    (x0 : Public) (e : HonestCall.Entry Public Request Publication Q A Ctx) :
    isAcceptedEntry5 (scrub x0 e) = isAcceptedEntry5 e := by
  cases e with
  | read _ _ _ => rfl
  | event ev =>
    cases ev with
    | request _ _ _ => rfl
    | checked _ _ ok => cases ok <;> rfl
    | replyReturned _ _ _ => rfl
    | ownReply _ _ => rfl
    | submitted _ _ ok => cases ok <;> rfl
    | contextChanged _ => rfl
    | samplerStarts _ => rfl
    | codeStarts _ => rfl

private theorem countAcceptedList5_congr_scrubJ {Public Request Publication Q A Ctx : Type}
    (x0 : Public)
    (J1 J2 : List (HonestCall.Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (h : J1.map (scrubJ x0) = J2.map (scrubJ x0)) :
    countAcceptedList5 (entries J1) = countAcceptedList5 (entries J2) := by
  have hE : (entries J1).map (scrub x0) = (entries J2).map (scrub x0) := by
    rw [← entries_scrubJ, h, entries_scrubJ]
  have hFilt : ∀ (L : List (HonestCall.Entry Public Request Publication Q A Ctx)),
      ((L.map (scrub x0)).filter isAcceptedEntry5).length = (L.filter isAcceptedEntry5).length := by
    intro L
    induction L with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, List.filter_cons, scrub_isAcceptedEntry5]
      split <;> simp [ih]
  unfold countAcceptedList5
  rw [← hFilt (entries J1), hE, hFilt (entries J2)]

private theorem candidatesNoOwn5Step_congr_scrubJ {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample W' : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public)
    (J1 J2 : List (HonestCall.Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (h : J1.map (scrubJ x0) = J2.map (scrubJ x0)) :
    candidatesNoOwn5Step RP extract J1 = candidatesNoOwn5Step RP extract J2 := by
  have hE : (entries J1).map (scrub x0) = (entries J2).map (scrub x0) := by
    rw [← entries_scrubJ, h, entries_scrubJ]
  have hLen : (entries J1).length = (entries J2).length := by
    have := congrArg List.length hE
    simpa only [List.length_map] using this
  have hTblAll : cTbl J1 = cTbl J2 := by
    rw [← cTbl_scrubJ x0 J1, h, cTbl_scrubJ x0 J2]
  unfold candidatesNoOwn5Step
  rw [hLen, hTblAll]
  apply List.filterMap_congr
  intro pos _
  have hSubIff : ∀ j pub,
      (entries J1)[pos]? = some (.event (.submitted j pub true)) ↔
      (entries J2)[pos]? = some (.event (.submitted j pub true)) := by
    intro j pub
    rw [← getElem?_scrub_submitted x0 (entries J1) pos j pub true, hE,
        getElem?_scrub_submitted x0 (entries J2) pos j pub true]
  have hAccEq : acceptedPubOf5 (entries J1)[pos]? = acceptedPubOf5 (entries J2)[pos]? := by
    cases h1 : acceptedPubOf5 (entries J1)[pos]? with
    | some pub1 =>
      obtain ⟨j1, hE1⟩ := (acceptedPubOf5_eq_some_iff _ pub1).mp h1
      have hE2 := (hSubIff j1 pub1).mp hE1
      exact ((acceptedPubOf5_eq_some_iff _ pub1).mpr ⟨j1, hE2⟩).symm
    | none =>
      cases h2 : acceptedPubOf5 (entries J2)[pos]? with
      | none => rfl
      | some pub2 =>
        obtain ⟨j2, hE2⟩ := (acceptedPubOf5_eq_some_iff _ pub2).mp h2
        have hE1 := (hSubIff j2 pub2).mpr hE2
        have hS1 := (acceptedPubOf5_eq_some_iff _ pub2).mpr ⟨j2, hE1⟩
        rw [h1] at hS1; cases hS1
  have hStep : ∀ o : Option (HonestCall.Entry Public Request Publication Q A Ctx),
      (match o with
       | some (HonestCall.Entry.event (HonestCall.Event.submitted _ pub true)) =>
         (extract (cTbl J2 (pos + 1)) pub).map fun w => (RP.base.publicationStatement pub, w)
       | _ => none) =
      (acceptedPubOf5 o).bind fun pub =>
        (extract (cTbl J2 (pos + 1)) pub).map fun w => (RP.base.publicationStatement pub, w) := by
    intro o
    cases o with
    | none => rfl
    | some e =>
      cases e with
      | read _ _ _ => rfl
      | event ev =>
        cases ev with
        | submitted _ _ ok => cases ok <;> rfl
        | _ => rfl
  exact (hStep (entries J1)[pos]?).trans
    ((congrArg (fun o => Option.bind o fun pub =>
        (extract (cTbl J2 (pos + 1)) pub).map fun w => (RP.base.publicationStatement pub, w)) hAccEq).trans
      (hStep (entries J2)[pos]?).symm)

private theorem simJournal_theftWin5_eq_packetWin {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (env : Environment AspisRR.Public Witness PubT Bytes State Unit Seed)
    (x0 : AspisRR.Public) (p : Explicit AspisRR.Public Witness Req PubT Bytes State Unit)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (keys : List Key × List (Key × Key)) (d : Draw Secrets Bytes State Seed) :
    HonestNoteWitnessWin5Step keys
      (candidatesNoOwn5Step RP (extFast toIn D interp hok coins) (simJournal RP env () (forget realKDF p) d)) =
    theftPacketWin5 RP.base toIn D interp hok coins keys
      (witnessPacket RP env x0 p (wview d) d.family) := by
  have hErase := qeval_erase (pubOracle RP.base d.family) realKDF (advTree RP env () x0 (wview d) p)
  have hComp : erase realKDF (advTree RP env () x0 (wview d) p) =
      qrunJ RP env (wview d) x0 (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty :=
    erase_compileJ RP env (wview d) x0 realKDF p () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  rw [hComp] at hErase
  have hScrub : ((advTree RP env () x0 (wview d) p).eval
        (Function.uncurry (pubOracle RP.base d.family)) realKDF).1.journal.map (scrubJ x0) =
      (simJournal RP env () (forget realKDF p) d).map (scrubJ x0) := by
    rw [← hErase]
    exact (qrunJ_sim RP env d x0 (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).1
  have hCands := candidatesNoOwn5Step_congr_scrubJ RP (extFast toIn D interp hok coins) x0 _ _ hScrub
  have hMatch :
      candidatesNoOwn5Step RP (extFast toIn D interp hok coins)
        ((advTree RP env () x0 (wview d) p).eval
          (Function.uncurry (pubOracle RP.base d.family)) realKDF).1.journal =
      theftPacketCandidates5 RP.base toIn D interp hok coins
        (witnessPacket RP env x0 p (wview d) d.family) := by
    unfold candidatesNoOwn5Step theftPacketCandidates5 witnessPacket
    dsimp only
    congr 1
    funext pos
    cases h : (entries ((advTree RP env () x0 (wview d) p).eval
        (Function.uncurry (pubOracle RP.base d.family)) realKDF).1.journal)[pos]? with
    | none => rfl
    | some e =>
      cases e with
      | read _ _ _ => rfl
      | event ev =>
        cases ev with
        | submitted _ _ b => cases b <;> rfl
        | _ => rfl
  unfold theftPacketWin5
  exact congrArg (HonestNoteWitnessWin5Step keys) (hCands.symm.trans hMatch)

private theorem witnessPacket_countAccepted5_le {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (env : Environment AspisRR.Public Witness PubT Bytes State Unit Seed)
    (x0 : AspisRR.Public) (p : Explicit AspisRR.Public Witness Req PubT Bytes State Unit)
    (q k n : Nat) (hB : CampBounded q k n (forget realKDF p))
    (v : WView Bytes State Seed) (family : Secrets)
    (d : Draw Secrets Bytes State Seed) (hv : v = wview d) (hf : family = d.family) :
    countAcceptedList5 (entries (witnessPacket RP env x0 p v family).1.1.journal) ≤ k := by
  subst hv; subst hf
  have hErase := qeval_erase (pubOracle RP.base d.family) realKDF (advTree RP env () x0 (wview d) p)
  have hComp : erase realKDF (advTree RP env () x0 (wview d) p) =
      qrunJ RP env (wview d) x0 (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty :=
    erase_compileJ RP env (wview d) x0 realKDF p () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  rw [hComp] at hErase
  have hScrub : ((advTree RP env () x0 (wview d) p).eval
        (Function.uncurry (pubOracle RP.base d.family)) realKDF).1.journal.map (scrubJ x0) =
      (simJournal RP env () (forget realKDF p) d).map (scrubJ x0) := by
    rw [← hErase]
    exact (qrunJ_sim RP env d x0 (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).1
  have hCnt := countAcceptedList5_congr_scrubJ x0 _ _ hScrub
  unfold witnessPacket
  dsimp only
  rw [hCnt]
  exact simJournal_countAccepted5_le RP env () (forget realKDF p) d q k n hB

private theorem simJournal_theftWin5_sha_or_packetWin {Secrets Witness Req PubT Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore Seed Sample SimSample)
    (env : Environment AspisRR.Public Witness PubT Bytes State Unit Seed)
    (x0 : AspisRR.Public) (p : Explicit AspisRR.Public Witness Req PubT Bytes State Unit)
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (keys : List Key × List (Key × Key)) (d : Draw Secrets Bytes State Seed)
    (dom : Finset Bytes) (H : Bytes → State) (hReplace : ∀ q ∈ dom, H q = d.oracle q)
    (h : HonestNoteWitnessWin5Step keys
      (candidatesNoOwn5Step RP (extFast toIn D interp hok coins) (simJournal RP env () (forget realKDF p) d))) :
    theftPacketWin5 RP.base toIn D interp hok coins keys
      (witnessPacket RP env x0 p (wview {d with oracle := H}) d.family) ∨
    campaignEscapes RP env () (forget realKDF p) dom {d with oracle := H} := by
  by_cases he : campaignEscapes RP env () (forget realKDF p) dom {d with oracle := H}
  · exact Or.inr he
  · apply Or.inl
    have hne : ¬ campaignEscapes RP env () (forget realKDF p) dom d := by
      intro ht
      apply he
      have hTrace := pscheduled_sim_congr RP env {d with oracle := H} d rfl rfl rfl rfl
        (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0
      unfold campaignEscapes at *
      rw [hTrace]
      exact (escapes_of_agree dom d.oracle H hReplace _ _).mp ht
    have hTrace := pscheduled_sim_congr RP env {d with oracle := H} d rfl rfl rfl rfl
      (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0
    have hAgree : ∀ q ∈ rawReadAddrs d.oracle (pscheduled RP env (fun _ => World.simulated) d
        (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty,
        H q = d.oracle q := fun q hq =>
      hReplace q (by
        by_contra hdom
        apply hne
        unfold campaignEscapes
        exact ⟨q, hq, hdom⟩)
    have hRunEq : ((pscheduled RP env (fun _ => World.simulated) {d with oracle := H}
          (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty) =
        ((pscheduled RP env (fun _ => World.simulated) d
          (forget realKDF p) () RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty) := by
      rw [hTrace]
      exact (runFrom_agree_raw _ d.oracle H OracleState.empty hAgree).1
    have hSimEq : simJournal RP env () (forget realKDF p) {d with oracle := H} =
        simJournal RP env () (forget realKDF p) d := congrArg PRun.journal hRunEq
    rw [← simJournal_theftWin5_eq_packetWin RP env x0 p toIn D interp hok coins keys {d with oracle := H}, hSimEq]
    exact h

/-! ## 2. Public Post-Challenge Multi-Submission Theft Probe & Collision Strategy -/

def theftPkPlanProbeQAlg5 {Aux : Type}
    (salts : Aux → List Key)
    (planOf : Aux → Key → PreparedWalletPlan)
    (probe : Aux → PreparedWalletPlan → Key → List Key → KQ (Option Key))
    (N : Nat) : QAlg Aux where
  salts := salts
  prog := fun a pk nfs => (capQueries none N (probe a (planOf a pk) pk nfs)).map (fun r => r.getD 0)

theorem theftPkPlanProbeQAlg5_count {Aux : Type}
    (salts : Aux → List Key)
    (planOf : Aux → Key → PreparedWalletPlan)
    (probe : Aux → PreparedWalletPlan → Key → List Key → KQ (Option Key))
    (N : Nat) :
    (theftPkPlanProbeQAlg5 salts planOf probe N).QCountLe N := by
  intro a pk nfs F
  change (qs F ((capQueries none N (probe a (planOf a pk) pk nfs)).map (fun r => r.getD 0))).length ≤ N
  rw [qs_map]
  exact capQueries_count F none N _

def probeTheftOnPublicRoster5 {W UA : Type} {m n : Nat}
    (P : Fin m → V1Close.PublicProtocol Compile.maskPivot F E) (entry : Nat → Fin m)
    (admit : ManySpend.Request → Bool)
    (post : ManySpend.Request → Option (WireI → HonestCall.Program Bytes State (Reply WireI)))
    (seed : Fin n → ReplayCoin P) (hn : 0 < n) (sha : Bytes → State)
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : OwnDriver W EntryContext Unit)
    (own : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (pk : Key) : KQ (Option Key) :=
  let RP := preparedProvider P entry admit avail serialize x0 initial simInitial
  let Env := modelEnvT (F := F) (Multi.TableSeed P) D parse
  let wrapped := OwnDriver.pageWrapPublic rngCap aC ioOk ioNext post driver 0 u
  let q := OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) own pubOfFn admFn wrapped () 0
  let v := publicProbeView P seed hn sha
  ((advTree RP Env () x0 v q).toKQ (preparedPublicAnswers admit)).bind fun r =>
    allAcceptedScan5 (ManySpend.RplPrem.toInput parse) D interp hok coins kSub pk
      (entries r.1.journal) (cTbl r.1.journal)

def postChallengeTheftProbe5 {W UA : Type} {D n : Nat} (hn : 0 < n)
    (plan : PreparedWalletPlan) (pk : Key) (nfs : List Key) (t : ROMCoins D n)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (kSub : Nat) : KQ (Option Key) :=
  let P := restoreProtocols eg tg g4 plan nfs
  let xs := restoreRows plan nfs
  runWithCover P plan.plan.pos none fun Q pos h =>
    probeTheftOnPublicRoster5 Q.2
      (fixedEntry Q.1 pos)
      (preparedAdmit plan nfs) (preparedPageRoute plan nfs)
      (projectROMCoins Q h t) hn sha avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (driver xs) (own xs) tagFn pubOfFn admFn dec parse interp hok coins kSub pk

private theorem probeTheftOnPublicRoster5_count {W UA : Type} {m n : Nat}
    (P : Fin m → V1Close.PublicProtocol Compile.maskPivot F E) (entry : Nat → Fin m)
    (admit : ManySpend.Request → Bool)
    (post : ManySpend.Request → Option (WireI → HonestCall.Program Bytes State (Reply WireI)))
    (seed : Fin n → ReplayCoin P) (hn : 0 < n) (sha : Bytes → State)
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : OwnDriver W EntryContext Unit)
    (own : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (kSub : Nat) (pk : Key)
    (F : Point → Key) (QA : Nat) (hDriver : OwnDriver.Within own driver QA) :
    (qs F (probeTheftOnPublicRoster5 P entry admit post seed hn sha avail serialize
      x0 initial simInitial rngCap aC ioOk ioNext u driver own tagFn pubOfFn admFn
      D parse interp hok coins kSub pk)).length ≤ QA + 101 * kSub := by
  dsimp only [probeTheftOnPublicRoster5]
  apply qs_length_bind_le F _ _ QA (101 * kSub)
  · rw [Inter.qs_toKQ]
    unfold advTree
    apply queries_compileJ_le
    apply OwnDriver.compile_within
    exact OwnDriver.pageWrapPublic_within rngCap aC ioOk ioNext post own driver 0 u QA hDriver
  · intro packet
    exact allAcceptedScan5_count (ManySpend.RplPrem.toInput parse) D interp hok coins kSub pk _ _ F

private theorem postChallengeTheftProbe5_count {W UA : Type} {D n : Nat} (hn : 0 < n)
    (plan : PreparedWalletPlan) (pk : Key) (nfs : List Key) (t : ROMCoins D n)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (kSub : Nat)
    (F : Point → Key) (QA : Nat)
    (hWithin : OwnDriver.Within (own (restoreRows plan nfs)) (driver (restoreRows plan nfs)) QA) :
    (qs F (postChallengeTheftProbe5 hn plan pk nfs t eg tg g4 sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u driver own tagFn pubOfFn admFn dec parse interp hok coins kSub)).length
      ≤ QA + 101 * kSub := by
  unfold postChallengeTheftProbe5 runWithCover
  dsimp only
  split
  · exact probeTheftOnPublicRoster5_count _ _ _ _ _ hn sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u _ _ tagFn pubOfFn admFn dec parse interp hok coins kSub pk F QA hWithin
  · exact Nat.zero_le _

private theorem postChallengeTheftProbe5_select {W UA : Type} {D n : Nat} (hn : 0 < n)
    (plan : PreparedWalletPlan) (pk : Key) (nfs : List Key) (t : ROMCoins D n)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (Q : ProtSig) (posQ : 0 < Q.1) (hTag : restoreProtocols eg tg g4 plan nfs = Q)
    (cover : ∀ j, (rowDraw (Q.2 j)).Covered D)
    (xs : List TypedPublic) (hx : restoreRows plan nfs = xs)
    (sha : Bytes → State) (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (driver : List TypedPublic → OwnDriver W EntryContext Unit)
    (own : List TypedPublic → Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins) (kSub : Nat) :
    postChallengeTheftProbe5 hn plan pk nfs t eg tg g4 sha avail serialize x0 initial simInitial
      rngCap aC ioOk ioNext u driver own tagFn pubOfFn admFn dec parse interp hok coins kSub =
    probeTheftOnPublicRoster5 Q.2 (fixedEntry Q.1 posQ)
      (preparedAdmit plan nfs) (preparedPageRoute plan nfs)
      (projectROMCoins Q cover t) hn sha avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (driver xs) (own xs) tagFn pubOfFn admFn dec parse interp hok coins kSub pk := by
  unfold postChallengeTheftProbe5
  dsimp only
  rw [hx]
  rw [runWithCover_congr (restoreProtocols eg tg g4 plan nfs) Q plan.plan.pos posQ hTag none _]
  exact runWithCover_active Q posQ none _ cover

private theorem observeTheft5_hOut_core {W UA Aux : Type} {D m n : Nat} (hn : 0 < n) (hm : 0 < m)
    (rows : Fin m → Row Compile.maskPivot F E) (fallback : Fin m)
    (plan : PreparedWalletPlan) (a0 : Aux) (key : Key)
    (dom : Finset Bytes) (outside : Bytes → State) (c : (↥dom → State) × ROMCoins D n)
    (xs : List TypedPublic)
    (hx : restoreRows plan (plan.salts.map (R0P.nullifierHash key)) = xs)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (hTag : restoreProtocols eg tg g4 plan (plan.salts.map (R0P.nullifierHash key)) =
      (⟨m, MultiTable.protocols rows⟩ : ProtSig))
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    (hAdmit : ∀ r, preparedAdmit plan (plan.salts.map (R0P.nullifierHash key)) r = true ↔
      Allowed (schedulePolicy rows (fixedEntry m hm)) r)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (avail : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (hAvail : ∀ j x k, k < 8 → (rows j).ready x k = avail k)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback (fixedEntry m hm) mu nu epsChk)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Pub → List Bytes)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA) (u : UA)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (p : ScriptK)
    (hDriver : OwnDriver.compile (MW := ManySpend.Witness F) tagFn (fun _ _ => ()) (ownDrv xs a0) pubOfFn admFn
      (OwnDriver.pageWrapPublic rngCap aC ioOk ioNext
        (preparedPageRoute plan (plan.salts.map (R0P.nullifierHash key))) (drv xs a0) 0 u) () 0 = p)
    (hCalls : CallsBelow n (forget realKDF p))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (QA kSub : Nat) (hWithin : OwnDriver.Within (ownDrv xs a0) (drv xs a0) QA) :
    let RP := MultiRpl.provider rows fallback (fixedEntry m hm) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec parse
    let seed := projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cover c.2
    let v := restoreView (MultiTable.protocols rows) dom n { rest with outside := outside } c.1 seed
    let pkt := witnessPacket RP Env x0 p v ()
    let probe := postChallengeTheftProbe5 hn plan (R0P.ownerKey key) (plan.salts.map (R0P.nullifierHash key))
      c.2 eg tg g4 (fun q => if h : q ∈ dom then c.1 ⟨q, h⟩ else outside q)
      avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (fun xs' => drv xs' a0) (fun xs' => ownDrv xs' a0)
      tagFn pubOfFn admFn dec parse interp hok coins kSub
    (run realKDF (capQueries none (QA + 101 * kSub) probe)).getD 0 =
      (run realKDF (allAcceptedScan5 (ManySpend.RplPrem.toInput parse) dec interp hok coins kSub
        (R0P.ownerKey key) (entries pkt.1.1.journal) (cTbl pkt.1.1.journal))).getD 0 := by
  intro RP Env seed v pkt probe
  have hCount : (qs realKDF probe).length ≤ QA + 101 * kSub := by
    apply postChallengeTheftProbe5_count hn plan (R0P.ownerKey key) (plan.salts.map (R0P.nullifierHash key))
      c.2 eg tg g4 _ avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
      (fun xs' => drv xs' a0) (fun xs' => ownDrv xs' a0) tagFn pubOfFn admFn dec parse interp hok coins kSub
      realKDF QA
    rw [hx]; exact hWithin
  rw [(capQueries_exact realKDF none (QA + 101 * kSub) probe hCount).1]
  have hVor : v.oracle = fun q => if h : q ∈ dom then c.1 ⟨q, h⟩ else outside q := by
    unfold v restoreView; rfl
  have hSel := postChallengeTheftProbe5_select hn plan (R0P.ownerKey key)
    (plan.salts.map (R0P.nullifierHash key)) c.2 eg tg g4
    (⟨m, MultiTable.protocols rows⟩ : ProtSig) hm hTag cover xs hx
    (fun q => if h : q ∈ dom then c.1 ⟨q, h⟩ else outside q)
    avail serialize x0 initial simInitial rngCap aC ioOk ioNext u
    (fun xs' => drv xs' a0) (fun xs' => ownDrv xs' a0) tagFn pubOfFn admFn dec parse interp hok coins kSub
  dsimp only [probe]
  rw [hSel]
  unfold probeTheftOnPublicRoster5
  dsimp only
  rw [hDriver]
  have hDrv := table_prepared_driver rows fallback (fixedEntry m hm)
    (preparedAdmit plan (plan.salts.map (R0P.nullifierHash key))) avail serialize side x0 initial
    simInitial cost charges exposed dec parse hdistinct hAdmit hAvail
    (publicProbeView (MultiTable.protocols rows) seed hn (fun q => if h : q ∈ dom then c.1 ⟨q, h⟩ else outside q)) p
  dsimp only at hDrv
  rw [← hDrv, F2WitnessIdeal.run_bind, Inter.run_toKQ]
  have hView := publicProbeView_exec_eq rows fallback serialize RP (by unfold RP MultiRpl.provider; rfl) Env (fun _ _ _ _ => rfl)
    dom { rest with outside := outside } c.1 seed hn x0 p realKDF hCalls
  dsimp only [RP, Env] at hView
  rw [hVor] at hView
  dsimp only [pkt, RP, Env, v]
  unfold witnessPacket
  rw [← hView]

def observeTheftPkProbeQAlg5 {I S UA W ViewAux Aux : Type}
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
  theftPkPlanProbeQAlg5
    (fun a => saltsOf a.1.1)
    (fun a pk => planOf a.1.1 pk)
    (fun a pl pk nfs =>
      postChallengeTheftProbe5 (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1) pl pk nfs a.2.2
        realModelEarlyGuard realModelTraceGuard
        (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        A_avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
        rngCap (aCap A_avail) ioOk ioNext (availState s0)
        (fun xs => drv xs a.1.2) (fun xs => ownDrv xs a.1.2)
        (fun y => (tag s y).val) (pubOf d0) adm D rustParser interp hok c' b.submissions)
    (QA + 101 * b.submissions)

def observeTheftCollisionStrategy5 {I S UA W Aux : Type} {NU : Nat}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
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
    (z : Σ _ : I, ObserveCommon Phi sched dom b) : Bounded.Queries (Key × Key) :=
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
    theftCollisionQueries (ManySpend.RplPrem.toInput rustParser)
      D interp hok c' b.submissions
      ((List.finRange NU).map (key z.1), protectedInputsStep (sched z.1) (extra z.1))
      (witnessPacket RP Env x0 p v ())
  else ⟨[], []⟩

/-! ## 3. Common-Packet Bound & Abstract Step under `Bounded.CollisionBound` -/

theorem common_theft_packet_bound_dep_b5 {I Secrets Witness Req PubT Store SimStore Common : Type}
    {Seed Sample SimSample Old : I → Type}
    (R : ∀ i, Provider Secrets AspisRR.Public Witness Req PubT Bytes State Unit Store SimStore
      (Seed i) (Sample i) (SimSample i))
    (toIn : PubT → Input) (D : LiteralByteProtocol.Decoder)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (Phi : Law I) (old : ∀ i, Law (Old i)) (common : Law Common)
    (original : ∀ i, Old i → DepPacket5 Req PubT Store SimStore)
    (replay : I → Common → DepPacket5 Req PubT Store SimStore)
    (hLaw : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (test : DepPacket5 Req PubT Store SimStore → Prop),
      (old i).mass (fun d => test (original i d)) = common.mass (fun c => test (replay i c)))
    (NU nNotes kSub N_kdf Q_ext : Nat)
    (key : I → Fin NU → Key) (notes : I → List (Key × Key))
    (hNotesCap : ∀ i ∈ Phi.weights.map Prod.fst, (notes i).length ≤ nNotes)
    (Aux : Fin NU → Type) (aux : ∀ u, I → Aux u) (A : ∀ u, QAlg (Aux u × Common))
    (hSubCap : ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      countAcceptedList5 (entries (replay z.1 z.2).1.1.journal) ≤ kSub)
    (hOut : ∀ u, ∀ z ∈ (Law.sigmaD Phi (fun _ => common)).weights.map Prod.fst,
      ((A u).toAlg.output (key z.1 u) (aux u z.1, z.2)).1 =
        (run realKDF (allAcceptedScan5 toIn D interp hok coins kSub (R0P.ownerKey (key z.1 u))
          (entries (replay z.1 z.2).1.1.journal) (cTbl (replay z.1 z.2).1.1.journal))).getD 0)
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (aux u))
    (hCount : ∀ u, (A u).QCountLe N_kdf)
    (hROM : ∀ u, KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1 u) (fun z => (aux u z.1, z.2)) (A u))
    (hCR : Bounded.CollisionBound (Law.sigmaD Phi (fun _ => common)).mass
      nullifierPair 2 Q_ext (theftCollisionAllowance NU nNotes kSub)
      (fun z => theftCollisionQueries toIn D interp hok coins kSub
        ((List.finRange NU).map (key z.1), notes z.1) (replay z.1 z.2))) :
    (Law.sigmaD Phi old).mass (fun z =>
      theftPacketWin5 (R z.1) toIn D interp hok coins
        ((List.finRange NU).map (key z.1), notes z.1) (original z.1 z.2)) ≤
      epsB4 NU N_kdf + epsP2Coll (Q_ext + theftCollisionAllowance NU nNotes kSub) := by
  let law := Law.sigmaD Phi (fun _ => common)
  let tested := fun z : Σ _ : I, Common =>
    theftPacketWin5 (R z.1) toIn D interp hok coins
      ((List.finRange NU).map (key z.1), notes z.1) (replay z.1 z.2)
  have hmass : (Law.sigmaD Phi old).mass (fun z =>
        theftPacketWin5 (R z.1) toIn D interp hok coins
          ((List.finRange NU).map (key z.1), notes z.1) (original z.1 z.2)) =
      law.mass tested := by
    rw [sigmaD_mass Phi old (fun i d =>
      theftPacketWin5 (R i) toIn D interp hok coins ((List.finRange NU).map (key i), notes i) (original i d))]
    unfold law tested
    rw [sigmaD_mass Phi (fun _ => common) (fun i c =>
      theftPacketWin5 (R i) toIn D interp hok coins ((List.finRange NU).map (key i), notes i) (replay i c))]
    unfold ManySpend.RrFinalM2.tableLawExp
    congr 1
    apply List.map_congr_left
    intro z hz
    exact congrArg (fun t => z.2 * t)
      (hLaw z.1 (List.mem_map_of_mem hz)
        (theftPacketWin5 (R z.1) toIn D interp hok coins ((List.finRange NU).map (key z.1), notes z.1)))
  rw [hmass]
  let guesses := fun z : Σ _ : I, Common =>
    ∃ u : Fin NU, ((A u).toAlg.output (key z.1 u) (aux u z.1, z.2)).1 = key z.1 u
  let found := fun z : Σ _ : I, Common =>
    Bounded.wins nullifierPair 2 (theftCollisionAllowance NU nNotes kSub)
      (theftCollisionQueries toIn D interp hok coins kSub
        ((List.finRange NU).map (key z.1), notes z.1) (replay z.1 z.2))
  have hStep : ∀ z ∈ law.weights.map Prod.fst, tested z → guesses z ∨ found z := by
    intro z hz hWin
    have hi : z.1 ∈ Phi.weights.map Prod.fst := (joint_support Phi (fun _ => common) z hz).1
    have hK1 : ((List.finRange NU).map (key z.1)).length ≤ NU := by
      simp [List.length_finRange]
    rcases theftPacketWin5_imp_keyRec_or_boundedWins (R z.1) toIn D interp hok coins
        NU nNotes kSub ((List.finRange NU).map (key z.1), notes z.1) hK1 (hNotesCap z.1 hi)
        (replay z.1 z.2) (hSubCap z hz) hWin with ⟨k, hkMem, hHit⟩ | hColl
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hkMem
      exact Or.inl ⟨u, (hOut u z hz).trans hHit⟩
    · exact Or.inr hColl
  have h1 := AspisRR.RealDelivered.mass_mono_support law _ _ hStep
  have h2 := AspisRR.RealComposition.mass_or_le law guesses found
  have h3 : law.mass guesses ≤ (NU : ℚ) * epsKeyRec N_kdf := by
    refine mass_exists_fin_le law (fun u z => ((A u).toAlg.output (key z.1 u) (aux u z.1, z.2)).1 = key z.1 u)
      (epsKeyRec N_kdf) (fun u => ?_)
    have hUnif : KeyUniformIndep law (fun z => key z.1 u) (fun z => (aux u z.1, z.2)) :=
      (sigmaD_commonProjection_unif_iff Phi (fun _ => common) common (fun _ => id)
        (fun _ _ => rfl) (fun i => key i u) (aux u)).2 (hOuter u)
    exact n1_of_kdf_random_oracle law (fun z => key z.1 u) (fun z => (aux u z.1, z.2)) (A u) N_kdf
      (hROM u) (hCount u) hUnif (toAlg_countLe (A u) N_kdf (hCount u))
  change _ ≤ (NU : ℚ) * epsKeyRec N_kdf + epsP2Coll (Q_ext + theftCollisionAllowance NU nNotes kSub)
  exact h1.trans (h2.trans (add_le_add h3 hCR))

private theorem theftCollisionQueries_v_heq {m D n : Nat}
    (rows : Fin m → Row Compile.maskPivot F E) (fb : Fin m) (en : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fb en mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (kSub : Nat) (keys : List Key × List (Key × Key))
    (p : ScriptK)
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
    (hv : HEq (restoreView Q dom n { restQ with outside := outside } H
      (projectROMCoins (⟨m, Q⟩ : ProtSig) cQ t)) vQ) :
    let RP := MultiRpl.provider rows fb en side initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) dec rustParser
    theftCollisionQueries (ManySpend.RplPrem.toInput rustParser) dec interp hok coins kSub keys
      (witnessPacket RP Env x0 p
        (restoreView (MultiTable.protocols rows) dom n { restP with outside := outside } H
          (projectROMCoins (⟨m, MultiTable.protocols rows⟩ : ProtSig) cP t)) ()) =
    theftCollisionQueries (ManySpend.RplPrem.toInput rustParser) dec interp hok coins kSub keys
      (witnessPacket RP Env x0 p vQ ()) := by
  subst hPQ
  cases hrest
  have hc : cP = cQ := funext fun _ => Subsingleton.elim _ _
  subst hc
  cases hv
  rfl

private theorem observeExplicitAt_campBounded5 {S UA W : Type}
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA) (s0 : S)
    (A_avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (d0 : Input)
    (ownDrv : Nat → Unit → AspisRR.Public → W → Driver.Script Bytes State (Reply WireI))
    (drv : OwnDriver W EntryContext Unit)
    (allowed : Unit → ManySpend.Request → Prop) (dec : ∀ c r, Decidable (allowed c r))
    (s : Equiv.Perm State) (b : HonestCall.Budget)
    (hC : OwnInClass (fun o c x w => (ownDrv o c x w).sha realKDF) b (drv.project realKDF)) :
    CampBounded (pageOutBudget b).work b.submissions b.calls
      (forget realKDF (observeExplicitAt cs hn availState ioOk ioNext s0 A_avail rngCap d0
        ownDrv drv allowed dec s)) := by
  rw [observeExplicitAt_forget cs hn availState ioOk ioNext s0 A_avail rngCap d0 ownDrv drv allowed dec s]
  have hW : OwnInClass (fun o c x w => (ownDrv o c x w).sha realKDF) (pageOutBudget b)
      (pageOutMaskWrap2 walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
        rngCap (aCap A_avail) ioOk ioNext (drv.project realKDF) 0 (availState s0)) :=
    pageOutMaskWrap2_inClass walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
      rngCap (aCap A_avail) ioOk ioNext (fun o c x w => (ownDrv o c x w).sha realKDF) b _ 0 (availState s0) hC
  have hU : OwnInClass ownTriv (pageOutBudget b)
      (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
        (fun o c x w => (ownDrv o c x w).sha realKDF) ()
        (pageOutMaskWrap2 walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
          rngCap (aCap A_avail) ioOk ioNext (drv.project realKDF) 0 (availState s0))) :=
    untag_inClass _ _ _ ownTriv (pageOutBudget b) () _ hW
  have hI : CtxCampBounded (pageOutBudget b).work (pageOutBudget b).submissions (pageOutBudget b).calls
      (inlineFree (fun _ _ => ()) ownTriv
        (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
          (fun o c x w => (ownDrv o c x w).sha realKDF) ()
          (pageOutMaskWrap2 walletPostProg7Map cs (fixedFallback cs.length hn) allowed dec
            rngCap (aCap A_avail) ioOk ioNext (drv.project realKDF) 0 (availState s0))) () 0) :=
    ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv _ (pageOutBudget b).work
      (pageOutBudget b).submissions (pageOutBudget b).calls () 0 hU
  exact AspisRR.RustGame.campBounded_toModel (Witness := ManySpend.Witness F) (pubOf d0) adm _
    (pageOutBudget b).work (pageOutBudget b).submissions (pageOutBudget b).calls hI

section AbstractTheftStep5

attribute [local irreducible] postChallengeTheftProbe5 theftPkPlanProbeQAlg5

theorem abstract_theft_pk_chronological_witness_bound_b5 {I W UA ViewAux Aux : Type} {D n : Nat}
    [Nonempty (Fin D)]
    (hn : 0 < n)
    (Phi : Law I)
    (m : I → Nat) (hm : ∀ i, 0 < m i)
    (rows : ∀ i, Fin (m i) → Row Compile.maskPivot F E)
    (fb : ∀ i, Fin (m i))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : ∀ i, Multi.ScheduleSide (rows i) (fb i) (fixedEntry (m i) (hm i)) mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Pub → List Bytes)
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (dom : Finset Bytes) (outside : Bytes → State)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (rows i)))
    (wallet : Law PC50)
    (avail : Nat → Fin 16 → Bool) (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA) (u0 : UA)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool)
    (drv : List TypedPublic → Aux → OwnDriver W EntryContext Unit)
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      Driver.Script Bytes State (Reply WireI))
    (tagFn : State → Nat) (pubOfFn : EntryContext → Pub) (admFn : EntryContext → Bool)
    (p : I → ScriptK)
    (NU nNotes QA kSub Q_ext : Nat)
    (key : I → Fin NU → Key) (notes : I → List (Key × Key))
    (hNotesCap : ∀ i ∈ Phi.weights.map Prod.fst, (notes i).length ≤ nNotes)
    (aux : I → Aux)
    (view : Fin NU → I → ViewAux)
    (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan)
    (xs : I → List TypedPublic)
    (cover : ∀ i j, (rowDraw (MultiTable.protocols (rows i) j)).Covered D)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst, Function.Injective (fun j => (rows i j).publicInput))
    (hAvail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j x k, k < 8 → (rows i j).ready x k = avail k)
    (hCalls : ∀ i ∈ Phi.weights.map Prod.fst, CallsBelow n (forget realKDF (p i)))
    (hCampB : ∀ i ∈ Phi.weights.map Prod.fst, ∃ qB, CampBounded qB kSub n (forget realKDF (p i)))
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
    (hOuter : ∀ u, KeyUniformIndep Phi (fun i => key i u) (fun i => (view u i, aux i)))
    (hROM : ∀ u,
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
        (fun z => key z.1 u)
        (fun z => ((view u z.1, aux z.1), z.2))
        (theftPkPlanProbeQAlg5
          (fun a => saltsOf a.1.1)
          (fun a pk => planOf a.1.1 pk)
          (fun a pl pk nfs => postChallengeTheftProbe5 hn pl pk nfs a.2.2 eg tg g4
            (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
            avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
            rngCap aC ioOk ioNext u0
            (fun xs' => drv xs' a.1.2) (fun xs' => ownDrv xs' a.1.2)
            tagFn pubOfFn admFn dec parse interp hok coins kSub)
          (QA + 101 * kSub)))
    (hCR :
      let common := bind (uniformLaw (↥dom → State)) (fun H =>
        push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
      Bounded.CollisionBound (Law.sigmaD Phi (fun _ => common)).mass
        nullifierPair 2 Q_ext (theftCollisionAllowance NU nNotes kSub)
        (fun z =>
          let RP := MultiRpl.provider (rows z.1) (fb z.1) (fixedEntry (m z.1) (hm z.1)) (side z.1)
            initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
          let Env := modelEnvT (F := F) (MultiTable.Seed (rows z.1)) dec parse
          let v := restoreView (MultiTable.protocols (rows z.1)) dom n { rest z.1 with outside := outside }
            z.2.1 (projectROMCoins (⟨m z.1, MultiTable.protocols (rows z.1)⟩ : ProtSig) (cover z.1) z.2.2)
          theftCollisionQueries (ManySpend.RplPrem.toInput parse)
            dec interp hok coins kSub
            ((List.finRange NU).map (key z.1), notes z.1)
            (witnessPacket RP Env x0 (p z.1) v ()))) :
    let L := fun i => MultiRpl.lawInd (MultiTable.protocols (rows i)) dom n (rest i) wallet
    let RP := fun i => MultiRpl.provider (rows i) (fb i) (fixedEntry (m i) (hm i)) (side i)
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
    let Env := fun i => modelEnvT (F := F) (MultiTable.Seed (rows i)) dec parse
    (Law.sigmaD Phi L).mass (fun z =>
      HonestNoteWitnessWin5Step ((List.finRange NU).map (key z.1), notes z.1)
        (candidatesNoOwn5Step (RP z.1) (extFast (ManySpend.RplPrem.toInput parse) dec interp hok coins)
          (simJournal (RP z.1) (Env z.1) () (forget realKDF (p z.1)) z.2))) ≤
      (epsB4 NU (QA + 101 * kSub) + epsP2Coll (Q_ext + theftCollisionAllowance NU nNotes kSub)) +
      (Law.sigmaD Phi L).mass (fun z =>
        campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
          { z.2 with oracle := fixedOutside dom outside z.2.oracle }) := by
  intro L RP Env
  let common := bind (uniformLaw (↥dom → State)) (fun H =>
    push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
  let J := Law.sigmaD Phi L
  let packet := fun i (d : Draw Unit Bytes State (MultiTable.Seed (rows i))) =>
    witnessPacket (RP i) (Env i) x0 (p i) (wview { d with oracle := fixedOutside dom outside d.oracle }) ()
  let replay := fun i (c : (↥dom → State) × ROMCoins D n) =>
    let v := restoreView (MultiTable.protocols (rows i)) dom n { rest i with outside := outside }
      c.1 (projectROMCoins (⟨m i, MultiTable.protocols (rows i)⟩ : ProtSig) (cover i) c.2)
    witnessPacket (RP i) (Env i) x0 (p i) v ()
  let W := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    HonestNoteWitnessWin5Step ((List.finRange NU).map (key z.1), notes z.1)
      (candidatesNoOwn5Step (RP z.1) (extFast (ManySpend.RplPrem.toInput parse) dec interp hok coins)
        (simJournal (RP z.1) (Env z.1) () (forget realKDF (p z.1)) z.2))
  let W' := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    theftPacketWin5 (RP z.1).base (ManySpend.RplPrem.toInput parse) dec interp hok coins
      ((List.finRange NU).map (key z.1), notes z.1) (packet z.1 z.2)
  let escape := fun z : Σ i, Draw Unit Bytes State (MultiTable.Seed (rows i)) =>
    campaignEscapes (RP z.1) (Env z.1) () (forget realKDF (p z.1)) dom
      { z.2 with oracle := fixedOutside dom outside z.2.oracle }
  have hPointwise : ∀ z, W z → W' z ∨ escape z := fun z hW => by
    have hf : z.2.family = () := Subsingleton.elim _ _
    have hr := simJournal_theftWin5_sha_or_packetWin (RP z.1) (Env z.1) x0 (p z.1)
      (ManySpend.RplPrem.toInput parse) dec interp hok coins
      ((List.finRange NU).map (key z.1), notes z.1)
      z.2 dom (fixedOutside dom outside z.2.oracle) (fixedOutside_agree dom outside z.2.oracle) hW
    simpa only [W', escape, packet, hf] using hr
  have hSHA : J.mass W ≤ J.mass W' + J.mass escape :=
    (AspisRR.RealComposition.mass_mono J W (fun z => W' z ∨ escape z) hPointwise).trans
      (AspisRR.RealComposition.mass_or_le J W' escape)
  let A : QAlg ((ViewAux × Aux) × ((↥dom → State) × ROMCoins D n)) :=
    theftPkPlanProbeQAlg5
      (fun a => saltsOf a.1.1)
      (fun a pk => planOf a.1.1 pk)
      (fun a pl pk nfs => postChallengeTheftProbe5 hn pl pk nfs a.2.2 eg tg g4
        (fun q => if h : q ∈ dom then a.2.1 ⟨q, h⟩ else outside q)
        avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
        rngCap aC ioOk ioNext u0
        (fun xs' => drv xs' a.1.2) (fun xs' => ownDrv xs' a.1.2)
        tagFn pubOfFn admFn dec parse interp hok coins kSub)
      (QA + 101 * kSub)
  have hBound : J.mass W' ≤ epsB4 NU (QA + 101 * kSub) + epsP2Coll (Q_ext + theftCollisionAllowance NU nNotes kSub) := by
    apply common_theft_packet_bound_dep_b5 (fun i => (RP i).base) (ManySpend.RplPrem.toInput parse)
      dec interp hok coins Phi L common packet replay
      (fun i hi test => by
        have hLaw := fixedOutside_common_hLaw (rows i) (fb i) (fixedEntry (m i) (hm i))
          (payloadSerializer compactProofVecOfPublication)
          (cover i) (side i) initial simInitial cost charges exposed (hdistinct i hi) dec parse x0
          (p i) dom n (hCalls i hi) (rest i) outside wallet test
        dsimp only [L, common, packet, replay, RP, Env]
        unfold projectROMCoins
        exact hLaw)
      NU nNotes kSub (QA + 101 * kSub) Q_ext key notes hNotesCap
      (fun _ => ViewAux × Aux) (fun u i => (view u i, aux i)) (fun _ => A)
      ?_ ?_ hOuter (fun _ => theftPkPlanProbeQAlg5_count _ _ _ (QA + 101 * kSub)) hROM hCR
    · intro z hz
      have hi := (joint_support Phi (fun _ => common) z hz).1
      obtain ⟨qB, hB⟩ := hCampB z.1 hi
      let v := restoreView (MultiTable.protocols (rows z.1)) dom n { rest z.1 with outside := outside }
        z.2.1 (projectROMCoins (⟨m z.1, MultiTable.protocols (rows z.1)⟩ : ProtSig) (cover z.1) z.2.2)
      let d_v : Draw Unit Bytes State (MultiTable.Seed (rows z.1)) :=
        ⟨(), v.oracle, v.simSamplerCoins, v.simCodeCoins, v.simSamplerCoins, v.simCodeCoins, v.ownCoins⟩
      exact witnessPacket_countAccepted5_le (RP z.1) (Env z.1) x0 (p z.1) qB kSub n hB v () d_v rfl rfl
    · intro u z hz
      have hi := (joint_support Phi (fun _ => common) z hz).1
      let pl := planOf (view u z.1) (R0P.ownerKey (key z.1 u))
      have hCore := observeTheft5_hOut_core hn (hm z.1) (rows z.1) (fb z.1) pl (aux z.1) (key z.1 u)
        dom outside z.2 (xs z.1) (hx u z.1 hi) eg tg g4 (hTag u z.1 hi) (cover z.1) (hAdmit u z.1 hi)
        (hdistinct z.1 hi) (rest z.1) avail (payloadSerializer compactProofVecOfPublication)
        (hAvail z.1 hi) (side z.1) x0 initial simInitial cost charges exposed
        rngCap aC ioOk ioNext u0 drv ownDrv tagFn pubOfFn admFn (p z.1)
        (hDriver u z.1 hi) (hCalls z.1 hi) dec parse interp hok coins QA kSub (hWithin z.1 hi)
      have hOutEq : ((A.toAlg.output (key z.1 u) ((view u z.1, aux z.1), z.2)).1) =
          (run realKDF (capQueries none (QA + 101 * kSub)
            (postChallengeTheftProbe5 hn pl (R0P.ownerKey (key z.1 u))
              (pl.salts.map (R0P.nullifierHash (key z.1 u))) z.2.2 eg tg g4
              (fun q => if h : q ∈ dom then z.2.1 ⟨q, h⟩ else outside q)
              avail (payloadSerializer compactProofVecOfPublication) x0 initial simInitial
              rngCap aC ioOk ioNext u0
              (fun xs' => drv xs' (aux z.1)) (fun xs' => ownDrv xs' (aux z.1))
              tagFn pubOfFn admFn dec parse interp hok coins kSub))).getD 0 := by
        unfold A theftPkPlanProbeQAlg5 QAlg.toAlg AspisE2E.WitnessHardnessN1.KeyRecoveryAlg.output
        dsimp only
        rw [run_map, hSalts u z.1 hi]
      exact hOutEq.trans hCore
  exact hSHA.trans (add_le_add hBound (le_refl _))

end AbstractTheftStep5

attribute [local irreducible] observeTheftCollisionStrategy5

theorem observe_theft_pk_abstract_step_b5 {I S UA W ViewAux Aux : Type} {NU : Nat}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key)
    (extra : I → List (Key × Key))
    (nNotes : Nat)
    (hNotesCap : ∀ i ∈ Phi.weights.map Prod.fst,
      (protectedInputsStep (sched i) (extra i)).length ≤ nNotes)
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
    (QA Q_ext : Nat)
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
        (observeTheftPkProbeQAlg5 Phi sched saltsOf planOf availState ioOk ioNext s0 A_avail rngCap
          initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA))
    (hCR : Bounded.CollisionBound
      (Law.sigmaD Phi (fun _ => observeCommonLaw Phi sched dom b s)).mass
      nullifierPair 2 Q_ext (theftCollisionAllowance NU nNotes b.submissions)
      (observeTheftCollisionStrategy5 Phi sched hnonempty key extra aux availState ioOk ioNext s0
        contents_exact htz A_avail rngCap initial simInitial cost charges exposed
        D d0 x0 interp hok rest ownDrv drv b dom outside
        hdistinct hreturned hwt het hmu hnu s c')) :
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
      HonestNoteWitnessWin5Step ((List.finRange NU).map (key z.1.1), protectedInputsStep (sched z.1.1) (extra z.1.1))
        (candidatesNoOwn5Step (RP z.1) (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
          (simJournal (RP z.1) (Env z.1) () (forget realKDF (p z.1)) z.2))) ≤
      (epsB4 NU (QA + 101 * b.submissions) + epsP2Coll (Q_ext + theftCollisionAllowance NU nNotes b.submissions)) +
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
      Bounded.CollisionBound
        (Law.sigmaD (restrictLaw Phi) (fun _ => observeCommonLaw Phi sched dom b s)).mass
        nullifierPair 2 Q_ext (theftCollisionAllowance NU nNotes b.submissions)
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
          theftCollisionQueries (ManySpend.RplPrem.toInput rustParser)
            D interp hok c' b.submissions
            ((List.finRange NU).map (key z.1.1), protectedInputsStep (sched z.1.1) (extra z.1.1))
            (witnessPacket RP Env x0 p v ())) := by
    unfold Bounded.CollisionBound
    have hr := restrictLaw_sigmaD_mass Phi (fun _ => observeCommonLaw Phi sched dom b s)
      (fun z => Bounded.wins nullifierPair 2 (theftCollisionAllowance NU nNotes b.submissions)
        (observeTheftCollisionStrategy5 Phi sched hnonempty key extra aux availState ioOk ioNext s0
          contents_exact htz A_avail rngCap initial simInitial cost charges exposed
          D d0 x0 interp hok rest ownDrv drv b dom outside
          hdistinct hreturned hwt het hmu hnu s c' z))
    refine le_trans (le_of_eq ?_) (hr.le.trans hCR)
    congr 1
    funext z
    apply congrArg (Bounded.wins nullifierPair 2 (theftCollisionAllowance NU nNotes b.submissions))
    simp only [observeTheftCollisionStrategy5, dite_eq_left z.1.2]
    exact theftCollisionQueries_v_heq (compiledRows (sched z.1.1))
      (fixedFallback (sched z.1.1).length (hnonempty z.1.1))
      (fixedEntry (sched z.1.1).length (hnonempty z.1.1)) (sideTag (side0 z.1) s)
      initial simInitial cost charges exposed D x0 interp hok c' b.submissions
      ((List.finRange NU).map (key z.1.1), protectedInputsStep (sched z.1.1) (extra z.1.1))
      (observeExplicitAt (sched z.1.1) (hnonempty z.1.1) availState ioOk ioNext s0 A_avail rngCap d0
        (ownDrv (publicSchedule (sched z.1.1)) (aux z.1.1)) (drv (publicSchedule (sched z.1.1)) (aux z.1.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched z.1.1))
          (fixedEntry (sched z.1.1).length (hnonempty z.1.1))) r)
        (fun _ _ => Classical.propDecidable _) s)
      (protSigOfCompiled (sched z.1.1)).2 rfl dom (rest z.1.1) (rest z.1.1) HEq.rfl outside z.2.1
      (campaignDemand_covers_compiled Phi sched z.1.1 z.1.2)
      (campaignDemand_covers Phi (fun k => protSigOfCompiled (sched k)) z.1.1 z.1.2) z.2.2
      _ HEq.rfl
  exact abstract_theft_pk_chronological_witness_bound_b5 (D := D_cov) (n := b.calls)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1)
    (restrictLaw Phi)
    (fun x => (sched x.1).length) (fun x => hnonempty x.1)
    (fun x => compiledRows (sched x.1))
    (fun x => fixedFallback (sched x.1).length (hnonempty x.1))
    (fun x => sideTag (side0 x) s)
    initial simInitial cost charges exposed
    D rustParser x0 interp hok c'
    dom outside (fun x => rest x.1) wallet_s A_avail rngCap (aCap A_avail) ioOk ioNext (availState s0)
    realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    drv ownDrv (fun y => (tag s y).val) (pubOf d0) adm
    (fun x => observeExplicitAt (sched x.1) (hnonempty x.1) availState ioOk ioNext s0 A_avail rngCap d0
      (ownDrv (publicSchedule (sched x.1)) (aux x.1)) (drv (publicSchedule (sched x.1)) (aux x.1))
      (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
        (fixedEntry (sched x.1).length (hnonempty x.1))) r)
      (fun _ _ => Classical.propDecidable _) s)
    NU nNotes QA b.submissions Q_ext
    (fun x => key x.1) (fun x => protectedInputsStep (sched x.1) (extra x.1))
    (fun x _ => hNotesCap x.1 x.2)
    (fun x => aux x.1)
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
    (fun x _ => ⟨(pageOutBudget b).work,
      observeExplicitAt_campBounded5 (sched x.1) (hnonempty x.1) availState ioOk ioNext s0
        A_avail rngCap d0 (ownDrv (publicSchedule (sched x.1)) (aux x.1))
        (drv (publicSchedule (sched x.1)) (aux x.1))
        (fun _ r => Allowed (schedulePolicy (compiledRows (sched x.1))
          (fixedEntry (sched x.1).length (hnonempty x.1))) r)
        (fun _ _ => Classical.propDecidable _) s b (hC x.1 x.2)⟩)
    (fun u x _ => by rw [hPlanOf u x.1 x.2, hSaltsOf u x.1 x.2]; rfl)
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
        (hreturned x.1 x.2) (hRowKey x.1 x.2) (hguards x.1 x.2)).trans rfl)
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
    (fun u => restrictLaw_keyUniformIndep Phi (fun i => key i u) (fun i => (view u i, aux i)) (hOuter u))
    (fun u => restrictLaw_kdfRandomOracle Phi (observeCommonLaw Phi sched dom b s)
      (fun i => key i u) (fun i => (view u i, aux i))
      (observeTheftPkProbeQAlg5 Phi sched saltsOf planOf availState ioOk ioNext s0 A_avail rngCap
        initial simInitial D d0 x0 interp hok ownDrv drv b hc1 dom outside s c' QA) (hROM u))
    hCR_sub

#print axioms common_theft_packet_bound_dep_b5
#print axioms abstract_theft_pk_chronological_witness_bound_b5
#print axioms observe_theft_pk_abstract_step_b5

end AspisE2E.TheoremB5
