import AspisRRPageOut3Final7
import F2MorningPageOutModel
import F2NightRosterTrace
import F2WitnessIdeal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open CompPoly AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.ComposeArithmetic22P (canonicalRep22)
open PTOP.ComposeSeparation36sP (nativeLabelHash36s)
open PTOP.ComposeFactor33P (guarded33)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.BlitzLevelBridge
open AspisRR.Table AspisRR.TableB4
open AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRAvgDom (AvgDominates ind_nonneg ind_true ind_false)
open AspisRRPageOut
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRRPageOut3Call (Fwallet walletPostReply fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (ksbridge_level_callerFreshLive_with_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisRRPageOut3Final7 (walletExplicitError7 walletPostProg7Map)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2Fac (typed)
open AspisE2E.F2Night (traceInputKey traceInputSalt compileReturn32_trace_nullifier typed_parse_nullifier)
open AspisE2E.F2Morning (table_fresh_bound_sharedTranscript)
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzB2d AspisRR.BlitzB3fix AspisRR.BlitzAll4 AspisRR.BlitzGlue
open AspisRR.RoundKS14 (decision separatedNode)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode
private abbrev RplWire := ManySpend2.AspisPublication.Publication

def protectedInputs (cs : List CompiledPayment) (extra : List (Key × Key)) : List (Key × Key) :=
  cs.map (fun c => (traceInputKey c.compiled, traceInputSalt c.compiled)) ++ extra

def HonestNoteTheftContractFor {Publication Request Q A Ctx : Type}
    (pubStmt : Publication → AspisRR.Public)
    (keys : List Key × List (Key × Key))
    (L : List (HonestCall.Entry AspisRR.Public Request Publication Q A Ctx)) : Prop :=
  ∃ (k : Nat) (pub : Publication) (s : AspisRREnv.RealStatementTy),
    (HonestCall.visible L)[k]? = some (HonestCall.Seen.verdict pub true) ∧
    AspisRREnv.realSourceParser.parse (pubStmt pub) = some s ∧
    s ∉ honestBook AspisRREnv.realSourceParser L ∧
    ((∃ u ∈ honestBook AspisRREnv.realSourceParser L, s.nullifier = u.nullifier) ∨
     (∃ key ∈ keys.1, ∃ salt : Key, (key, salt) ∈ keys.2 ∧ s.nullifier = R0P.nullifierHash key salt))

def HonestNoteTheftVisibleFor {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets AspisRR.Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (keys : List Key × List (Key × Key))
    (vis : List (HonestCall.Seen AspisRR.Public Request Publication Q A Ctx)) : Prop :=
  ∃ (k : Nat) (pub : Publication) (s : AspisRREnv.RealStatementTy),
    vis[k]? = some (HonestCall.Seen.verdict pub true) ∧
    AspisRREnv.realSourceParser.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P AspisRREnv.realSourceParser vis ∧
    ∃ key ∈ keys.1, ∃ salt : Key, (key, salt) ∈ keys.2 ∧ s.nullifier = R0P.nullifierHash key salt

def candidatesNoOwn4 {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample W' : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (J : List (HonestCall.Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    List (Public × W') :=
  (List.range (entries J).length).filterMap fun pos =>
    match (entries J)[pos]? with
    | some (HonestCall.Entry.event (HonestCall.Event.submitted _ pub true)) =>
      (extract (cTbl J (pos + 1)) pub).map fun w => (RP.base.publicationStatement pub, w)
    | _ => none

theorem mem_candidatesNoOwn4 {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample W' : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (J : List (HonestCall.Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (x : Public) (w : W') :
    (x, w) ∈ candidatesNoOwn4 RP extract J ↔
      ∃ pos j pub, (entries J)[pos]? = some (HonestCall.Entry.event (HonestCall.Event.submitted j pub true)) ∧
        extract (cTbl J (pos + 1)) pub = some w ∧ x = RP.base.publicationStatement pub := by
  unfold candidatesNoOwn4
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨pos, -, h⟩
    split at h
    next j pub hL =>
      cases hx : extract (cTbl J (pos + 1)) pub with
      | none => rw [hx] at h; cases h
      | some w' =>
        rw [hx] at h
        change some (RP.base.publicationStatement pub, w') = some (x, w) at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨pos, j, pub, hL, hx, rfl⟩
    next => cases h
  · rintro ⟨pos, j, pub, hL, hx, rfl⟩
    refine ⟨pos, (List.getElem?_eq_some_iff.mp hL).1, ?_⟩
    simp only [hL, hx]
    rfl

def HonestNoteWitnessWin4 (keys : List Key × List (Key × Key)) (cands : List (AspisRR.Public × SpendRelation.Wspend)) : Prop :=
  ∃ (x : AspisRR.Public) (w : SpendRelation.Wspend) (s : AspisRREnv.RealStatementTy),
    (x, w) ∈ cands ∧
    AspisRREnv.realSourceParser.parse x = some s ∧
    AspisRR.RealKSBridge.RelS x w ∧
    (∃ k ∈ keys.1,
      (∃ salt : Key, (k, salt) ∈ keys.2 ∧ s.nullifier = R0P.nullifierHash k salt) ∨
      R0P.ownerKey w.sk = R0P.ownerKey k)

section NoOwnBookLocal
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore
  Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

private theorem no_ownReply_embed_external_b4 {R : Type} (origin : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
      ∀ x pub, HonestCall.Entry.event (HonestCall.Event.ownReply x (some pub)) ∉
        entries ((embed (external RP.base origin p st ss)).runFrom H s).journal := by
  induction p with
  | done r => intro _ _ _ _ _ h; cases h
  | ask q next ih =>
    intro st ss s x pub h
    simp only [external, embed, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append] at h
    rcases List.mem_cons.mp h with hhead | htail
    · cases hhead
    · exact ih _ _ _ _ x pub htail

private theorem no_ownReply_plift_b4 {R : Type} (origin : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) :
    ∀ (s : OracleState Q A),
      ∀ x pub, HonestCall.Entry.event (HonestCall.Event.ownReply x (some pub)) ∉
        entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
          (Ctx := Ctx) origin p).runFrom H s).journal := by
  induction p with
  | done r => intro _ _ _ h; cases h
  | ask q next ih =>
    intro s x pub h
    simp only [plift, HonestCall.lift, embed, runFrom_read_eq, entries_inl, entries_append,
      entries_hitList, List.nil_append] at h
    rcases List.mem_cons.mp h with hhead | htail
    · cases hhead
    · exact ih _ _ x pub (by simpa only [plift] using htail)

private theorem no_ownReply_simPhaseCall_b4 (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (ss : SimStore) (sc cc : Seed) (H : Q → A) (s : OracleState Q A) :
    ∀ x' pub, HonestCall.Entry.event (HonestCall.Event.ownReply x' (some pub)) ∉
      entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal := by
  intro x' pub hmem
  simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
    entries_map_inr, List.append_nil] at hmem
  rcases List.mem_cons.mp hmem with hhead | hrest
  · cases hhead
  · rcases List.mem_append.mp hrest with h1m | hrest2
    · exact no_ownReply_plift_b4 (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc) H s x' pub h1m
    · rcases List.mem_cons.mp hrest2 with hhead2 | h2m
      · cases hhead2
      · exact no_ownReply_plift_b4 (.simulator i .code) _ H _ x' pub h2m

private theorem noOwn_pscheduled_no_ownReply_some_b4
    (hNoOwn : ∀ c x w seed, E.ownProve c x w seed = HonestCall.Program.done none)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      ∀ x pub, HonestCall.Entry.event (HonestCall.Event.ownReply x (some pub)) ∉
        entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom
          d.oracle s).journal := by
  induction C with
  | stop b => intro _ _ _ _ _ _ _ _ _ h; simp [pscheduled, PTrace.runFrom] at h
  | ask q next ih =>
    intro c st ss i j o s x pub h
    simp only [pscheduled, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append] at h
    rcases List.mem_cons.mp h with hhead | htail
    · cases hhead
    · exact ih _ _ _ _ _ _ _ _ x pub htail
  | call r deliver next ih =>
    intro c st ss i j o s x pub h
    simp only [pscheduled, PTrace.runFrom, runFrom_bind, entries_inl, entries_append] at h
    rcases List.mem_append.mp h with h1 | h2
    · unfold pcheckedCall at h1
      dsimp only at h1
      by_cases hallow : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true
      · rw [if_pos hallow] at h1
        simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, List.append_nil] at h1
        rcases List.mem_cons.mp h1 with ha | hb
        · cases ha
        · rcases List.mem_cons.mp hb with hc | hd
          · cases hc
          · exact no_ownReply_simPhaseCall_b4 RP i c r _ ss _ _ d.oracle s x pub hd
      · rw [if_neg hallow] at h1
        simp only [PTrace.runFrom, entries_inl] at h1
        rcases List.mem_cons.mp h1 with ha | hb
        · cases ha
        · rcases List.mem_cons.mp hb with hc | hd
          · cases hc
          · cases hd
    · rcases List.mem_cons.mp h2 with hhead | htail
      · cases hhead
      · exact ih _ _ _ _ _ _ _ _ x pub htail
  | prove x0 w next ih =>
    intro c st ss i j o s x pub h
    dsimp only [pscheduled] at h
    by_cases hrel : @decide (RP.base.relation x0 w) (RP.base.relationDecidable x0 w) = true
    · rw [if_pos hrel, hNoOwn] at h
      simp only [external, embed, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        List.nil_append] at h
      rcases List.mem_cons.mp h with hhead | htail
      · cases hhead
      · exact ih _ _ _ _ _ _ _ _ x pub htail
    · rw [if_neg hrel] at h
      simp only [external, embed, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        List.nil_append] at h
      rcases List.mem_cons.mp h with hhead | htail
      · cases hhead
      · exact ih _ _ _ _ _ _ _ _ x pub htail
  | submit code next ih =>
    intro c st ss i j o s x pub h
    simp only [pscheduled, PTrace.runFrom, runFrom_bind, entries_inl, entries_append] at h
    rcases List.mem_append.mp h with h1 | hrest
    · exact no_ownReply_embed_external_b4 RP .requester code d.oracle st ss s x pub h1
    · rcases List.mem_append.mp hrest with h2 | hrest2
      · exact no_ownReply_embed_external_b4 RP (.verifier j) _ d.oracle _ _ _ x pub h2
      · rcases List.mem_cons.mp hrest2 with h3 | htail
        · cases h3
        · exact ih _ _ _ _ _ _ _ _ x pub htail
  | advance proposed next ih =>
    intro c st ss i j o s x pub h
    simp only [pscheduled, PTrace.runFrom, entries_inl] at h
    rcases List.mem_cons.mp h with hhead | htail
    · cases hhead
    · exact ih _ _ _ _ _ _ _ x pub htail

private theorem ownBook_eq_nil_of_noOwn_b4
    (hNoOwn : ∀ c x w seed, E.ownProve c x w seed = HonestCall.Program.done none)
    (V : PublicParser Public Statement Nullifier)
    (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (pos : Nat) :
    ownBook RP.base V ((entries (simJournal RP E ctx C d)).take pos) = [] := by
  have hNo : ∀ x pub, HonestCall.Entry.event (HonestCall.Event.ownReply x (some pub)) ∉
      (entries (simJournal RP E ctx C d)).take pos := fun x pub hm =>
    noOwn_pscheduled_no_ownReply_some_b4 RP E hNoOwn d C ctx RP.base.initial RP.base.simInitial
      0 0 0 OracleState.empty x pub (List.mem_of_mem_take hm)
  generalize (entries (simJournal RP E ctx C d)).take pos = L at hNo ⊢
  unfold ownBook
  induction L with
  | nil => rfl
  | cons e rest ih =>
    have hrest : ∀ x pub, HonestCall.Entry.event (HonestCall.Event.ownReply x (some pub)) ∉ rest :=
      fun x pub hm => hNo x pub (List.mem_cons_of_mem e hm)
    cases e with
    | read _ _ _ => exact ih hrest
    | event ev =>
      cases ev with
      | ownReply x rep =>
        cases rep with
        | none => exact ih hrest
        | some pub => exact False.elim (hNo x pub (List.mem_cons_self ..))
      | request _ _ _ => exact ih hrest
      | checked _ _ _ => exact ih hrest
      | samplerStarts _ => exact ih hrest
      | codeStarts _ => exact ih hrest
      | replyReturned _ _ _ => exact ih hrest
      | submitted _ _ _ => exact ih hrest
      | contextChanged _ => exact ih hrest

end NoOwnBookLocal

theorem logsMatch_honestNoteTheftContract_iff {Publication Request Q A Ctx : Type}
    (pubStmt : Publication → AspisRR.Public)
    (keys : List Key × List (Key × Key))
    {L1 L2 : List (HonestCall.Entry AspisRR.Public Request Publication Q A Ctx)}
    (h : AspisRRPage.LogsMatch L1 L2) :
    HonestNoteTheftContractFor pubStmt keys L1 ↔ HonestNoteTheftContractFor pubStmt keys L2 := by
  have hbook : honestBook AspisRREnv.realSourceParser L1 = honestBook AspisRREnv.realSourceParser L2 := by
    unfold honestBook
    rw [h.1]
  constructor
  · rintro ⟨k, pub, s, hk, hp, hnot, hmatch⟩
    have hmem2 : HonestCall.Seen.verdict pub true ∈ HonestCall.visible L2 :=
      (h.2 pub).mp (List.mem_of_getElem? hk)
    obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.mp hmem2
    exact ⟨k2, pub, s, hk2, hp, hbook ▸ hnot, hbook ▸ hmatch⟩
  · rintro ⟨k, pub, s, hk, hp, hnot, hmatch⟩
    have hmem1 : HonestCall.Seen.verdict pub true ∈ HonestCall.visible L1 :=
      (h.2 pub).mpr (List.mem_of_getElem? hk)
    obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.mp hmem1
    exact ⟨k1, pub, s, hk1, hp, hbook.symm ▸ hnot, hbook.symm ▸ hmatch⟩

theorem honestNoteTheftContractFor_iff_acceptedPubStmts {Publication Request Q A Ctx : Type}
    (pubStmt : Publication → AspisRR.Public)
    (keys : List Key × List (Key × Key))
    (L : List (HonestCall.Entry AspisRR.Public Request Publication Q A Ctx)) :
    HonestNoteTheftContractFor pubStmt keys L ↔
      ∃ x ∈ acceptedPubStmts pubStmt L, ∃ s : AspisRREnv.RealStatementTy,
        AspisRREnv.realSourceParser.parse x = some s ∧
        s ∉ honestBook AspisRREnv.realSourceParser L ∧
        ((∃ u ∈ honestBook AspisRREnv.realSourceParser L, s.nullifier = u.nullifier) ∨
         (∃ key ∈ keys.1, ∃ salt : Key, (key, salt) ∈ keys.2 ∧ s.nullifier = R0P.nullifierHash key salt)) := by
  constructor
  · rintro ⟨k, pub, s, hvis, hparse, hnot, hmatch⟩
    have hmem : HonestCall.Seen.verdict pub true ∈ HonestCall.visible L := List.mem_of_getElem? hvis
    rw [HonestCall.visible, List.mem_filterMap] at hmem
    rcases hmem with ⟨e, he, hvisE⟩
    cases e with
    | read origin q a => cases origin <;> simp [HonestCall.visibleEntry] at hvisE
    | event ev =>
      cases ev with
      | submitted j pub' b =>
        simp only [HonestCall.visibleEntry, Option.some.injEq, HonestCall.Seen.verdict.injEq] at hvisE
        rcases hvisE with ⟨rfl, rfl⟩
        exact ⟨pubStmt pub', List.mem_filterMap.mpr ⟨.event (.submitted j pub' true), he, rfl⟩,
          s, hparse, hnot, hmatch⟩
      | request _ _ _ => simp [HonestCall.visibleEntry] at hvisE
      | checked _ _ _ => simp [HonestCall.visibleEntry] at hvisE
      | samplerStarts _ => simp [HonestCall.visibleEntry] at hvisE
      | codeStarts _ => simp [HonestCall.visibleEntry] at hvisE
      | replyReturned _ _ d => cases d <;> simp [HonestCall.visibleEntry] at hvisE
      | ownReply _ _ => simp [HonestCall.visibleEntry] at hvisE
      | contextChanged _ => simp [HonestCall.visibleEntry] at hvisE
  · rintro ⟨x, hx, s, hparse, hnot, hmatch⟩
    rw [acceptedPubStmts, List.mem_filterMap] at hx
    rcases hx with ⟨e, he, hfx⟩
    cases e with
    | read _ _ _ => simp at hfx
    | event ev =>
      cases ev with
      | submitted j pub b =>
        cases b
        · simp at hfx
        · simp only [Option.some.injEq] at hfx
          subst hfx
          have hmem : HonestCall.Seen.verdict pub true ∈ HonestCall.visible L :=
            List.mem_filterMap.mpr ⟨.event (.submitted j pub true), he, rfl⟩
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
          exact ⟨k, pub, s, hk, hparse, hnot, hmatch⟩
      | request _ _ _ => simp at hfx
      | checked _ _ _ => simp at hfx
      | samplerStarts _ => simp at hfx
      | codeStarts _ => simp at hfx
      | replyReturned _ _ _ => simp at hfx
      | ownReply _ _ => simp at hfx
      | contextChanged _ => simp at hfx

theorem fnGame_honestNoteTheft_iff_ctxRealLog_untag {W Sub : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (tagFn : State → Nat) (pubOf : Sub → WireI)
    (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (htag : ∀ i < b.calls, TaggedCoins tagFn (d.samplerCoins i).realCoins) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    HonestNoteTheftContractFor wireIStatement keys
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun s : MultiTable.Seed rows => s.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) pubOf verdict own initial.nonces () A d) ↔
    HonestNoteTheftContractFor RP.base.publicationStatement keys
      (ctxRealLog RP.base (fun _ _ => ()) (fun s => (pubOf s).1) verdict ()
        (untagCtx tagFn (inlineFree (fun _ _ => ()) own A () 0)) d) := by
  intro RP
  have hproj := fnGame_ctxGame_projections rows fallback entry side initial simInitial
    cost charges serialize exposed tagFn (fun _ _ => ()) pubOf verdict own d A () initial 0 0 0
    b.work b.submissions b.calls hA (fun t _ ht => htag t (by omega))
  dsimp only at hproj
  rw [honestNoteTheftContractFor_iff_acceptedPubStmts, honestNoteTheftContractFor_iff_acceptedPubStmts]
  have hInitEq : RP.base.initial = initial := rfl
  have hbook : honestBook AspisRREnv.realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun s : MultiTable.Seed rows => s.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) pubOf verdict own initial.nonces () A d) =
      honestBook AspisRREnv.realSourceParser
      (ctxRealLog RP.base (fun _ _ => ()) (fun s => (pubOf s).1) verdict ()
        (untagCtx tagFn (inlineFree (fun _ _ => ()) own A () 0)) d) := by
    unfold honestBook fnLog fnExecution ctxRealLog ctxExecution
    rw [hInitEq]
    exact congrArg (List.filterMap AspisRREnv.realSourceParser.parse) hproj.1
  have hacc : acceptedPubStmts wireIStatement
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun s : MultiTable.Seed rows => s.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) pubOf verdict own initial.nonces () A d) =
      acceptedPubStmts RP.base.publicationStatement
      (ctxRealLog RP.base (fun _ _ => ()) (fun s => (pubOf s).1) verdict ()
        (untagCtx tagFn (inlineFree (fun _ _ => ()) own A () 0)) d) := by
    unfold fnLog fnExecution ctxRealLog ctxExecution
    rw [hInitEq]
    exact hproj.2
  rw [hbook, hacc]

theorem honestNoteTheft_ctx_imp_model_or_disagreeSym
    {Secrets Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
    {Rel : Store → Store → Prop}
    (P : Provider Secrets AspisRR.Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hInert : ObserveInert P Rel)
    (E : Environment AspisRR.Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool) (verdict : (Q → A) → Sub → Bool)
    (keys : List Key × List (Key × Key)) (ctx : Ctx)
    (C : CtxCampaign AspisRR.Public Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (h : HonestNoteTheftContractFor P.publicationStatement keys (ctxRealLog P E.contextStep pubOf verdict ctx C d)) :
    HonestNoteTheftContractFor P.publicationStatement keys
      ((HonestCall.game P E .real d (toModel (Witness := Witness) pubOf adm C) ctx P.initial P.simInitial 0 0 0).run d.oracle).2 ∨
    DisagreeSymAt P E pubOf adm verdict d C ctx P.initial 0 := by
  rcases coupling_core_sym P hInert E pubOf adm verdict d C ctx P.initial P.initial P.simInitial 0 0 0
      (hInert.refl P.initial) with hDis | hCoup
  · exact Or.inr hDis
  · left
    obtain ⟨k, pub, s, hk, hp, hnot, hmatch⟩ := h
    have hbook : honestBook AspisRREnv.realSourceParser (ctxRealLog P E.contextStep pubOf verdict ctx C d) =
        honestBook AspisRREnv.realSourceParser
          ((HonestCall.game P E .real d (toModel (Witness := Witness) pubOf adm C) ctx P.initial P.simInitial 0 0 0).run d.oracle).2 := by
      unfold honestBook ctxRealLog ctxExecution
      rw [hCoup.1]
    exact ⟨k, pub, s, hCoup.2.2 k pub hk, hp, hbook ▸ hnot, hbook ▸ hmatch⟩

def PureModelTheftBad {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) : Prop :=
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  HonestNoteTheftContractFor wireIStatement keys
    (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      (Fmodel rows fallback entry serialize)
      (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d) ∨
  fnModelPoleHit rows fallback entry serialize D d0 own d A' initial.nonces 0 0 ∨
  BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
    (fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0, ()) ∨
  CircleStepHit (fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0)

private theorem memoEval_consistent_b4 {α : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) :
    ∀ qa ∈ (eval H p).1, qa.2 = H qa.1 := by
  induction p with
  | done _ => intro _ h; cases h
  | ask q next ih =>
    intro qa hqa
    rcases List.mem_cons.mp hqa with rfl | htail
    · rfl
    · exact ih (H q) qa htail

private theorem progRun_consistent_b4 {α : Type} (H : Bytes → State)
    (p : HonestCall.Program Bytes State α) :
    ∀ qa ∈ (progRun H p).2, qa.2 = H qa.1 := by
  induction p with
  | done _ => intro _ h; cases h
  | ask q next ih =>
    intro qa hqa
    rcases List.mem_cons.mp hqa with rfl | htail
    · rfl
    · exact ih (H q) qa htail

private theorem fnGame_allSlots_rust_diverge_core_b4 {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hBox : ClaimsBoxOK)
    (hearly : ∀ j : Fin m, (rows j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin m) (ch : PublicChallenges7),
      (rows j).protocol.traceGuard ch = true →
      (rows j).protocol.guard4 ch = true →
      (ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
        (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
        (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
        (rows j).protocol.queryPoint (rows j).protocol.foldPoint (rows j).protocol.earlyGuard
        (rows j).protocol.traceGuard (rows j).protocol.guard4 (rows j).aw (rows j).ae
        (rows j).witness (rows j).publicInput (rows j).wallet.history).publicCheck ch = true)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (N : Nat)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    ∀ (st : NonceStore) (i j o : Nat) (pre : List (Bytes × State)),
      (∀ qa ∈ pre, qa.2 = d.oracle qa.1) →
      (pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d C st i o).length ≤ N →
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d C () st i j o).run d.oracle ≠
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d C () st i j o).run d.oracle →
      fnModelPoleHit rows fallback entry serialize D d0 own d C st i o = true ∨
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
        (pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d C st i o, ()) ∨
      CircleStepHit (pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d C st i o) := by
  intro RP
  induction C with
  | stop b => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | ask qry next ih =>
    intro st i j o pre hcons hlen hne
    have hne' : (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d (next (d.oracle qry)) () st i j o).run d.oracle ≠
        (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d (next (d.oracle qry)) () st i j o).run d.oracle := by
      intro heq; apply hne; simp only [fnGame, HonestCall.Trace.run, heq]
    have hcons' : ∀ qa ∈ pre ++ [(qry, d.oracle qry)], qa.2 = d.oracle qa.1 := by
      intro qa hqa
      rcases List.mem_append.mp hqa with h1 | h2
      · exact hcons qa h1
      · simp only [List.mem_singleton] at h2; subst h2; rfl
    have happ : pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d (.ask qry next) st i o =
        (pre ++ [(qry, d.oracle qry)]) ++
          fnModelReadPairs rows fallback entry serialize D d0 own d (next (d.oracle qry)) st i o := by
      simp [fnModelReadPairs, List.append_assoc]
    rw [happ] at hlen ⊢
    exact ih (d.oracle qry) st i j o (pre ++ [(qry, d.oracle qry)]) hcons' hlen hne'
  | call r deliver next ih =>
    intro st i j o pre hcons hlen hne
    by_cases hallow : Allowed (Multi.schedulePolicy rows entry) r
    · have hdec1 : @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true :=
        decide_eq_true hallow
      have hdec2 : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true :=
        @decide_eq_true _ (RP.base.allowedDecidable () r) hallow
      rcases FmodelAllSlots_eq_or_poleTrace rows fallback entry distinct serialize hearly hsuff
          r hallow d.oracle (d.samplerCoins i).realCoins st
          (rows (Multi.lookup rows fallback r.publicInput)).wallet.history with hFeq | hpole
      · have hne' :
            (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (FmodelAllSlots rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              (next (if deliver then some (Fmodel rows fallback entry serialize r d.oracle
                (d.samplerCoins i).realCoins st).1 else none))
              () (Fmodel rows fallback entry serialize r d.oracle (d.samplerCoins i).realCoins st).2
              (i + 1) j o).run d.oracle ≠
            (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d
              (next (if deliver then some (Fmodel rows fallback entry serialize r d.oracle
                (d.samplerCoins i).realCoins st).1 else none))
              () (Fmodel rows fallback entry serialize r d.oracle (d.samplerCoins i).realCoins st).2
              (i + 1) j o).run d.oracle := by
          intro heq; apply hne
          dsimp only [fnGame]
          rw [if_pos hdec2, if_pos hdec2]
          dsimp only [HonestCall.Trace.run]
          rw [hFeq, heq]
        let callReads := (eval d.oracle
          (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
            (d.samplerCoins i).realCoins) st)).1
        have hcons' : ∀ qa ∈ pre ++ callReads, qa.2 = d.oracle qa.1 := by
          intro qa hqa
          rcases List.mem_append.mp hqa with h1 | h2
          · exact hcons qa h1
          · exact memoEval_consistent_b4 d.oracle _ qa h2
        have happ : pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d
              (.call r deliver next) st i o =
            (pre ++ callReads) ++ fnModelReadPairs rows fallback entry serialize D d0 own d
              (next (if deliver then some (Fmodel rows fallback entry serialize r d.oracle
                (d.samplerCoins i).realCoins st).1 else none))
              (Fmodel rows fallback entry serialize r d.oracle (d.samplerCoins i).realCoins st).2
              (i + 1) o := by
          dsimp only [fnModelReadPairs]
          rw [if_pos hdec1, List.append_assoc]
          rfl
        rw [happ] at hlen ⊢
        rcases ih _ _ (i + 1) j o (pre ++ callReads) hcons' hlen hne' with hp | hrest
        · left
          dsimp only [fnModelPoleHit]
          rw [if_pos hdec1]
          have hp' : fnModelPoleHit rows fallback entry serialize D d0 own d
              (next (if deliver then some (ManySpend.AttProvider.nativeReply serialize r.publicInput
                (d.samplerCoins i).realCoins
                (eval d.oracle
                  (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                    (d.samplerCoins i).realCoins) st)).2) else none))
              (eval d.oracle
                (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                  (d.samplerCoins i).realCoins) st)).2.store (i + 1) o = true := hp
          rw [hp', Bool.or_true]
        · exact Or.inr hrest
      · left
        dsimp only [fnModelPoleHit]
        rw [if_pos hdec1]
        have hp' : hasAllSlotsPoleTrace
            (Multi.scheduleFamily rows entry r.note).pre
            (Multi.scheduleFamily rows entry r.note).index
            (Multi.scheduleFamily rows entry r.note).variant
            (canonicalRep22 (rows (Multi.lookup rows fallback r.publicInput)).protocol.base
              (rows (Multi.lookup rows fallback r.publicInput)).protocol.words
              (rows (Multi.lookup rows fallback r.publicInput)).protocol.tower)
            (eval (nativeLabelHash36s d.oracle)
              (guarded33 (withCoins50 (fmodelInput rows fallback entry r)
                (d.samplerCoins i).realCoins) st)) = true := hpole
        rw [hp', Bool.true_or]
    · have hdec1 : ¬ @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true := by
        simp [hallow]
      have hdec2 : ¬ @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true := by
        intro hd; exact hallow (@of_decide_eq_true _ (RP.base.allowedDecidable () r) hd)
      have hne' :
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (FmodelAllSlots rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            (next (if deliver then some none else none)) () st (i + 1) j o).run d.oracle ≠
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d
            (next (if deliver then some none else none)) () st (i + 1) j o).run d.oracle := by
        intro heq; apply hne
        dsimp only [fnGame]
        rw [if_neg hdec2, if_neg hdec2]
        dsimp only [HonestCall.Trace.run]
        rw [heq]
      dsimp only [fnModelReadPairs, fnModelPoleHit] at hlen ⊢
      simp only [hdec1, ↓reduceIte] at hlen ⊢
      exact ih _ st (i + 1) j o pre hcons hlen hne'
  | prove x w next ih =>
    intro st i j o pre hcons hlen hne
    have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := WireI) (Ctx := Unit) (.ownProver o) d.oracle (own o () x w)
    have hne' :
        (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
          (next (progRun d.oracle (own o () x w)).1) () st i j (o + 1)).run d.oracle ≠
        (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d
          (next (progRun d.oracle (own o () x w)).1) () st i j (o + 1)).run d.oracle := by
      intro heq; apply hne
      dsimp only [fnGame]
      rw [trace_bind_run, trace_bind_run]
      dsimp only
      rw [hl.1, hl.2]
      dsimp only [HonestCall.Trace.run]
      rw [heq]
    have hcons' : ∀ qa ∈ pre ++ (progRun d.oracle (own o () x w)).2, qa.2 = d.oracle qa.1 := by
      intro qa hqa
      rcases List.mem_append.mp hqa with h1 | h2
      · exact hcons qa h1
      · exact progRun_consistent_b4 d.oracle (own o () x w) qa h2
    have happ : pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d (.prove x w next) st i o =
        (pre ++ (progRun d.oracle (own o () x w)).2) ++
          fnModelReadPairs rows fallback entry serialize D d0 own d
            (next (progRun d.oracle (own o () x w)).1) st i (o + 1) := by
      simp [fnModelReadPairs, List.append_assoc]
    rw [happ] at hlen ⊢
    exact ih _ st i j (o + 1) (pre ++ (progRun d.oracle (own o () x w)).2) hcons' hlen hne'
  | submit code next ih =>
    intro st i j o pre hcons hlen hne
    let zc := progRun d.oracle code
    let zv := progRun d.oracle (verifyI D (rustInput d0 zc.1))
    let rest := fnModelReadPairs rows fallback entry serialize D d0 own d (next (zv.1 && adm zc.1)) st i o
    have happ : pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d (.submit code next) st i o =
        ((pre ++ zc.2) ++ zv.2) ++ rest := by
      simp only [fnModelReadPairs, zc, zv, rest, List.append_assoc]
    by_cases hvEq : rustVerdict d.oracle zc.1 = modelVerdict D d0 d.oracle zc.1
    · have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) .requester d.oracle code
      have hne' :
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (FmodelAllSlots rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            (next (zv.1 && adm zc.1)) () st i (j + 1) o).run d.oracle ≠
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fmodel rows fallback entry serialize)
            (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d
            (next (zv.1 && adm zc.1)) () st i (j + 1) o).run d.oracle := by
        intro heq; apply hne
        dsimp only [fnGame]
        rw [trace_bind_run, trace_bind_run]
        dsimp only
        rw [hl.1, hl.2]
        dsimp only [HonestCall.Trace.run]
        change (let z2 := (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (FmodelAllSlots rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              (next (rustVerdict d.oracle zc.1)) () st i (j + 1) o).run d.oracle;
              (z2.1, _ ++ .event (.submitted j (pubOfIdx d0 zc.1) (rustVerdict d.oracle zc.1)) :: z2.2)) =
            (let z2 := (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d
              (next (modelVerdict D d0 d.oracle zc.1)) () st i (j + 1) o).run d.oracle;
              (z2.1, _ ++ .event (.submitted j (pubOfIdx d0 zc.1) (modelVerdict D d0 d.oracle zc.1)) :: z2.2))
        rw [hvEq]
        exact congrArg (fun z => (z.1, _ ++ _ :: z.2)) heq
      have hcons' : ∀ qa ∈ (pre ++ zc.2) ++ zv.2, qa.2 = d.oracle qa.1 := by
        intro qa hqa
        rcases List.mem_append.mp hqa with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hcons qa h1
          · exact progRun_consistent_b4 d.oracle code qa h2
        · exact progRun_consistent_b4 d.oracle (verifyI D (rustInput d0 zc.1)) qa h3
      rw [happ] at hlen ⊢
      exact ih _ st i (j + 1) o ((pre ++ zc.2) ++ zv.2) hcons' hlen hne'
    · right
      have hadm : adm zc.1 = true := by
        cases ha : adm zc.1 with
        | true => rfl
        | false =>
          have hrf : rustVerdict d.oracle zc.1 = false := by
            cases hr : rustVerdict d.oracle zc.1 with
            | false => rfl
            | true =>
              have := rustVerdict_true_adm ContractReserve zc.1 d.oracle hr
              rw [ha] at this; exact absurd this (by decide)
          have hmf : modelVerdict D d0 d.oracle zc.1 = false := by simp [modelVerdict, ha]
          exact absurd (hrf.trans hmf.symm) hvEq
      have hne_ver : rustVerdict d.oracle zc.1 ≠ zv.1 := by
        intro heq; apply hvEq; simp [modelVerdict, hadm, zv, heq]
      have hcons_pc : ∀ qa ∈ pre ++ zc.2, qa.2 = d.oracle qa.1 := by
        intro qa hqa
        rcases List.mem_append.mp hqa with h1 | h2
        · exact hcons qa h1
        · exact progRun_consistent_b4 d.oracle code qa h2
      rcases rust_model_disagreement_single D d0 ContractAny ContractReserve hBox zc.1 d.oracle
          (pre ++ zc.2) (pre ++ zc.2).length hcons_pc le_rfl hadm hne_ver with hcoll | ⟨_, hcoinc⟩
      · left
        rw [happ] at hlen ⊢
        exact coll_append_right_of_length_le ((pre ++ zc.2) ++ zv.2) rest hlen hcoll
      · have hcons_all : ∀ qa ∈ pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d
            (.submit code next) st i o, qa.2 = d.oracle qa.1 := by
          intro qa hqa
          rcases List.mem_append.mp hqa with h1 | h2
          · exact hcons qa h1
          · exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
              (.submit code next) st i o qa h2
        have hsub : ∀ qa ∈ zv.2,
            qa ∈ pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d
              (.submit code next) st i o := by
          intro qa hqa
          rw [happ]
          exact List.mem_append_left rest (List.mem_append_right (pre ++ zc.2) hqa)
        exact circlePointsCoincide_cover_len D d0 zc.1 d.oracle
          (pre ++ fnModelReadPairs rows fallback entry serialize D d0 own d (.submit code next) st i o)
          N hcons_all hlen hsub hcoinc
  | advance _ next ih =>
    intro st i j o pre hcons hlen hne
    have hne' :
        (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d next () st i j o).run d.oracle ≠
        (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d next () st i j o).run d.oracle := by
      intro heq; apply hne; simp only [fnGame, HonestCall.Trace.run, heq]
    exact ih st i j o pre hcons hlen hne'

theorem fnLog_allSlots_rust_honestNoteTheft_imp_pureModelTheftBad {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hBox : ClaimsBoxOK)
    (hearly : ∀ j : Fin m, (rows j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin m) (ch : PublicChallenges7),
      (rows j).protocol.traceGuard ch = true →
      (rows j).protocol.guard4 ch = true →
      (ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
        (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
        (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
        (rows j).protocol.queryPoint (rows j).protocol.foldPoint (rows j).protocol.earlyGuard
        (rows j).protocol.traceGuard (rows j).protocol.guard4 (rows j).aw (rows j).ae
        (rows j).witness (rows j).publicInput (rows j).wallet.history).publicCheck ch = true)
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (hTheft : HonestNoteTheftContractFor wireIStatement keys
      (fnLog (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.publicOf
        (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowed
        (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A' d)) :
    PureModelTheftBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own keys b A' d := by
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  by_cases hrun :
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d A' () initial.nonces 0 0 0).run d.oracle =
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d A' () initial.nonces 0 0 0).run d.oracle
  · left
    have hlog :
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (FmodelAllSlots rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A' d =
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d :=
      congrArg Prod.snd hrun
    rw [← hlog]
    exact hTheft
  · right
    have hlen : ([] ++ fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0).length ≤
        realNtot b := by
      simpa only [List.nil_append, realNtot] using
        fnModelReadPairs_length_le rows fallback entry serialize D d0 own d A'
          b.work b.submissions b.calls initial.nonces 0 0 hA'
    have hdiv := fnGame_allSlots_rust_diverge_core_b4 rows fallback entry distinct side initial simInitial
      cost charges serialize exposed D d0 own ContractAny
      ContractReserve hBox hearly hsuff d (realNtot b) A' initial.nonces 0 0 0 []
      (fun _ h => (List.not_mem_nil h).elim) hlen hrun
    simpa only [List.nil_append] using hdiv

private theorem not_honestNoteTheftContract_fnLog_of_false {W Seed Store : Type}
    (publicOf : Unit → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → PC50)
    (F : ManySpend.Request → (Bytes → State) → PC50 → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (hfalse : ∀ H c, verdict H c = false)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (initial : Store) (keys : List Key × List (Key × Key))
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State Seed) :
    ¬ HonestNoteTheftContractFor wireIStatement keys
        (fnLog publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own initial () C d) := by
  have hno : ∀ (C0 : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : Store) (i j o : Nat) (pub : WireI),
      (.verdict pub true) ∉ visible
        ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
          C0 () st i j o).run d.oracle).2 := by
    intro C0
    induction C0 with
    | stop _ => intro _ _ _ _ _ h; exact List.not_mem_nil h
    | ask qry next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih (d.oracle qry) st i j o pub h2
    | call r deliver next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      by_cases hallow : allowed () r
      · have hdec : @decide (allowed () r) (allowedDec () r) = true :=
          @decide_eq_true _ (allowedDec () r) hallow
        rw [if_pos hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ _ (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ _ (i + 1) j o pub h3
      · have hdec : ¬ @decide (allowed () r) (allowedDec () r) = true := by
          intro hd; exact hallow (@of_decide_eq_true _ (allowedDec () r) hd)
        rw [if_neg hdec] at h
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry] at h
        cases deliver <;> simp only [List.mem_cons] at h
        · rcases h with h1 | h2
          · cases h1
          · exact ih _ st (i + 1) j o pub h2
        · rcases h with h1 | h2 | h3
          · cases h1
          · cases h2
          · exact ih _ st (i + 1) j o pub h3
    | prove x w next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) (.ownProver o) d.oracle (own o () x w)
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i j (o + 1) pub h2b
    | submit code next ih =>
      intro st i j o pub h
      dsimp only [fnGame] at h
      rw [trace_bind_run] at h
      have hl := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) .requester d.oracle code
      dsimp only [HonestCall.Trace.run] at h
      rw [hl.1, hl.2, hfalse] at h
      unfold visible at h
      rw [List.filterMap_append] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨e, he, hv⟩
        rcases List.mem_map.mp he with ⟨qa, _, rfl⟩
        simp [visibleEntry] at hv
      · simp only [List.filterMap_cons, visibleEntry, List.mem_cons] at h2
        rcases h2 with h2a | h2b
        · cases h2a
        · exact ih _ st i (j + 1) o pub h2b
    | advance _ next ih =>
      intro st i j o pub h
      simp only [fnGame, HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact ih st i j o pub h2
  rintro ⟨k, pub, s, hk, _, _, _⟩
  exact hno C initial 0 0 0 pub (List.mem_iff_getElem?.mpr ⟨k, hk⟩)

private theorem pageout2_pmtb_imp_union {W : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu mu_s : PC50 → ℚ} {nu nu_s : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (side_s : Multi.ScheduleSide rows fallback entry mu_s nu_s 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (tagFn : State → Nat)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (hPMBd : PureModelTheftBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own keys b A' d)
    (htag : ∀ i < b.calls, TaggedCoins tagFn (d.samplerCoins i).realCoins) :
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    HonestNoteTheftContractFor RP_s.base.publicationStatement keys (realLog RP_s Env () Cmod_s d) ∨
    (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
      (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
     CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
    ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
        Env Cmod_s kF d := by
  intro RP_s Env A_s Cctx_s Cmod_s
  have hInert := multiTable_observeInert rows fallback entry side_s initial simInitial
    cost charges serialize exposed
  have hCctxEq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn_local (fun _ _ => ()) ownTriv _ () 0
  have hbr := fnModel_reads_and_pole_tagged rows fallback entry side_s initial simInitial
    cost charges serialize exposed D d0 own tagFn d A'
    initial.nonces initial simInitial 0 0 0 0 b.work b.submissions b.calls OracleState.empty
    rfl rfl hA' (by intro t ht; simpa only [Nat.zero_add] using htag t ht)
  rcases hPMBd with hTheftM | hPoleM | hCollM | hCircM
  · left
    have hCtx : HonestNoteTheftContractFor RP_s.base.publicationStatement keys
        (ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) (modelVerdict D d0) () Cctx_s d) := by
      rw [hCctxEq]
      exact (fnGame_honestNoteTheft_iff_ctxRealLog_untag rows fallback entry side_s initial simInitial
        cost charges serialize exposed tagFn (pubOfIdx d0) (modelVerdict D d0) own
        keys b A' hA' d htag).mp hTheftM
    rcases honestNoteTheft_ctx_imp_model_or_disagreeSym RP_s.base hInert Env
        (pubOf d0) adm (modelVerdict D d0) keys () Cctx_s d hCtx with hM | hD
    · exact hM
    · exact absurd hD (not_disagreeSym_modelVerdict rows fallback entry side_s initial simInitial
        cost charges serialize exposed D d0 Cctx_s d)
  · right; right
    rcases hbr.2 hPoleM with ⟨kSel, _, hklt, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
    refine ⟨⟨kSel, by omega⟩, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
    dsimp only [Cmod_s]; rw [hCctxEq]; exact hsel
  · right; left; left
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCollM
  · right; left; right
    have hreq : fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0 =
        logReads (realLog RP_s Env () Cmod_s d) := by
      dsimp only [Cmod_s, realLog]; rw [hCctxEq]; exact hbr.1
    rw [← hreq]; exact hCircM

theorem honestNoteTheft_imp_visible_for
    {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets AspisRR.Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (keys : List Key × List (Key × Key))
    (L : List (HonestCall.Entry AspisRR.Public Request Publication Q A Ctx))
    (hAl : DeliveredAligned P AspisRREnv.realSourceParser L)
    (hHon : ∀ u ∈ honestBook AspisRREnv.realSourceParser L,
      ∃ k ∈ keys.1, ∃ salt : Key, (k, salt) ∈ keys.2 ∧ u.nullifier = R0P.nullifierHash k salt)
    (h : HonestNoteTheftContractFor P.publicationStatement keys L) :
    HonestNoteTheftVisibleFor P keys (HonestCall.visible L) := by
  obtain ⟨k, pub, s, hk, hparse, hnotHon, hmatch⟩ := h
  refine ⟨k, pub, s, hk, hparse, fun hdel => hnotHon (hAl s hdel), ?_⟩
  rcases hmatch with ⟨u, hu, hnf⟩ | ⟨key, hkey, salt, hsalt, hnf⟩
  · obtain ⟨key, hkey, salt, hsalt, hks⟩ := hHon u hu
    exact ⟨key, hkey, salt, hsalt, hnf.trans hks⟩
  · exact ⟨key, hkey, salt, hsalt, hnf⟩

private theorem no_checked_lift_b4 {Public Request Publication Q A Ctx R' : Type}
    (orig : Origin) (p : HonestCall.Program Q A R') (H : Q → A) :
    ∀ y ∈ honestStatements ((HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) orig p).run H).2, False := by
  induction p with
  | done _ => intro _ h; cases h
  | ask q f ih =>
    intro y hy
    simp only [HonestCall.lift, HonestCall.Trace.run, honestStatements, List.filterMap_cons] at hy
    exact ih (H q) y hy

private theorem no_checked_external_b4 {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R' : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (orig : Origin) (p : HonestCall.Program Q A R') (H : Q → A) :
    ∀ (st : Store) (ss : SimStore) (y : Public),
      y ∈ honestStatements ((external P orig p st ss).run H).2 → False := by
  induction p with
  | done _ => intro _ _ _ h; cases h
  | ask q f ih =>
    intro st ss y hy
    simp only [external, HonestCall.Trace.run, honestStatements, List.filterMap_cons] at hy
    exact ih (H q) _ _ y hy

private theorem no_checked_phaseCall_b4 {Public Request Publication Q A Ctx Store Seed Sample : Type}
    (ph : Phases Public Request Publication Q A Ctx Store Seed Sample)
    (origS origC : Origin) (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (st : Store) (sc cc : Seed) (H : Q → A) :
    ∀ y ∈ honestStatements ((phaseCall ph origS origC i c r x st sc cc).run H).2, False := by
  intro y hy
  simp only [phaseCall, HonestCall.Trace.run, trace_bind_run, honestStatements,
    List.filterMap_cons, List.filterMap_append, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact no_checked_lift_b4 origS _ H y h1
  · exact no_checked_lift_b4 origC _ H y h2

theorem realLog_honestBook_nullifiers_in_keys {NU : Nat}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (ownerOf : Fin schedule.length → Fin NU)
    (keys : Fin NU → Key) (extra : List (Key × Key))
    (hreturned : ∀ j : Fin schedule.length,
      I3.CompileReturn32 (schedule[j.val]'j.isLt).payment (schedule[j.val]'j.isLt).compiled)
    (hRowKey : ∀ j : Fin schedule.length, traceInputKey (schedule[j.val]'j.isLt).compiled = keys (ownerOf j))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (E : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit (MultiTable.Seed (compiledRows schedule)))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed (compiledRows schedule))) :
    let RPL := MultiRpl.provider (compiledRows schedule) fallback entry side initial simInitial cost charges serialize exposed
    ∀ u ∈ honestBook AspisRREnv.realSourceParser (realLog RPL E () C d),
      ∃ k ∈ (List.finRange NU).map keys, ∃ salt : Key, (k, salt) ∈ protectedInputs schedule extra ∧ u.nullifier = R0P.nullifierHash k salt := by
  intro RPL
  have hAll : ∀ (C0 : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
      (st ss : WalletStore) (i j o : Nat),
      ∀ x ∈ honestStatements ((HonestCall.game RPL.base E .real d C0 () st ss i j o).run d.oracle).2,
        ∃ idx : Fin schedule.length, x = (compiledRows schedule idx).publicInput := by
    intro C0
    induction C0 with
    | stop _ => intro _ _ _ _ _ _ h; cases h
    | ask qry next ih =>
      intro st ss i j o x hx
      simp only [HonestCall.game, HonestCall.Trace.run, honestStatements, List.filterMap_cons] at hx
      exact ih (d.oracle qry) _ _ i j o x hx
    | call r deliver next ih =>
      intro st ss i j o x hx
      dsimp only [HonestCall.game] at hx
      rw [trace_bind_run] at hx
      unfold honestStatements at hx
      rw [List.filterMap_append] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · unfold checkedCall at h1
        dsimp only at h1
        by_cases hallow : @decide (RPL.base.allowed () r) (RPL.base.allowedDecidable () r) = true
        · rw [if_pos hallow] at h1
          have hAl : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r :=
            of_decide_eq_true hallow
          simp only [HonestCall.Trace.run, trace_bind_run, List.filterMap_cons, List.filterMap_append,
            List.mem_cons, List.mem_append] at h1
          rcases h1 with rfl | hrest
          · exact ⟨entry r.note, hAl.2⟩
          · rcases hrest with ha | hb
            · exact False.elim (no_checked_phaseCall_b4 _ _ _ _ _ _ _ _ _ _ d.oracle x ha)
            · simp [HonestCall.Trace.run] at hb
        · rw [if_neg hallow] at h1
          simp [HonestCall.Trace.run] at h1
      · simp only [HonestCall.Trace.run, List.filterMap_cons] at h2
        exact ih _ _ _ (i + 1) j o x h2
    | prove x0 w next ih =>
      intro st ss i j o x hx
      dsimp only [HonestCall.game] at hx
      rw [trace_bind_run] at hx
      unfold honestStatements at hx
      rw [List.filterMap_append] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact False.elim (no_checked_external_b4 RPL.base _ _ d.oracle st ss x h1)
      · simp only [HonestCall.Trace.run, List.filterMap_cons] at h2
        exact ih _ _ _ i j (o + 1) x h2
    | submit code next ih =>
      intro st ss i j o x hx
      dsimp only [HonestCall.game] at hx
      rw [trace_bind_run] at hx
      unfold honestStatements at hx
      rw [List.filterMap_append] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact False.elim (no_checked_external_b4 RPL.base _ _ d.oracle st ss x h1)
      · rw [trace_bind_run, List.filterMap_append] at h2
        rcases List.mem_append.mp h2 with h2a | h2b
        · exact False.elim (no_checked_external_b4 RPL.base _ _ d.oracle _ _ x h2a)
        · simp only [HonestCall.Trace.run, List.filterMap_cons] at h2b
          exact ih _ _ _ i (j + 1) o x h2b
    | advance _ next ih =>
      intro st ss i j o x hx
      simp only [HonestCall.game, HonestCall.Trace.run, honestStatements, List.filterMap_cons] at hx
      exact ih st ss i j o x hx
  intro u hu
  rw [honestBook, List.mem_filterMap] at hu
  obtain ⟨x, hx, hparse⟩ := hu
  obtain ⟨idx, rfl⟩ := hAll C RPL.base.initial RPL.base.simInitial 0 0 0 x hx
  have hnf : u.nullifier = R0P.nullifierHash (traceInputKey (schedule[idx.val]'idx.isLt).compiled)
      (traceInputSalt (schedule[idx.val]'idx.isLt).compiled) :=
    typed_parse_nullifier _ _ u
      (compileReturn32_trace_nullifier _ _ (hreturned idx)) hparse
  refine ⟨keys (ownerOf idx), List.mem_map.mpr ⟨ownerOf idx, List.mem_finRange _, rfl⟩,
    traceInputSalt (schedule[idx.val]'idx.isLt).compiled, ?_, ?_⟩
  · rw [← hRowKey idx]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem idx.isLt))
  · rw [← hRowKey idx]
    exact hnf

theorem honest_note_theft_split_avg
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
    (hNoOwn : ∀ c x w seed, E.ownProve c x w seed = HonestCall.Program.done none)
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
    (keys : List Key × List (Key × Key)) (ctx : Ctx)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) :
    let J := simJournal RP E ctx C d
    AspisRRAvgDom.ind (HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (entries J))) ≤
      mean (fun c' : Coins' =>
        AspisRRAvgDom.ind (HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J))) +
      AspisRRAvgDom.ind (∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) J) +
      δ := by
  intro J
  have hmean_nn : 0 ≤ mean (fun c' : Coins' =>
      AspisRRAvgDom.ind (HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J))) := by
    rw [← cmean_eq_mean]
    calc (0 : ℚ) = cmean (fun _ : Coins' => (0 : ℚ)) := (cmean_const 0).symm
      _ ≤ _ := cmean_mono (fun _ => ind_nonneg _)
  by_cases hv : HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (entries J))
  · rw [ind_true hv]
    obtain ⟨k, pub, s, hk, hparse, hfresh, key, hkey, salt, hsalt, hnf⟩ := hv
    obtain ⟨pos, x, hx, hvx, _⟩ := filterMap_getElem?_inv visibleEntry (entries J) k _ hk
    obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
    have hownNil : ownBook RP.base AspisRREnv.realSourceParser ((entries J).take pos) = [] :=
      ownBook_eq_nil_of_noOwn_b4 RP E hNoOwn AspisRREnv.realSourceParser ctx C d pos
    by_cases hex : ∃ (c : AspisRR.RealKSBridge.Coins) (w : SpendRelation.Wspend),
        extPub toIn D c (cTbl J (pos + 1)) pub = some w ∧ RelS (toIn pub).statement w
    · have havg := hDom (cTbl J (pos + 1)) pub hex
      have hpt : ∀ c' : Coins',
          (1 : ℚ) ≤
            AspisRRAvgDom.ind (HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J)) +
            AspisRRAvgDom.ind (¬ ∃ w' : SpendRelation.Wspend,
              X' c' (cTbl J (pos + 1)) pub = some w' ∧ RelS (toIn pub).statement w') := by
        intro c'
        by_cases hw : ∃ w' : SpendRelation.Wspend,
            X' c' (cTbl J (pos + 1)) pub = some w' ∧ RelS (toIn pub).statement w'
        · obtain ⟨w', hw', hr'⟩ := hw
          have hwin : HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J) := by
            refine ⟨RP.base.publicationStatement pub, w', s, ?_, hparse, ?_, key, hkey, Or.inl ⟨salt, hsalt, hnf⟩⟩
            · exact (mem_candidatesNoOwn4 RP (X' c') J _ _).mpr ⟨pos, j, pub, hx, hw', rfl⟩
            · rw [hstmt pub]; exact hr'
          rw [ind_true hwin, ind_false (fun hne => hne ⟨w', hw', hr'⟩)]
          norm_num
        · have := ind_nonneg (HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J))
          rw [ind_true hw]
          linarith
      have h1 : (1 : ℚ) ≤
          mean (fun c' : Coins' => AspisRRAvgDom.ind (HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') J))) +
          mean (fun c' : Coins' => AspisRRAvgDom.ind (¬ ∃ w' : SpendRelation.Wspend,
            X' c' (cTbl J (pos + 1)) pub = some w' ∧ RelS (toIn pub).statement w')) := by
        rw [← cmean_eq_mean, ← cmean_eq_mean, ← cmean_add]
        calc (1 : ℚ) = cmean (fun _ : Coins' => (1 : ℚ)) := (cmean_const 1).symm
          _ ≤ _ := cmean_mono hpt
      have hfail_nn := ind_nonneg (∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) J)
      linarith
    · have hAllFail : ∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) J := by
        intro c
        refine ⟨pos, j, pub, s, hx, hparse, hfresh, ?_, ?_⟩
        · rw [hownNil]; exact List.not_mem_nil
        · rintro ⟨w, hw, hr⟩
          rw [hstmt pub] at hr
          exact hex ⟨c, w, hw, hr⟩
      rw [ind_true hAllFail]
      linarith
  · rw [ind_false hv]
    have hfail_nn := ind_nonneg (∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) J)
    linarith

theorem honest_note_theft_contract_real_bound_avg
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment AspisRR.Public Witness Publication Bytes State Ctx Seed)
    (hNoOwn : ∀ c x w seed, E.ownProve c x w seed = HonestCall.Program.done none)
    (ctx : Ctx) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
    (keys : List Key × List (Key × Key)) (eps : ℚ)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RP.base AspisRREnv.realSourceParser (realLog RP E ctx C d))
    (hHon : ∀ d ∈ law.weights.map Prod.fst,
      ∀ u ∈ honestBook AspisRREnv.realSourceParser (realLog RP E ctx C d),
        ∃ k ∈ keys.1, ∃ salt : Key, (k, salt) ∈ keys.2 ∧ u.nullifier = R0P.nullifierHash k salt) :
    law.mass (fun d => HonestNoteTheftContractFor RP.base.publicationStatement keys (realLog RP E ctx C d)) ≤
      law.mass (fun d => ∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) (simJournal RP E ctx C d)) +
      eps +
      mean (fun c' : Coins' =>
        law.mass (fun d => HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') (simJournal RP E ctx C d)))) +
      δ := by
  have hT := reference_transport_of_family RP E ctx law C eps hPrivacy
  have hstep1 :
      law.mass (fun d => HonestNoteTheftContractFor RP.base.publicationStatement keys (realLog RP E ctx C d)) ≤
      law.mass (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (realLog RP E ctx C d))) :=
    mass_mono_support law _ _ (fun d hd =>
      honestNoteTheft_imp_visible_for RP.base keys (realLog RP E ctx C d) (hAligned d hd) (hHon d hd))
  have ht := hT (fun z => HonestNoteTheftVisibleFor RP.base keys z.2)
  change law.mass (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (realLog RP E ctx C d))) ≤
    law.mass (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (simLog RP E ctx C d))) + eps at ht
  have hsim :
      law.mass (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (simLog RP E ctx C d))) ≤
      law.mass (fun d => ∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) (simJournal RP E ctx C d)) +
      mean (fun c' : Coins' =>
        law.mass (fun d => HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') (simJournal RP E ctx C d)))) + δ := by
    have hle := AspisRRAvgDom.law_mass_le_avg_add_add law
      (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (entries (simJournal RP E ctx C d))))
      (fun d => ∀ c : AspisRR.RealKSBridge.Coins, FreshFailureC RP AspisRREnv.realSourceParser RelS (extPub toIn D c) (simJournal RP E ctx C d))
      (fun c' d => HonestNoteWitnessWin4 keys (candidatesNoOwn4 RP (X' c') (simJournal RP E ctx C d)))
      δ
      (fun d => honest_note_theft_split_avg RP E hNoOwn toIn D hstmt X' δ hδ hDom keys ctx C d)
    have hsimEq : (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (simLog RP E ctx C d))) =
        (fun d => HonestNoteTheftVisibleFor RP.base keys (HonestCall.visible (entries (simJournal RP E ctx C d)))) := rfl
    rw [hsimEq]
    linarith
  linarith

private theorem vpfC_avg_le_with_pf_b4
    {Coins' : Type} [Fintype Coins']
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (Rel : Pub → AspisR1.SpendRelation.Wspend → Prop)
    (extract : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (hI : OracleResample law olaw)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (K1 cPF : ℚ) (_hcPF : 0 ≤ cPF)
    (hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c => olaw.mass (fun H =>
      CFail RP.base.publicationStatement Rel (extract c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H }))) :
    cmean (fun c => law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      K1 + cPF * law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) := by
  have inner : ∀ z ∈ law.weights, cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })) := by
    intro z hz
    refine le_trans (cmean_mono (fun c => ?_)) (hK z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩))
    apply mass_mono
    intro H hpf
    have h1 := vpfC_cfail RP E V ctx Rel (extract c) C { z.1 with oracle := H } hpf
    rw [coupledOf_oracle] at h1
    exact h1
  have step : ∀ c, law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [cmean_congr step, cmean_wsum (fun c (d : Draw Secrets Bytes State Seed) => olaw.mass (fun H =>
    VPFailC RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have hpf_step : law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := hI _
  rw [hpf_step]
  have hsum_le : (law.weights.map fun z => z.2 * cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H })))).sum ≤
      (law.weights.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum := by
    have hgen : ∀ l : List (Draw Secrets Bytes State Seed × ℚ),
        (∀ z ∈ l, 0 ≤ z.2) →
        (∀ z ∈ l, cmean (fun c => olaw.mass (fun H =>
          VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
          K1 + cPF * olaw.mass (fun H =>
            ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))) →
        (l.map fun z => z.2 * cmean (fun c => olaw.mass (fun H =>
          VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H })))).sum ≤
        (l.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
          ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons z rest ih =>
        intro hnn hle
        simp only [List.map_cons, List.sum_cons]
        have hz := mul_le_mul_of_nonneg_left (hle z (List.mem_cons_self ..)) (hnn z (List.mem_cons_self ..))
        have hrest := ih (fun w hw => hnn w (List.mem_cons_of_mem _ hw)) (fun w hw => hle w (List.mem_cons_of_mem _ hw))
        linarith
    exact hgen law.weights (fun z hz => law.nonnegative z hz) inner
  have hexpand : ∀ l : List (Draw Secrets Bytes State Seed × ℚ),
      (l.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum =
      (l.map Prod.snd).sum * K1 +
      cPF * (l.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons z rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hexpand law.weights, law.normalized, one_mul] at hsum_le
  exact hsum_le

theorem honest_note_theft_table_wallet_7_shared
    {pivot : Fin 10 → Bool} {m : Nat} {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend) (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (keys : List Key × List (Key × Key)) (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hC : InClass (pageOutBudget b) C)
    (hHon : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ u ∈ honestBook AspisRREnv.realSourceParser
          (realLog (MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d),
        ∃ k ∈ keys.1, ∃ salt : Key, (k, salt) ∈ keys.2 ∧ u.nullifier = R0P.nullifierHash k salt)
    (hCallerFreshAll : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerFreshLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + 42 * b.calls))
    (hCallerFreshNoPF : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ H : Bytes → State,
      ¬ ProgrammingFailure (simJournal (MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C { d with oracle := H }) →
      callerFreshLive ∅
        ((mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d)).run (verifyI D) H) ≤
        b.work + 7 * b.calls)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => HonestNoteTheftContractFor RP.base.publicationStatement keys (realLog RP Env () C d)) ≤
      B_pageout2_explicit b 1 (initial.nonces.length + simInitial.nonces.length) 7 +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        lawB.mass (fun d => HonestNoteWitnessWin4 keys (candidatesNoOwn4 RPL (X' c') (simJournal RPL Env () C d)))) +
      δ := by
  let b' := pageOutBudget b
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b'.calls rest wallet
  let lawB := MultiRpl.lawInd P dom b'.calls rest wallet
  let olawB := MultiRpl.oracleLawInd P dom rest
  let slawB := MultiRpl.coinsLawInd P b'.calls rest wallet
  let labelsB := absLabels prm RPL rd
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ∪
    MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcar : tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_left hExtra
  have hcommon : MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hExtra
  have hcover : ∀ j : Fin m,
      let Pj := (rows j).protocol
      ManySpend.Rpl.attemptAddressCarrier pivot Pj.g Pj.base Pj.words Pj.tower Pj.ext Pj.terminal
        Pj.queryPoint Pj.foldPoint ⊆ dom :=
    fun j => attemptAddressCarrier_subset_of_tableFullCarrier prm extra dom hdom j
  have hN : ManySpend.SimFresh.NonceAtom wallet :=
    ManySpend.SimFresh.nonceAtom_walletLaw mu nu side.keys
  have hBundle := table_soundness_premises_bundle (MultiTable.Seed rows) RPL L D parse pad b' dom C hC hcar
  have hver := hBundle.1
  have hVerReads := hBundle.2.2.1
  have hParser := hBundle.2.2.2.2.1
  have hGp := hBundle.2.2.2.2.2.2.2.1
  have hCalls := hBundle.2.2.2.2.2.2.2.2.1
  have hBudget := hBundle.2.2.2.2.2.2.2.2.2
  have hReadsAll := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet Env b'.calls (1111 * b'.submissions) C hCalls hVerReads
  have hCB := inClass_cBounded b' C hC
  have hTransport := familyVisibleTransport_lawInd_unrounded_noOwn_of_superset
    rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C
    distinct b' (le_refl _) 1111
    (modelEnvT_verifyReads (F := F) (MultiTable.Seed rows) D parse)
    (modelEnvT_noOwn (F := F) (MultiTable.Seed rows) D parse)
    dom hcommon
    (cbounded_realBudget RP Env () lawB b' C hCB)
    (cbounded_simBudget RP Env () lawB b' C hCB)
    (fun world d _ => by
      rw [← ManySpend.CampaignBound.prove_count]
      exact cbounded_proveCount_zero RP Env () b' C hCB world d)
  have hEarlier := table_hEarlier rows fallback entry side initial simInitial cost charges
    serialize exposed D parse rest b' extra dom C hw hs hc hC hCalls hdom
  have hSwap := MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet hcover hN b'.calls (le_refl _)
  have hRealAligned := multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
    serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed) Env realSourceParser () lawB C
  have hLive := MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b'.calls C hCalls
  have hI := MultiRpl.inst_hI rows dom b'.calls rest wallet
  have hC_coin := MultiRpl.inst_hC rows dom b'.calls rest wallet b'.calls
  have hStmtOK := MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet hrowsTag
  have hstmt := MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse
  have hK : ∀ d ∈ lawB.weights.map Prod.fst,
      cmean (fun c : AspisRR.RealKSBridge.Coins => olawB.mass (fun H =>
        CFail RPL.base.publicationStatement RelS (extPub (ManySpend.RplPrem.toInput parse) D c)
          ((coupledOf RPL Env () C d).run Env.verify H))) ≤
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        olawB.mass (fun H => ProgrammingFailure (simJournal RPL Env () C { d with oracle := H })) := by
    intro d hd
    have hsub_d : addrs (AspisRR.RoundKS2.camp D dsep
        (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d)))
        b'.submissions [] []) ⊆ dom := by
      obtain ⟨d0, hd0, hs1, hs2, hown⟩ := L.support_covered dom d hd
      have hsub0 : addrs (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d0)))
          b'.submissions [] []) ⊆
          tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C :=
        AspisRR.RealAssembleFinal.sub_carrierOf D pad b'.submissions _ _
          (List.mem_map.mpr ⟨d0, hd0, rfl⟩)
      have hceq : coupledOf RPL Env () C d = coupledOf RPL Env () C d0 :=
        coupledOf_congr RPL Env () C d d0 (Subsingleton.elim _ _) hs1 hs2 hown
      rw [hceq]
      exact Finset.Subset.trans hsub0 hcar
    have holaw_eq : olawB = uniformTableOracleLaw dom rest.outside :=
      MultiRpl.oracleLawInd_eq_uniformTableOracleLaw P rest dom
    have hbd : ∀ H : Bytes → State,
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) callerOrigin ≤ b'.work ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) simSide ≤ 1252 * b'.calls ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b'.submissions ∧
        subEvents (entries (simJournal RPL Env () C { d with oracle := H })) ≤ b'.submissions :=
      fun H => ⟨(hBudget d hd H).1, (hReadsAll d hd H).1, (hReadsAll d hd H).2,
        budget_submissions b' _ (hBudget d hd H)⟩
    have hks := ksbridge_level_callerFreshLive_with_pf RPL Env () D dom rest.outside C d pad
      b'.work (b.work + 7 * b.calls) (35 * b.calls) (1252 * b'.calls) b'.calls (1111 * b'.submissions)
      b'.submissions (ManySpend.RplPrem.toInput parse) hver hsub_d hbd
      (by
        have h42 : b.work + 7 * b.calls + 35 * b.calls = b.work + 42 * b.calls := by omega
        rw [h42]; exact hCallerFreshAll d hd)
      (hCallerFreshNoPF d hd) (hLive d hd)
    have he : RPL.base.publicationStatement = fun p => (ManySpend.RplPrem.toInput parse p).statement := funext hstmt
    rw [holaw_eq]
    simpa only [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) hver,
      ← fail_map, he, extPub, cmean_eq_mean] using hks
  let V := realSourceParser
  let toIn := ManySpend.RplPrem.toInput parse
  let S := 1252 * b'.calls
  let I := 1111 * b'.submissions
  let Nr := b'.work + S + I + b'.submissions * 1111
  let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL Env () C d))) b'.submissions [] []
  let B1 := Klevel (b.work + 7 * b.calls) b'.calls (b'.work + S + I) b'.submissions
  let cPF := ((35 * b.calls : Nat) : ℚ) * capMax
  let error1 := B1 + cPF * lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d))
  let B3 := ManySpend.RplHiddenW.B3w b' S I
  let B4 := ManySpend.Rpl.B4.B4Prime b'.calls Nr 120
  let eps0 := tableEps0Unrounded b'.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b'
  let eps := ManySpend.RplInst.rplEpsRead
  let delta := ManySpend.RplInst.rplDelta0
  let epsSwap := (b'.calls : ℚ) * (((Nr + b'.calls * 10464 : Nat) : ℚ) * eps + delta)
  have hGram := MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed parse b'.calls
  have hNoFail := MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed (fun x => x.tag = 2) b'.calls
  have hCoin := abs_patchAnswersCoinOnly prm RPL rd b'.calls
  have hPred := multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
    serialize exposed parse (fun x => x.tag = 2) b'.calls []
  have hWithheld := MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet hN hcover Env C b' S I (le_refl _) hCalls hBudget hReadsAll
  have hHidden := hiddenReadBoundW_of_withheldOnly RPL Env V () toIn (fun x => x.tag = 2) b'.calls (m * 10464)
    labelsB [] (extPub toIn D) lawB C hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld
  have hBudgetAll : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) callerOrigin ≤ b'.work ∧
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL Env () C {d with oracle := H})) ≤ b'.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReadsAll d hd H).1, (hReadsAll d hd H).2,
      budget_submissions b' _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) (fun _ => true) ≤ Nr := by
    intro d hd H
    exact (readsFrom_all_le_split _).trans
      ((Nat.add_le_add (Nat.add_le_add (hBudgetAll d hd H).1 (hBudgetAll d hd H).2.1)
        (hBudgetAll d hd H).2.2.1).trans (Nat.le_add_right _ _))
  have hCount : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL Env () D C d pad b'.work S I b'.submissions toIn hver
      (fun H => ⟨(hBudgetAll d hd H).1, (hBudgetAll d hd H).2.1, (hBudgetAll d hd H).2.2.1⟩)
  have h1 := vpfC_avg_le_with_pf_b4 RPL Env V () RelS (extPub toIn D) lawB olawB hI C B1 cPF
    (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg) hK
  have h3 : cmean (fun c : AspisRR.RealKSBridge.Coins => lawB.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B3 := by
    rw [cmean_eq_mean]
    exact hHidden
  have hFresh := table_fresh_bound_sharedTranscript rows serialize dom b'.calls b'.submissions Nr rest wallet
    fallback entry side initial simInitial cost charges exposed Env C V D toIn pad (0 : State) (fun x => x.tag = 2)
    error1 B3 B4 hver hstmt hParser hCalls hStmtOK hGram hNoFail hPred
    (fun d hd H => (hBudgetAll d hd H).2.2.2) hCount hGp hEarlier h1 h3
  have hCap : ProviderPatchCapBelow RPL b'.calls 10464 := fun i hi a =>
    (abs_providerPatchCapBelow_120 prm RPL rd b'.calls i hi a).trans (by norm_num)
  have hTransport' := family_transport_swap_RP RP RPL Env () b'.calls Nr 10464 (fun i => pairLaw olawB (slawB i))
    eps delta ManySpend.RplInst.rplEpsRead_nonneg ManySpend.RplInst.rplDelta0_nonneg hSwap hCap lawB
    (swapResampleBelow_of lawB olawB b'.calls slawB hI hC_coin) C hCalls hQ eps0 hTransport
  have hcAvg := honest_note_theft_contract_real_bound_avg RPL Env
    (modelEnvT_noOwn (F := F) (MultiTable.Seed rows) D parse) () lawB toIn D hstmt C X' δ hδ hDom keys
    (eps0 + epsSwap) hTransport' hRealAligned hHon
  have hdomMass : ∀ c : AspisRR.RealKSBridge.Coins,
      lawB.mass (fun d => ∀ c0 : AspisRR.RealKSBridge.Coins,
        FreshFailureC RPL V RelS (extPub toIn D c0) (simJournal RPL Env () C d)) ≤
      lawB.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d)) :=
    fun c => mass_mono lawB _ _ (fun d hd => hd c)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  have hReal : (fun d => HonestNoteTheftContractFor RPL.base.publicationStatement keys (realLog RPL Env () C d)) =
      (fun d => HonestNoteTheftContractFor RP.base.publicationStatement keys (realLog RP Env () C d)) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [hReal] at hcAvg
  have hcard : Fintype.card State = 2 ^ 256 := by simp [State]
  have hReorg := fixE_rhs_reorg b' 1 (initial.nonces.length + simInitial.nonces.length) hcard
  have hEps0 : tableEps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' =
      eps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' :=
    tableEps0Unrounded_eq_eps0Unrounded b'.calls 1111 0 0
      (initial.nonces.length + simInitial.nonces.length) 0 b'
  dsimp only [eps0, epsSwap, Nr, S, I, eps, delta, ManySpend.RplInst.rplEpsRead,
    ManySpend.RplInst.rplDelta0] at hcAvg
  rw [hEps0] at hcAvg
  dsimp only [error1, B1, B3, B4, cPF, Nr, S, I] at hFresh
  simp only [Nat.one_mul, Nat.mul_one, Nat.zero_add] at hReorg
  have hKeq :
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions =
      Klevel b'.work b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax := by
    change Klevel (b.work + 7 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
      Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax
    rw [Klevel_split_kLive b.work 7 b.calls, Klevel_split_kLive b.work 1526 b.calls]
    ring
  have hBaseEq :
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) =
      B_explicit_multi_nr b' 1 (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax := by
    unfold B_pageout2_base B_explicit_multi_nr
    change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions +
        term2RootMulti b' 1 + ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' 1 + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) =
      term1Klevel b' + term2RootMulti b' 1 + ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' 1 + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax
    have hK0 : Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        term1Klevel b' - ((1526 * b.calls : Nat) : ℚ) * capMax := by
      change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
          ((1526 * b.calls : Nat) : ℚ) * capMax
      rw [Klevel_split_kLive b.work 1526 b.calls]
      ring
    have h4 : ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 =
        ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 := rfl
    rw [hK0, h4]
    ring
  have hFixE' :
      lawB.mass (fun d => HonestNoteTheftContractFor RP.base.publicationStatement keys (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b' 1 (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        lawB.mass (fun d => HonestNoteWitnessWin4 keys (candidatesNoOwn4 RPL (X' c') (simJournal RPL Env () C d)))) + δ := by
    rw [hKeq] at hFresh
    linarith only [hcAvg, hmean, hFresh, hReorg]
  unfold B_pageout2_explicit
  rw [hBaseEq]
  exact hFixE'

private theorem law_mass_or_le_b4 {T : Type} (L : HonestCall.Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [mass_expectation, mass_expectation, mass_expectation, ← expectation_add]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

private theorem law_mass_or3_le_b4 {T : Type} (L : HonestCall.Law T) (P Q R : T → Prop) :
    L.mass (fun x => P x ∨ Q x ∨ R x) ≤ L.mass P + L.mass Q + L.mass R := by
  have h1 := law_mass_or_le_b4 L P (fun x => Q x ∨ R x)
  have h2 := law_mass_or_le_b4 L Q R
  linarith

private theorem law_mass_mono_b4 {T : Type} (L : HonestCall.Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

private theorem law_mass_nonneg_b4 {T : Type} (L : HonestCall.Law T) (P : T → Prop) :
    0 ≤ L.mass P := by
  rw [mass_expectation, ← expectation_const L 0]
  refine expectation_mono L _ _ (fun x => ?_)
  unfold PTOP.T1AssemblyPivot.indicator
  split_ifs <;> norm_num

private theorem real_rare_union_mass_wallet_b4 {Sub : Type} {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (pad : Input) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (pubOf : Sub → RplWire) (adm : Sub → Bool)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire Sub Bytes State Unit)
    (hC : CtxInClass (pageOutBudget b) C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest (pageOutBudget b) (toModel (Witness := ManySpend.Witness F) pubOf adm C) ⊆ dom) :
    let b' := pageOutBudget b
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    let C' := toModel (Witness := ManySpend.Witness F) pubOf adm C
    lawB.mass (fun d =>
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        (realNtot b') (logReads (realLog RP Env () C' d), ()) ∨
      CircleStepHit (logReads (realLog RP Env () C' d))) ≤
      walletRareEventBound b := by
  dsimp only
  let b' := pageOutBudget b
  have hC' : InClass b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) :=
    inClass_toModel pubOf adm b' C hC
  exact real_rare_union_mass_sq rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad rest b' dom (toModel (Witness := ManySpend.Witness F) pubOf adm C)
    hC' hdom (realNsq b')
    (fun d _ H => realLog_squeeze_le rows fallback entry side initial simInitial cost charges
      serialize exposed D parse b' (toModel (Witness := ManySpend.Witness F) pubOf adm C) hC' d H)

theorem honest_note_theft_wallet7_compiled_shared {S UA W : Type} {NU : Nat}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (ownerOf : Fin schedule.length → Fin NU)
    (keys : Fin NU → Key) (extra : List (Key × Key))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length,
      I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hRowKey : ∀ i : Fin schedule.length, traceInputKey (schedule[i.val]'i.isLt).compiled = keys (ownerOf i))
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (heg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae walletMu walletNu
      hmu hnu wallet_product 0 (le_refl 0)
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 walletPostProg7Map schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed D d0 pad rest own
      (pageOutBudget b) A' ⊆ dom →
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    let keyList := ((List.finRange NU).map keys, protectedInputs schedule extra)
    lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
            (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
              (simJournal RPL_s Env () Cmod_s d))))) := by
  intro rows side serialize RP A' hdom lawPage keyList
  let b' := pageOutBudget b
  let wallet := PublicCampaign.walletLaw walletMu walletNu side.keys
  let PMB := PureModelTheftBad rows fallback entry side initial simInitial cost charges serialize exposed
    D d0 own keyList b' A'
  have hA' : OwnInClass own b' A' :=
    pageOutMaskWrap2_inClass walletPostProg7Map schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext own b A 0 (availState s0) hA
  have hrowsTag : ∀ j : Fin schedule.length, (compiledRows schedule j).publicInput.tag = 2 := fun j => by
    change (Compile.sourcePublic (typed (schedule[j.val]'j.isLt))).tag = 2
    rfl
  have hearly : ∀ j : Fin schedule.length, (compiledRows schedule j).protocol.earlyGuard = realModelEarlyGuard :=
    fun j => heg j
  have hsuff : ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g (compiledRows schedule j).protocol.base
        (protocolLayout (compiledRows schedule j).protocol) (compiledRows schedule j).protocol.words
        (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
        (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.domain
        (compiledRows schedule j).protocol.queryPoint (compiledRows schedule j).protocol.foldPoint
        (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
        (compiledRows schedule j).protocol.guard4 (compiledRows schedule j).aw (compiledRows schedule j).ae
        (compiledRows schedule j).witness (compiledRows schedule j).publicInput
        (compiledRows schedule j).wallet.history).publicCheck ch = true := by
    intro j ch htgCh hg4Ch
    have htg' : realModelTraceGuard ch = true := by
      have hEq : (compiledRows schedule j).protocol.traceGuard = realModelTraceGuard := htg j
      simpa [hEq] using htgCh
    have hg4' : realModelGuard4 ch = true ∧ realModelNonDegenerateCheck ch = true := by
      have hEq : (compiledRows schedule j).protocol.guard4 =
          fun c => realModelGuard4 c && realModelNonDegenerateCheck c := hg4 j
      have hboth : (realModelGuard4 ch && realModelNonDegenerateCheck ch) = true := by
        simpa [hEq] using hg4Ch
      exact Bool.and_eq_true_iff.mp hboth
    exact quickSufficient_real_uncond schedule (schedule[j.val]'j.isLt) (List.getElem_mem j.isLt)
      (compiledRows schedule j).witness (compiledRows schedule j).publicInput
      (compiledRows schedule j).wallet.history ch htg' hg4'.1 hg4'.2
  have hPMB_rc : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (PMB d1 ↔ PMB d2) := by
    intro d1 d2 hor_eq _ hrc _
    have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
      cost charges serialize exposed D d0 own d1 d2 A' b'.work b'.submissions b'.calls
      initial.nonces 0 0 0 hA'
      (fun t ht => by simpa only [Nat.zero_add] using hrc ⟨t, ht⟩)
      (fun qry _ => by rw [hor_eq])
    have hlogEq :
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d1 =
        fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fmodel rows fallback entry serialize)
          (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d2 :=
      congrArg Prod.snd hcongr.2.2
    dsimp only [PMB, PureModelTheftBad]
    rw [hlogEq, hcongr.1, hcongr.2.1]
  have hperm := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest PMB hPMB_rc
  have hper_s : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB ≤
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) +
      ((7 * b.calls : Nat) : ℚ) * capMax +
      walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 +
      (b.calls : ℚ) * KpolePageOut b +
      (let side_s := sideTag side s
       let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
       let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
       let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
       let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
       let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
       let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
       let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
       ((35 * b.calls : Nat) : ℚ) * capMax *
         lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) +
       mean (fun c' : Bank.Coins =>
         lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
           (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
             (simJournal RPL_s Env () Cmod_s d))))) := by
    intro s
    let side_s := sideTag side s
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
    let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
    have hdom_s :
        rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
          D rustParser pad rest b' Cmod_s ⊆ dom := fun x hx =>
      hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
    have hCctx_s : CtxInClass b' Cctx_s :=
      ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b'.work b'.submissions b'.calls () 0
        (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA')
    have hCmod_s : InClass b' Cmod_s := inClass_toModel (pubOf d0) adm b' Cctx_s hCctx_s
    have hEqTag :
        lawB_s.mass (fun d => PMB d ∧ ∀ i < b.calls,
          TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins) =
        lawB_s.mass PMB :=
      (lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product
        PMB (fun d => PMB d ∧ ∀ i < b.calls,
          TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins)
        (fun d htag => ⟨fun h => ⟨h, htag⟩, fun h => h.1⟩)).symm
    have hPMB_le : lawB_s.mass PMB ≤ lawB_s.mass (fun d =>
        HonestNoteTheftContractFor RP_s.base.publicationStatement keyList (realLog RP_s Env () Cmod_s d) ∨
        (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
          (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
         CircleStepHit (logReads (realLog RP_s Env () Cmod_s d))) ∨
        ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
            Env Cmod_s kF d) := by
      rw [← hEqTag]
      refine law_mass_mono_b4 lawB_s _ _ (fun d ⟨hPMBd, htag⟩ =>
        pageout2_pmtb_imp_union rows fallback entry side side_s initial simInitial cost charges
          serialize exposed D d0 own keyList b' A' hA' (fun x => (tag s x).val) d hPMBd htag)
    have hunion := law_mass_or3_le_b4 lawB_s
      (fun d => HonestNoteTheftContractFor RP_s.base.publicationStatement keyList (realLog RP_s Env () Cmod_s d))
      (fun d =>
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b')
          (logReads (realLog RP_s Env () Cmod_s d), ()) ∨
        CircleStepHit (logReads (realLog RP_s Env () Cmod_s d)))
      (fun d => ∃ kF : Fin b.calls,
        TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
          Env Cmod_s kF d)
    have hModel := honest_note_theft_table_wallet_7_shared rows fallback entry side_s
      initial simInitial cost charges serialize exposed D rustParser pad
      (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
      (1 / (2 : ℚ) ^ 126) (by positivity)
      (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
      rest keyList b dom Cmod_s
      distinct hrowsTag hw hs hc hCmod_s
      (fun d _ => realLog_honestBook_nullifiers_in_keys schedule fallback entry ownerOf keys extra
        returned hRowKey side_s initial simInitial cost charges serialize exposed Env Cmod_s d)
      (fun d _ => callerFreshLiveBelow_pageOutMaskWrap2 rows fallback entry side_s initial simInitial
        cost charges serialize exposed D rustParser walletPostProg7Map 42
        (fun c w H S => walletPostProg7_freshNonDead_le_42 c.payment c.compiled w H S)
        schedule fallback RP.base.allowed RP.base.allowedDecidable rngCap (aCap A_avail) ioOk ioNext own
        (fun x => (tag s x).val) (pubOf d0) adm b (availState s0) A hA d)
      (fun d _ H hNoPF => callerFreshLive_pageOutMaskWrap2_7_of_no_pf
        schedule fallback entry distinct side_s initial simInitial cost charges exposed D rustParser
        rngCap (aCap A_avail) ioOk ioNext own (fun x => (tag s x).val) (pubOf d0) adm b (availState s0) A hA d H hNoPF)
      hdom_s
    have hRare := real_rare_union_mass_wallet_b4 rows fallback entry side_s initial simInitial
      cost charges serialize exposed D rustParser pad rest b dom (pubOf d0) adm Cctx_s
      hCctx_s hdom_s
    have hPole := tablePole_union_mass_le rows fallback entry distinct side_s initial simInitial
      cost charges serialize exposed D rustParser pad rest b' dom Cmod_s hCmod_s hdom_s
    unfold B_pageout2_explicit at hModel
    have hPole' :
        lawB_s.mass (fun d => ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
            Env Cmod_s kF d) ≤ (b.calls : ℚ) * KpolePageOut b := hPole
    have hsum := le_trans hPMB_le (le_trans hunion (add_le_add (add_le_add hModel hRare) hPole'))
    linarith
  have hmean :
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass PMB) ≤
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) +
      ((7 * b.calls : Nat) : ℚ) * capMax +
      walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 +
      (b.calls : ℚ) * KpolePageOut b +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          lawB_s.mass (fun d => HonestNoteWitnessWin4 keyList
            (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
              (simJournal RPL_s Env () Cmod_s d))))) := by
    have h1 := permMean_mono hper_s
    rw [permMean_add, permMean_const, permMean_add, ← add_assoc] at h1
    exact h1
  have hPF_bound :
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d))) ≤
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := by
    have hpt : ∀ s : Equiv.Perm State,
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        ((35 * b.calls : Nat) : ℚ) * capMax *
          lawB_s.mass (fun d => ProgrammingFailure (simJournal RPL_s Env () Cmod_s d)) ≤
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) := by
      intro s
      have hdom_s :
          rrTableCarrier rows fallback entry (sideTag side s) initial simInitial cost charges serialize exposed
            D rustParser pad rest b' (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
              (inlineFree (fun _ _ => ()) ownTriv (untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A') () 0)) ⊆ dom :=
        fun x hx => hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
      have hCmod_s := inClass_toModel (Witness := ManySpend.Witness F) (pubOf d0) adm b' _
        (ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv _ b'.work b'.submissions b'.calls () 0
          (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b' () A' hA'))
      have hpf := AspisRR.PfMass.pfMass_table_bound rows fallback entry (sideTag side s) initial simInitial
        cost charges serialize exposed D rustParser pad rest b' dom _ hw hs hc hCmod_s hdom_s
      exact mul_le_mul_of_nonneg_left hpf (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg)
    calc _ ≤ permMean (fun _ : Equiv.Perm State =>
              ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) :=
            permMean_mono hpt
      _ = _ := permMean_const _
  have hnn_hop : (0 : ℚ) ≤ pageKeyHopBoundPageOut b := by
    unfold pageKeyHopBoundPageOut pageKeyHopBound
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> positivity
  have hnn_fresh : (0 : ℚ) ≤ pageStoreFreshBound b (seen s0).card := by
    unfold pageStoreFreshBound; positivity
  have hnn_nz : (0 : ℚ) ≤ pageNonZeroExtra b.calls := by
    unfold pageNonZeroExtra; positivity
  have hnn_err : (0 : ℚ) ≤ (b.calls : ℚ) / (2 : ℚ) ^ 190 := by positivity
  have herr_le : 1 / (2 : ℚ) ^ 126 + errIdx b.calls ≤ 1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 :=
    idx_closed_error_le b.calls hc
  by_cases hBox : ClaimsBoxOK
  · let CombEv : (Bytes → State) × (Fin b.calls → Fin 8 → State) × (Fin b.calls → PC50) → Prop :=
      fun x => ¬ KeysFresh (seen s0) x.2.1 ∨ ¬ AllBatchNonZeroTape0 x.2.1 x.2.2 ∨
        PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2)
    have hstep1 :
        lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv := by
      unfold lawPage uploadLawInd
      rw [mass_expectation, mass_expectation, expectation_push]
      refine expectation_mono _ _ _ (fun ⟨H, K, rc⟩ => ?_)
      unfold PTOP.T1AssemblyPivot.indicator
      by_cases hbad : HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A
            (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc))
      · have hcomb : CombEv (H, K, rc) := by
          by_cases hkf : KeysFresh (seen s0) K
          · by_cases hnz : AllBatchNonZeroTape0 K rc
            · right; right
              have hLM := fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz walletPostProg7Map
                (fun c w H => evalProgram_walletPostProg7 c.payment c.compiled w H)
                (fun c w H => queries_walletPostProg7_le c.payment c.compiled w H)
                schedule fallback entry distinct stStore seen availState ioOk ioNext wc
                contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
                intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32
                hAlloc57 halloc havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail
                havBelow havFail failure dupAbort side initial simInitial hinitEmpty cost charges
                exposed d0 rustVerdict own rest dom b s0 A hA H K rc hkf hnz
              have hall : HonestNoteTheftContractFor wireIStatement keyList
                  (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins)
                    (FmodelAllSlots rows fallback entry serialize)
                    (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A'
                    (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)) :=
                (logsMatch_honestNoteTheftContract_iff wireIStatement keyList hLM).mp hbad
              exact fnLog_allSlots_rust_honestNoteTheft_imp_pureModelTheftBad rows fallback entry
                distinct side initial simInitial cost charges serialize exposed D d0 own
                ContractAny ContractReserve hBox hearly hsuff keyList b' A' hA'
                (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc) hall
            · right; left; exact hnz
          · left; exact hkf
        simp [hbad, hcomb]
      · simp only [hbad, ↓reduceIte]; split_ifs <;> norm_num
    let Fcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → Bool :=
      fun H K rc => decide (CombEv (H, K, rc))
    let Qcomb : (Bytes → State) → (Fin b.calls → Fin 8 → State) → (Fin b.calls → PC50) → List Bytes :=
      fun H K rc =>
        (fnModelReadPairs rows fallback entry serialize D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc)
          A' initial.nonces 0 0).map Prod.fst
    have hhop_dist := FixKeys.rom_upload_keys_game_hop_total
      dom rest.outside base program (tapeLaw wallet b.calls)
      Fcomb Fcomb Qcomb (realNtot b')
      (fun _ _ _ _ => rfl)
      (fun H1 H2 K rc hagree => by
        have hcongr := fnModel_congr_reads rows fallback entry side initial simInitial
          cost charges serialize exposed D d0 own
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc)
          (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc)
          A' b'.work b'.submissions b'.calls initial.nonces 0 0 0 hA'
          (fun t ht => by
            rw [Nat.zero_add]
            have ht' : t < b.calls := ht
            rw [drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht',
                drawWithUploadKeys_samplerCoins_realCoins _ _ _ _ _ _ _ t ht'])
          hagree
        have hlogEq :
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H1 K rc) =
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A'
              (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H2 K rc) :=
          congrArg Prod.snd hcongr.2.2
        have hiff : CombEv (H1, K, rc) ↔ CombEv (H2, K, rc) := by
          dsimp only [CombEv, PMB, PureModelTheftBad]
          rw [hlogEq, hcongr.1, hcongr.2.1]
        exact decide_eq_decide.mpr hiff)
      (fun H K rc => by
        dsimp only [Qcomb]
        rw [List.length_map]
        exact fnModelReadPairs_length_le rows fallback entry serialize D d0 own _ A'
          b'.work b'.submissions b'.calls initial.nonces 0 0 hA')
      (fun b => b = true)
    have hstep2 :
        (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv ≤
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv +
          pageKeyHopBoundPageOut b := by
      have hrealEq :
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext decide_eq_true_iff)
      have hidealEq :
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass
            (fun x => Fcomb x.1 x.2.1 x.2.2 = true) =
          (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv :=
        congrArg _ (funext fun x => propext decide_eq_true_iff)
      rw [hrealEq, hidealEq] at hhop_dist
      have hhop_dist' :
          max
            (((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv))
            (((FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv) -
              ((FixKeys.uploadRealLaw dom rest.outside base program (tapeLaw wallet b.calls)).mass CombEv)) ≤
          pageKeyHopBoundPageOut b := by
        unfold distributionDistance at hhop_dist
        unfold pageKeyHopBoundPageOut pageKeyHopBound
        exact hhop_dist
      have habs := (le_max_left _ _).trans hhop_dist'
      linarith
    have hstep3 :
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls)).mass CombEv ≤
        pageStoreFreshBound b (seen s0).card + pageNonZeroExtra b.calls +
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB := by
      have hor := law_mass_or3_le_b4
        (FixKeys.uploadIdealLaw dom rest.outside (tapeLaw wallet b.calls))
        (fun x => ¬ KeysFresh (seen s0) x.2.1)
        (fun x => ¬ AllBatchNonZeroTape0 x.2.1 x.2.2)
        (fun x => PMB (drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest x.1 x.2.1 x.2.2))
      have hfresh_le := not_keysFresh_uploadIdealLaw_le (n := b.calls) dom rest.outside
        (tapeLaw wallet b.calls) (seen s0)
      have hnz_le := not_allBatchNonZeroTape0_uploadIdealLaw_le (n := b.calls) dom rest.outside
      have hideal_law := uploadIdealLaw_mass_eq_lawInd (MultiTable.protocols rows) dom b.calls rest
        PMB hPMB_rc
      unfold pageStoreFreshBound pageNonZeroExtra
      linarith
    unfold walletExplicitError7 walletExplicitError
    linarith
  · have hzero : lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement keyList
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins)
          (Fwallet schedule fallback stStore avail failure dupAbort)
          (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
      rw [mass_expectation]
      have hfalse : ∀ H c, rustVerdict H c = false :=
        fun H c => rustVerdict_false_of_not_claimsBoxOK hBox c H
      have hpt : ∀ d, PTOP.T1AssemblyPivot.indicator (HonestNoteTheftContractFor wireIStatement keyList
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fallback stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) = 0 := by
        intro d
        unfold PTOP.T1AssemblyPivot.indicator
        rw [if_neg (not_honestNoteTheftContract_fnLog_of_false RP.base.publicOf RP.base.allowed
          RP.base.allowedDecidable (fun sd => sd.realCoins)
          (Fwallet schedule fallback stStore avail failure dupAbort) (pubOfIdx d0) rustVerdict
          hfalse own (0, s0) keyList A d)]
      calc expectation lawPage _ = expectation lawPage (fun _ => 0) := by
            congr 1; funext d; exact hpt d
        _ = 0 := expectation_const lawPage 0
    have hnn_pmb : (0 : ℚ) ≤
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet).mass PMB :=
      law_mass_nonneg_b4 _ _
    rw [hzero]
    unfold walletExplicitError7 walletExplicitError
    linarith

private theorem list_sum_map_add_b4 {T : Type} (l : List (T × ℚ)) (f g : T → ℚ) :
    (l.map fun p => p.2 * (f p.1 + g p.1)).sum =
    (l.map fun p => p.2 * f p.1).sum + (l.map fun p => p.2 * g p.1).sum := by
  induction l with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem tableLawExp_add_b4 {T : Type} (L : HonestCall.Law T) (f g : T → ℚ) :
    tableLawExp L (fun x => f x + g x) = tableLawExp L f + tableLawExp L g :=
  list_sum_map_add_b4 L.weights f g

private theorem tableLawExp_mono_b4 {T : Type} (L : HonestCall.Law T) {f g : T → ℚ}
    (h : ∀ x ∈ L.weights.map Prod.fst, f x ≤ g x) : tableLawExp L f ≤ tableLawExp L g := by
  have hgen : ∀ l : List (T × ℚ), (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, f p.1 ≤ g p.1) →
      (l.map fun p => p.2 * f p.1).sum ≤ (l.map fun p => p.2 * g p.1).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      have hp := mul_le_mul_of_nonneg_left (hfg p (List.mem_cons_self ..)) (hnn p (List.mem_cons_self ..))
      have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)) (fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      linarith
  exact hgen L.weights (fun p hp => L.nonnegative p hp) (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem mean_mul_b4 {α : Type} [Fintype α] [Nonempty α] (w : ℚ) (f : α → ℚ) :
    mean (fun a => w * f a) = w * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_add_b4 {α : Type} [Fintype α] [Nonempty α] (f g : α → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

private theorem mean_zero_b4 {α : Type} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (0 : ℚ)) = 0 := by
  unfold mean; simp

private theorem list_sum_map_mean_b4 {T α : Type} [Fintype α] [Nonempty α] :
    ∀ (l : List (T × ℚ)) (f : T → α → ℚ),
      (l.map fun p => p.2 * mean (f p.1)).sum =
        mean (fun a => (l.map fun p => p.2 * f p.1 a).sum)
  | [], _ => by simp [mean_zero_b4]
  | (x, w) :: rest, f => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_mean_b4 rest f, ← mean_mul_b4, ← mean_add_b4]

private theorem tableLawExp_mean_comm_b4 {T A : Type} [Fintype A] [Nonempty A]
    (L : HonestCall.Law T) (f : T → A → ℚ) :
    tableLawExp L (fun x => mean (fun a => f x a)) =
    mean (fun a => tableLawExp L (fun x => f x a)) :=
  list_sum_map_mean_b4 L.weights f

private theorem tableLawExp_permMean_comm_b4 {T : Type}
    (L : HonestCall.Law T) (f : T → Equiv.Perm State → ℚ) :
    tableLawExp L (fun x => permMean (fun s => f x s)) =
    permMean (fun s => tableLawExp L (fun x => f x s)) :=
  tableLawExp_permMean_comm L f

theorem honest_note_theft_wallet7_averaged_public_aux_shared {I S UA W Aux : Type} {NU : Nat}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU)
    (key : I → Fin NU → Key) (extra : I → List (Key × Key))
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hRowKey : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      traceInputKey ((sched i)[j.val]'j.isLt).compiled = key i (ownerOf i j))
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom) :
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
    walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
    ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) +
    permMean (fun s : Equiv.Perm State =>
      mean (fun c' : Bank.Coins =>
        tableLawExp Phi (fun i =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
              (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            lawB_s.mass (fun d => HonestNoteWitnessWin4 (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d)))
          else 0))) := by
  intro serialize
  have hpt : ∀ i ∈ Phi.weights.map Prod.fst,
      (if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => HonestNoteTheftContractFor wireIStatement (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      (walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
       ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
              (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            lawB_s.mass (fun d => HonestNoteWitnessWin4 (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d)))
          else 0)) := by
    intro i hi
    simp only [dite_eq_left hi]
    exact honest_note_theft_wallet7_compiled_shared (sched i)
      (fixedFallback (sched i).length (hnonempty i))
      (fixedEntry (sched i).length (hnonempty i)) (hdistinct i hi)
      (ownerOf i) (key i) (extra i) stStore seen availState ioOk ioNext wc s0 hseen0
      contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32
      hAlloc57 halloc havail8 A_avail (hA_avail i hi) (hwt i hi) (het i hi) (hreturned i hi)
      (hRowKey i hi) (hmu i hi) (hnu i hi) (fun j => (hguards i hi j).1)
      (fun j => (hguards i hi j).2.1) (fun j => (hguards i hi j).2.2)
      rngCap avail havBelow havFail (failure i) dupAbort initial simInitial hinitEmpty
      cost charges exposed D d0 pad interp hok (rest i)
      (own (publicSchedule (sched i)) (aux i)) b dom (base i) (program i)
      (camp (publicSchedule (sched i)) (aux i)) ContractAny ContractReserve
      hw hs hc (hC i hi) (hdom i hi)
  have h1 := tableLawExp_mono_b4 Phi hpt
  rw [tableLawExp_add_b4, tableLawExp_permMean_comm_b4] at h1
  have hconst : tableLawExp Phi (fun _ =>
      walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) =
      walletExplicitError7 b 1 (initial.nonces.length + simInitial.nonces.length) (seen s0).card +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b) :=
    expectation_const Phi _
  rw [hconst] at h1
  have h2 :
      permMean (fun s : Equiv.Perm State =>
        tableLawExp Phi (fun i => mean (fun c' : Bank.Coins =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
              platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
              (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
              (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
              rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            lawB_s.mass (fun d => HonestNoteWitnessWin4 (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
              (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                (simJournal RPL_s Env () Cmod_s d)))
          else 0))) =
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
                (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              lawB_s.mass (fun d => HonestNoteWitnessWin4 (((List.finRange NU).map (key i)), protectedInputs (sched i) (extra i))
                (candidatesNoOwn4 RPL_s (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')
                  (simJournal RPL_s Env () Cmod_s d)))
            else 0))) := by
    congr 1; funext s
    exact tableLawExp_mean_comm_b4 Phi _
  rw [h2] at h1
  exact h1

#print axioms honest_note_theft_table_wallet_7_shared
#print axioms honest_note_theft_wallet7_compiled_shared
#print axioms honest_note_theft_wallet7_averaged_public_aux_shared

end AspisE2E.TheoremB5
