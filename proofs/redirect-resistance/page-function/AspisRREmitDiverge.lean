import AspisRREmitPole
import AspisRREmitCallEq
import AspisRRIdxFinalTable

/-! Step (1b) of job jn1: Divergence between `FmodelAllSlots` (corrected all-slots model call)
and `Fmodel` (old weighted-slots model call) inside the indexed redirect game `fnGame`,
combining `R2LPAllAttempt.honestCallGuarded21_allSlots_eq_or_poleTrace`,
`AspisRRIdxGameQuick.honestCallGuarded21_quick_nativeReply`,
`AspisRREmitPole.tablePole_union_mass_le`, and `AspisRRRustJoinSym`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRREmit

open Classical V1Close
open scoped BigOperators
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeReadback50P PTOP.ComposeStaged32P PTOP.ComposeReplayX
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicProvider
open ManySpend.PublicCampaign ManySpend.PublicSampler ManySpend.PublicCut ManySpend.AdaptivePublic
open ManySpend.PrefixCandidates ManySpend.CampaignSplice ManySpend.TraceFold
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiCut
open ManySpend.RrFinalM2 ManySpend.RrFix
open ManySpend.Quick ManySpend.Quick.AllSlots
open AspisRR.Repaired AspisRR.Fixed
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.Table AspisRR.TableRoot AspisRR.TableGlue AspisRR.TableEnv AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree AspisWX AspisRRRustMass
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisRRAvgDom AspisRRFastDec
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal

attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section SingleCallDiverge

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Single-call divergence between `FmodelAllSlots` and `Fmodel`: on any allowed request `r`
of a distinct table whose rows have `earlyGuard = realModelEarlyGuard` and satisfy the
quick-check sufficiency `traceGuard ∧ guard4 → publicCheck`, either `FmodelAllSlots` equals
`Fmodel` or the labelled guarded trace of `Fmodel` (at any wallet history `hist`) hits an
added all-slots pole (`hasAllSlotsPoleTrace = true`). -/
theorem FmodelAllSlots_eq_or_poleTrace
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (serialize : PVSim.Causal.Serializer8)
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
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy rows entry) r)
    (H : Bytes → State) (pc : PC50) (store : NonceStore) (hist : AspisRR.History) :
    FmodelAllSlots rows fallback entry serialize r H pc store =
      Fmodel rows fallback entry serialize r H pc store ∨
    let x := r.publicInput
    let w := Multi.scheduleFamily rows entry r.note
    let j := Multi.lookup rows fallback x
    let row := rows j
    let P := row.protocol
    hasAllSlotsPoleTrace w.pre w.index w.variant (canonicalRep22 P.base P.words P.tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H)
        (guarded33 (withCoins50
          (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
            P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            row.aw row.ae w x hist) pc) store)) = true := by
  let x := r.publicInput
  let w := Multi.scheduleFamily rows entry r.note
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  have hidx : j = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : x = row.publicInput := by
    show r.publicInput = (rows j).publicInput
    rw [hallow.2, hidx]
  have hw : w = row.witness := by
    show (rows (entry r.note)).witness = (rows j).witness
    rw [hidx]
  let baseInput := ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    row.aw row.ae w x row.wallet.history
  let allSlotsInput :=
    { baseInput with
      helper := helperAllSlots23 pivot P.g (protocolLayout P)
        (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant
      arith4 := arithmetic423 pivot P.g P.base (protocolLayout P)
        P.words P.tower (canonicalRep22 P.base P.words P.tower)
        w.pre w.index w.variant P.terminal realModelEarlyGuard }
  have harith : allSlotsInput =
      { baseInput with
        helper := helperAllSlots23 pivot P.g (protocolLayout P)
          (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant } := by
    dsimp only [allSlotsInput, baseInput, ManySpend.input]
    congr 1
    exact congrArg (arithmetic423 pivot P.g P.base (protocolLayout P) P.words P.tower
      (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant P.terminal) (hearly j).symm
  have hsuffBase : ∀ ch, baseInput.traceGuard ch = true → baseInput.guard4 ch = true →
      baseInput.publicCheck ch = true := by
    intro ch h1 h2
    have h := hsuff j ch h1 h2
    simpa only [baseInput, x, w, row, P, hx, hw] using h
  have hdefEq : defaultWithND (withCoins50 baseInput pc) (fun _ => true) = withCoins50 baseInput pc := by
    have hg : (fun c => (withCoins50 baseInput pc).guard4 c && true) = (withCoins50 baseInput pc).guard4 :=
      funext fun c => Bool.and_true _
    dsimp only [defaultWithND]
    rw [hg]
  have hqAllEq :
      { quickNDModel (withCoins50 baseInput pc) (fun _ => true) with
        helper := helperAllSlots23 pivot P.g (protocolLayout P)
          (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant } =
      withCoins50 { allSlotsInput with publicCheck := fun _ => true } pc := by
    rw [harith]; rfl
  rcases honestCallGuarded21_allSlots_eq_or_poleTrace pivot P.g (protocolLayout P)
      (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant
      H (withCoins50 baseInput pc) (fun _ => true) store rfl
      (fun ch h1 h2 _ => hsuffBase ch h1 h2) with ⟨_, hst, hout⟩ | hpole
  · left
    have hquick := honestCallGuarded21_quick_nativeReply allSlotsInput (fun _ => true)
      (fun ch h1 h2 _ => hsuffBase ch h1 h2) serialize x H pc store
    have hg4All : { allSlotsInput with guard4 := fun c => allSlotsInput.guard4 c && true } =
        allSlotsInput := by
      have hg : (fun c => allSlotsInput.guard4 c && true) = allSlotsInput.guard4 :=
        funext fun c => Bool.and_true _
      rw [hg]
    rw [hg4All] at hquick
    dsimp only [FmodelAllSlots, Fmodel]
    show (ManySpend.AttProvider.nativeReply serialize x pc
        (AspisV8R19.MemoizedProgramLaw.eval H
          (honestCallGuarded21 (withCoins50 allSlotsInput pc) store)).2,
      (AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21 (withCoins50 allSlotsInput pc) store)).2.store) =
      (ManySpend.AttProvider.nativeReply serialize x pc
        (AspisV8R19.MemoizedProgramLaw.eval H
          (honestCallGuarded21 (withCoins50 baseInput pc) store)).2,
      (AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21 (withCoins50 baseInput pc) store)).2.store)
    dsimp only at hquick
    rw [← hquick]
    rw [hqAllEq, hdefEq] at hst hout
    dsimp only [ManySpend.AttProvider.nativeReply]
    rw [hst, hout]
  · right
    rw [hdefEq] at hpole
    have hinert := ManySpend2.HistoryInert.guarded33_inert (withCoins50 baseInput pc) hist store
    have hhistEq : { withCoins50 baseInput pc with history := hist } =
        withCoins50 (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x hist) pc := rfl
    rw [hhistEq] at hinert
    dsimp only
    rw [hinert]
    exact hpole

end SingleCallDiverge

section CampaignHelpers

private theorem toModel_inlineCtxProg
    {Public Witness Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (p : Program Q A R)
    (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx) :
    toModel (Witness := Witness) pubOf adm (inlineCtxProg p cont) =
      askProg p (fun r => toModel (Witness := Witness) pubOf adm (cont r)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
      simp only [inlineCtxProg, toModel, askProg]
      congr 1; funext a; exact ih a

private theorem inlineFree_ctxToOwn
    {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext a; exact inlineFree_ctxToOwn contextStep own (next a) c o
  | .call r deliver next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext y; exact inlineFree_ctxToOwn contextStep own (next y) c o
  | .submit code next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext v; exact inlineFree_ctxToOwn contextStep own (next v) c o
  | .advance proposed next, c, o => by
      simp only [ctxToOwn, inlineFree]
      exact congrArg (CtxCampaign.advance proposed)
        (inlineFree_ctxToOwn contextStep own next (contextStep c proposed) o)

private def observeProg {Q A Store R : Type} (obs : Q → A → Store → Store) (H : Q → A) :
    Program Q A R → Store → Store
  | .done _, st => st
  | .ask q next, st => observeProg obs H (next (H q)) (obs q (H q) st)

private theorem observeProg_nonces
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : RplWire → List Bytes)
    (H : Bytes → State) {R : Type} (p : Program Bytes State R) (st : WalletStore) :
    (observeProg (MultiTable.provider rows fallback entry side initial simInitial cost charges
      serialize exposed).base.observeRead H p st).nonces = st.nonces := by
  induction p generalizing st with
  | done _ => rfl
  | ask q next ih => exact ih (H q) _

private theorem modelSubs_inlineCtxProg
    {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (d : Draw Secrets Q A Seed)
    (p : Program Q A R)
    (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx)
    (c : Ctx) (st : Store) (i : Nat) :
    modelSubs P E pubOf adm d (inlineCtxProg p cont) c st i =
      modelSubs P E pubOf adm d (cont (progRun d.oracle p).1) c
        (observeProg P.observeRead d.oracle p st) i := by
  induction p generalizing st with
  | done r => rfl
  | ask q next ih => exact ih (d.oracle q) (P.observeRead q (d.oracle q) st)

private def readsProg {Q A R : Type} (H : Q → A) :
    Program Q A R → OracleState Q A → OracleState Q A
  | .done _, os => os
  | .ask q next, os => readsProg H (next (H q)) { os with reads := (q, .requester) :: os.reads }

private theorem readsProg_patches {Q A R : Type} (H : Q → A)
    (p : Program Q A R) (os : OracleState Q A) :
    (readsProg H p os).patches = os.patches := by
  induction p generalizing os with
  | done _ => rfl
  | ask q next ih => exact ih (H q) { os with reads := (q, .requester) :: os.reads }

private theorem seek_askProg
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (p : Program Q A R)
    (cont : R → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat)
    (os : OracleState Q A) (hpatch : os.patches = []) :
    ((seek RP E mode k d (askProg p cont) c st ss i j o).runFrom d.oracle os).result =
      ((seek RP E mode k d (cont (progRun d.oracle p).1) c
        (observeProg RP.base.observeRead d.oracle p st)
        (observeProg RP.base.simObserveRead d.oracle p ss) i j o).runFrom
        d.oracle (readsProg d.oracle p os)).result := by
  induction p generalizing st ss os with
  | done r => rfl
  | ask q next ih =>
      simp only [askProg, seek, PTrace.runFrom, progRun, observeProg, readsProg, hpatch, effective, findPatch]
      have hih := ih (d.oracle q) (RP.base.observeRead q (d.oracle q) st)
        (RP.base.simObserveRead q (d.oracle q) ss)
        { os with reads := (q, .requester) :: os.reads } hpatch
      simpa only [hpatch] using hih

private theorem external_run_fst
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (origin : Origin) (p : Program Q A R) (st : Store) (ss : SimStore) (H : Q → A) :
    ((external P origin p st ss).run H).1.1 = ((externalReal P origin p st).run H).1.1 ∧
    ((external P origin p st ss).run H).1.2.1 = ((externalReal P origin p st).run H).1.2 := by
  induction p generalizing st ss with
  | done r => exact ⟨rfl, rfl⟩
  | ask q next ih => exact ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)

private theorem externalReal_run_eq_observe
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (origin : Origin) (p : Program Q A R) (st : Store) (H : Q → A) :
    ((externalReal P origin p st).run H).1.1 = (progRun H p).1 ∧
    ((externalReal P origin p st).run H).1.2 = observeProg P.observeRead H p st := by
  induction p generalizing st with
  | done r => exact ⟨rfl, rfl⟩
  | ask q next ih => exact ih (H q) (P.observeRead q (H q) st)

private theorem checkedCall_real_fst
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    ((checkedCall P .real d i c r st ss).run d.oracle).1.1 =
      ((checkedCallReal P d i c r st).run d.oracle).1.1 ∧
    ((checkedCall P .real d i c r st ss).run d.oracle).1.2.1 =
      ((checkedCallReal P d i c r st).run d.oracle).1.2 := by
  unfold checkedCall checkedCallReal
  split_ifs <;> simp [Trace.run, run_bind]

private theorem not_idxRedirectContract_fnLog_of_false
    {Secrets W Sub Ctx Seed Statement Nullifier : Type}
    (publicOf : Secrets → Ctx → ManySpend.Request → AspisRR.Public)
    (allowed : Ctx → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → PC50)
    (Fn : IdxHonestFn) (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → WireI) (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Ctx → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (initial : NonceStore) (c : Ctx)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hfalse : ∀ s, verdict d.oracle s = false) :
    ¬ IdxRedirectContract V
      (fnLog publicOf allowed allowedDec realCoins Fn contextStep pubOf verdict own initial c A d) := by
  have hno : ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Ctx)
      (c' : Ctx) (st : NonceStore) (i j o : Nat)
      (e : Entry AspisRR.Public ManySpend.Request WireI Bytes State Ctx),
      e ∈ ((fnGame publicOf allowed allowedDec realCoins Fn contextStep pubOf verdict own d
        C c' st i j o).run d.oracle).2 →
      ∀ k pub, e ≠ .event (.submitted k pub true) := by
    intro C
    induction C with
    | stop _ =>
        intro _ _ _ _ _ _ he; simp [fnGame, Trace.run] at he
    | ask q next ih =>
        intro c' st i j o e he k pub
        simp only [fnGame, Trace.run, List.mem_cons] at he
        rcases he with rfl | htail
        · intro h; cases h
        · exact ih (d.oracle q) c' st i j o e htail k pub
    | call r deliver next ih =>
        intro c' st i j o e he k pub
        simp only [fnGame, Trace.run, List.mem_cons] at he
        rcases he with rfl | h1
        · intro h; cases h
        · cases hall : @decide (allowed c' r) (allowedDec c' r)
          · simp only [hall, Bool.false_eq_true, ↓reduceIte, Trace.run, List.mem_cons] at h1
            rcases h1 with rfl | rfl | htail
            · intro h; cases h
            · intro h; cases h
            · exact ih _ c' st (i + 1) j o e htail k pub
          · simp only [hall, ↓reduceIte, Trace.run, List.mem_cons] at h1
            rcases h1 with rfl | rfl | htail
            · intro h; cases h
            · intro h; cases h
            · exact ih _ c' _ (i + 1) j o e htail k pub
    | prove x w next ih =>
        intro c' st i j o e he k pub
        simp only [fnGame, run_bind, Trace.run, List.mem_append, List.mem_cons] at he
        rcases he with hlift | rfl | htail
        · have hl := congrArg Prod.snd (lift_run_eq_progRun
            (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := WireI) (Ctx := Ctx) (.ownProver o) d.oracle (own o c' x w))
          rw [hl] at hlift
          rcases List.mem_map.mp hlift with ⟨pair, _, rfl⟩
          intro h; cases h
        · intro h; cases h
        · exact ih _ c' st i j (o + 1) e htail k pub
    | submit code next ih =>
        intro c' st i j o e he k pub
        simp only [fnGame, run_bind, Trace.run, List.mem_append, List.mem_cons] at he
        rcases he with hlift | rfl | htail
        · have hl := congrArg Prod.snd (lift_run_eq_progRun
            (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := WireI) (Ctx := Ctx) .requester d.oracle code)
          rw [hl] at hlift
          rcases List.mem_map.mp hlift with ⟨pair, _, rfl⟩
          intro h; cases h
        · rw [hfalse]; intro h; cases h
        · exact ih _ c' st i (j + 1) o e htail k pub
    | advance proposed next ih =>
        intro c' st i j o e he k pub
        simp only [fnGame, Trace.run, List.mem_cons] at he
        rcases he with rfl | htail
        · intro h; cases h
        · exact ih (contextStep c' proposed) st i j o e htail k pub
  intro ⟨k, pub, s, hvis, _, _, _⟩
  have hmem := List.mem_of_getElem? hvis
  rw [visible, List.mem_filterMap] at hmem
  rcases hmem with ⟨e, he, hmap⟩
  cases e with
  | read o _ _ => cases o <;> simp [visibleEntry] at hmap
  | event ev =>
      cases ev with
      | submitted j' p' b' =>
          simp only [visibleEntry, Option.some.injEq] at hmap
          cases hmap
          exact hno A c initial 0 0 0 (.event (.submitted j' pub true)) he j' pub rfl
      | request _ _ _ => simp [visibleEntry] at hmap
      | checked _ _ _ => simp [visibleEntry] at hmap
      | samplerStarts _ => simp [visibleEntry] at hmap
      | codeStarts _ => simp [visibleEntry] at hmap
      | replyReturned _ _ del => cases del <;> simp [visibleEntry] at hmap
      | ownReply _ _ => simp [visibleEntry] at hmap
      | contextChanged _ => simp [visibleEntry] at hmap

private theorem law_mass_or3_le {T : Type} (L : HonestCall.Law T) (P Q R : T → Prop) :
    L.mass (fun x => P x ∨ Q x ∨ R x) ≤ L.mass P + L.mass Q + L.mass R := by
  simp only [mass_expectation]
  rw [← expectation_add, ← expectation_add]
  refine expectation_mono L _ _ (fun x => ?_)
  by_cases hP : P x <;> by_cases hQ : Q x <;> by_cases hR : R x <;>
    simp [indicator, hP, hQ, hR]

end CampaignHelpers

section GameDiverge

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Core induction for `fnGame` divergence: on any `s`-tagged draw `d`, if `fnGame` with
`FmodelAllSlots` differs from `fnGame` with `Fmodel`, then either `DisagreeSymAt` holds on
`inlineFree (untag A)` (verifier disagreement between `rustVerdict` and `modelEnvT`), or
`seek` on `toModel (inlineFree (untag A))` selects an allowed call `k < i + rem` whose
labelled guarded trace hits an added all-slots pole. -/
private theorem fnGame_diverge_core
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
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
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let F1 := FmodelAllSlots rows fallback entry serialize
    let F0 := Fmodel rows fallback entry serialize
    ∀ (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : NonceStore) (wst ss : WalletStore) (i j o o' q k rem : Nat)
      (os : OracleState Bytes State),
      wst.nonces = st →
      os.patches = [] →
      OwnCampBounded own q k rem A →
      (∀ t < rem, TaggedCoins tagFn (d.samplerCoins (i + t)).realCoins) →
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins) F1
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d A () st i j o).run d.oracle ≠
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins) F0
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d A () st i j o).run d.oracle →
      let Cctx := untagCtx tagFn (inlineFree (fun _ _ => ()) own A () o)
      let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx
      DisagreeSymAt RP.base Env (pubOf d0) adm rustVerdict d Cctx () wst i ∨
      ∃ kSel : Nat, i ≤ kSel ∧ kSel < i + rem ∧
        ∃ r deliver next st' ss' j' o'',
          ((seek RP Env (fun _ => .real) kSel d Cmod () wst ss i j o').runFrom d.oracle os).result =
            .selected () r deliver next st' ss' kSel j' o'' ∧
          Allowed (Multi.schedulePolicy rows entry) r ∧
          let s := MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
          hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
            (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
              (guarded33 (withCoins50 s.s (d.samplerCoins kSel).realCoins) s.store)) = true := by
  intro RP Env F1 F0 A
  induction A with
  | stop b =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp only [fnGame, Trace.run] at hne
      exact absurd rfl hne
  | ask q0 next ih =>
      intro st wst ss i j o o' q k rem os hst hpatch hB htag hne
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
          have hne' :
              (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                (fun sd : MultiTable.Seed rows => sd.realCoins) F1
                (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d (next (d.oracle q0)) () st i j o).run d.oracle ≠
              (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                (fun sd : MultiTable.Seed rows => sd.realCoins) F0
                (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d (next (d.oracle q0)) () st i j o).run d.oracle := by
            intro heq; apply hne
            simp only [fnGame, Trace.run]; rw [heq]
          rcases ih (d.oracle q0) st (RP.base.observeRead q0 (d.oracle q0) wst)
              (RP.base.simObserveRead q0 (d.oracle q0) ss) i j o o' q' k rem
              { os with reads := (q0, .requester) :: os.reads }
              hst hpatch (hB (d.oracle q0)) htag hne' with hDis | ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', hsel, hall, hpole⟩
          · exact Or.inl hDis
          · right
            refine ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', ?_, hall, hpole⟩
            simpa only [inlineFree, untagCtx, toModel, seek, PTrace.runFrom, hpatch, effective, findPatch] using hsel
  | advance proposed next ih =>
      intro st wst ss i j o o' q k rem os hst hpatch hB htag hne
      have hne' :
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins) F1
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d next () st i j o).run d.oracle ≠
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins) F0
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d next () st i j o).run d.oracle := by
        intro heq; apply hne
        simp only [fnGame, Trace.run]; rw [heq]
      rcases ih st wst ss i j o o' q k rem os hst hpatch hB htag hne' with
          hDis | ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', hsel, hall, hpole⟩
      · exact Or.inl hDis
      · right
        refine ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', ?_, hall, hpole⟩
        simpa only [inlineFree, untagCtx, toModel, seek, PTrace.runFrom] using hsel
  | prove x w next ih =>
      intro st wst ss i j o o' q k rem os hst hpatch hB htag hne
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      let p := own o () x w
      let rep := (progRun d.oracle p).1
      have hlift : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := WireI) (Ctx := Unit) (.ownProver o) p).run d.oracle).1 = rep :=
        congrArg Prod.fst (lift_run_eq_progRun (.ownProver o) d.oracle p)
      have hne' :
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins) F1
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d (next rep) () st i j (o + 1)).run d.oracle ≠
          (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins) F0
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d (next rep) () st i j (o + 1)).run d.oracle := by
        intro heq; apply hne
        simp only [fnGame, run_bind, Trace.run]
        rw [hlift, heq]
      have hst' : (observeProg RP.base.observeRead d.oracle p wst).nonces = st := by
        rw [observeProg_nonces, hst]
      have hpatch' : (readsProg d.oracle p os).patches = [] := by
        rw [readsProg_patches, hpatch]
      rcases ih rep st (observeProg RP.base.observeRead d.oracle p wst)
          (observeProg RP.base.simObserveRead d.oracle p ss) i j (o + 1) o' q2 k rem
          (readsProg d.oracle p os) hst' hpatch' (hnext rep) htag hne' with
          hDis | ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', hsel, hall, hpole⟩
      · left
        dsimp only [DisagreeSymAt, inlineFree]
        rw [untagCtx_inlineCtxProg, modelSubs_inlineCtxProg]
        exact hDis
      · right
        refine ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', ?_, hall, hpole⟩
        dsimp only [inlineFree]
        rw [untagCtx_inlineCtxProg, toModel_inlineCtxProg, seek_askProg RP Env (fun _ => .real) kSel d
          p _ () wst ss i j o' os hpatch]
        exact hsel
  | submit code next ih =>
      intro st wst ss i j o o' q k rem os hst hpatch hB htag hne
      cases k with
      | zero => exact False.elim hB
      | succ k' =>
          rcases hB with ⟨q1, q2, _, _, hnext⟩
          let sub := (progRun d.oracle code).1
          have hlift : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
              (Publication := WireI) (Ctx := Unit) .requester code).run d.oracle).1 = sub :=
            congrArg Prod.fst (lift_run_eq_progRun .requester d.oracle code)
          let wst1 := observeProg RP.base.observeRead d.oracle code wst
          let ss1 := observeProg RP.base.simObserveRead d.oracle code ss
          let os1 := readsProg d.oracle code os
          have hpatch1 : os1.patches = [] := by rw [readsProg_patches, hpatch]
          let vMod := (progRun d.oracle (Env.verify (pubOf d0 sub))).1
          by_cases hdis : rustVerdict d.oracle sub ≠ (vMod && adm sub)
          · left
            dsimp only [DisagreeSymAt, inlineFree, untagCtx, modelSubs]
            have hex1 := externalReal_run_eq_observe RP.base .requester code wst d.oracle
            have hex2 := externalReal_run_eq_observe RP.base (.verifier 0)
              (Env.verify (pubOf d0 ((externalReal RP.base .requester code wst).run d.oracle).1.1))
              ((externalReal RP.base .requester code wst).run d.oracle).1.2 d.oracle
            refine ⟨sub, vMod, ?_, hdis⟩
            rw [hex2.1, hex1.1]
            exact List.mem_cons_self
          · push_neg at hdis
            have hne' :
                (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins) F1
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (next (vMod && adm sub)) () st i (j + 1) o).run d.oracle ≠
                (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins) F0
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (next (vMod && adm sub)) () st i (j + 1) o).run d.oracle := by
              intro heq; apply hne
              simp only [fnGame, run_bind, Trace.run, hlift, hdis]; rw [heq]
            let wst2 := observeProg RP.base.observeRead d.oracle (Env.verify (pubOf d0 sub)) wst1
            let ss2 := observeProg RP.base.simObserveRead d.oracle (Env.verify (pubOf d0 sub)) ss1
            let ext1 := external RP.base .requester (.done (pubOf d0 sub)) wst1 ss1
            let ext2 := external RP.base (.verifier j) (Env.verify (pubOf d0 sub)) wst1 ss1
            have hemb1 := runFrom_embed d.oracle ext1 os1 hpatch1
            have hemb2 := runFrom_embed d.oracle ext2 ((embed ext1).runFrom d.oracle os1).final hemb1.2.2
            have hexV := external_run_fst RP.base (.verifier j) (Env.verify (pubOf d0 sub)) wst1 ss1 d.oracle
            have hexVR := externalReal_run_eq_observe RP.base (.verifier j) (Env.verify (pubOf d0 sub)) wst1 d.oracle
            have hst2 : ((ext2.run d.oracle).1.2.1).nonces = st := by
              rw [hexV.2, hexVR.2, observeProg_nonces, observeProg_nonces, hst]
            rcases ih (vMod && adm sub) st (ext2.run d.oracle).1.2.1 (ext2.run d.oracle).1.2.2
                i (j + 1) o o' q2 k' rem
                ((embed ext2).runFrom d.oracle ((embed ext1).runFrom d.oracle os1).final).final
                hst2 hemb2.2.2 (hnext (vMod && adm sub)) htag hne' with
                hDis | ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', hsel, hall, hpole⟩
            · left
              dsimp only [DisagreeSymAt, inlineFree, untagCtx, modelSubs]
              have hex1 := externalReal_run_eq_observe RP.base .requester code wst d.oracle
              have hex2 := externalReal_run_eq_observe RP.base (.verifier 0)
                (Env.verify (pubOf d0 ((externalReal RP.base .requester code wst).run d.oracle).1.1))
                ((externalReal RP.base .requester code wst).run d.oracle).1.2 d.oracle
              have hwst2Eq : ((externalReal RP.base (.verifier 0)
                  (Env.verify (pubOf d0 ((externalReal RP.base .requester code wst).run d.oracle).1.1))
                  ((externalReal RP.base .requester code wst).run d.oracle).1.2).run d.oracle).1.2 =
                  (ext2.run d.oracle).1.2.1 := by
                rw [hex2.2, hex1.1, hex1.2, hexV.2, hexVR.2]
              rcases hDis with ⟨s', v', hm', hd'⟩
              refine ⟨s', v', List.mem_cons_of_mem _ ?_, hd'⟩
              rw [hwst2Eq, hex2.1, hex1.1]
              exact hm'
            · right
              refine ⟨kSel, hik, hkr, r, del, nxt, st', ss', j', o'', ?_, hall, hpole⟩
              dsimp only [inlineFree, untagCtx, toModel]
              rw [seek_askProg RP Env (fun _ => .real) kSel d code _ () wst ss i j o' os hpatch]
              simp only [seek, runFrom_bind, PTrace.runFrom]
              have he1res : ((embed ext1).runFrom d.oracle os1).result = (pubOf d0 sub, wst1, ss1) := by
                rw [hemb1.1]; rfl
              rw [he1res]
              have he2v : ((embed ext2).runFrom d.oracle ((embed ext1).runFrom d.oracle os1).final).result.1 = vMod := by
                rw [hemb2.1, hexV.1, hexVR.1]
              have he2st : ((embed ext2).runFrom d.oracle ((embed ext1).runFrom d.oracle os1).final).result.2.1 =
                  (ext2.run d.oracle).1.2.1 := by rw [hemb2.1]
              have he2ss : ((embed ext2).runFrom d.oracle ((embed ext1).runFrom d.oracle os1).final).result.2.2 =
                  (ext2.run d.oracle).1.2.2 := by rw [hemb2.1]
              rw [he2v, he2st, he2ss]
              exact hsel
  | call r deliver next ih =>
      intro st wst ss i j o o' q k rem os hst hpatch hB htag hne
      cases rem with
      | zero => exact False.elim hB
      | succ rem' =>
          by_cases hall : Allowed (Multi.schedulePolicy rows entry) r
          · have hallDec : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true :=
              decide_eq_true hall
            let z1 := F1 r d.oracle (d.samplerCoins i).realCoins st
            let z0 := F0 r d.oracle (d.samplerCoins i).realCoins st
            by_cases hzeq : z1 = z0
            · have hne' :
                  (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins) F1
                    (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                    (next (if deliver then some z0.1 else none)) () z0.2 (i + 1) j o).run d.oracle ≠
                  (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                    (fun sd : MultiTable.Seed rows => sd.realCoins) F0
                    (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                    (next (if deliver then some z0.1 else none)) () z0.2 (i + 1) j o).run d.oracle := by
                intro heq; apply hne
                simp only [fnGame, Trace.run, hallDec, ↓reduceIte]
                have h1 : F1 r d.oracle (d.samplerCoins i).realCoins st = z0 := hzeq
                rw [h1]
                exact congrArg (fun p => (p.1, _ :: _ :: _ :: p.2)) heq
              have hccR : ((checkedCallReal RP.base d i () r wst).run d.oracle).1.1 = z0.1.map Prod.fst ∧
                  ((checkedCallReal RP.base d i () r wst).run d.oracle).1.2.nonces = z0.2 := by
                have hph := multiTable_phaseCall_eq_Fmodel rows fallback entry side initial simInitial
                  cost charges serialize exposed d i () r wst
                rw [hst] at hph
                simpa only [checkedCallReal, hallDec, ↓reduceIte, Trace.run, run_bind] using hph
              have hcc := checkedCall_real_fst RP.base d i () r wst ss
              have htag0 : TaggedCoins tagFn (d.samplerCoins i).realCoins := by
                simpa only [Nat.add_zero] using htag 0 (Nat.zero_lt_succ rem')
              have hretag : (z0.1.map Prod.fst).map (fun w => (w, tagFn w.usedKey)) = z0.1 :=
                Fmodel_reply_retag rows fallback entry serialize tagFn r d.oracle
                  (d.samplerCoins i).realCoins st htag0
              have hargEq :
                  (if deliver then some ((checkedCallReal RP.base d i () r wst).run d.oracle).1.1 else none).map
                    (Option.map (fun w => (w, tagFn w.usedKey))) =
                  if deliver then some z0.1 else none := by
                cases deliver
                · rfl
                · simp only [↓reduceIte, Option.map_some, hccR.1, hretag]
              let cc := checkedCall RP.base .real d i () r wst ss
              have hemb := runFrom_embed d.oracle cc os hpatch
              have hstNext : (cc.run d.oracle).1.2.1.nonces = z0.2 := by
                rw [hcc.2, hccR.2]
              have htag' : ∀ t < rem', TaggedCoins tagFn (d.samplerCoins (i + 1 + t)).realCoins := by
                intro t ht
                have := htag (t + 1) (Nat.add_lt_add_right ht 1)
                simpa only [Nat.add_assoc, Nat.add_comm 1 t] using this
              rcases ih (if deliver then some z0.1 else none) z0.2 (cc.run d.oracle).1.2.1
                  (cc.run d.oracle).1.2.2 (i + 1) j o o' q k rem'
                  ((embed cc).runFrom d.oracle os).final hstNext hemb.2.2
                  (hB (if deliver then some z0.1 else none)) htag' hne' with
                  hDis | ⟨kSel, hik, hkr, r', del', nxt', st', ss', j', o'', hsel, hall', hpole'⟩
              · left
                dsimp only [DisagreeSymAt, inlineFree, untagCtx, modelSubs]
                rw [hargEq, ← hcc.2]
                exact hDis
              · right
                have him : i ≠ kSel := by omega
                refine ⟨kSel, by omega, by omega, r', del', nxt', st', ss', j', o'', ?_, hall', hpole'⟩
                dsimp only [inlineFree, untagCtx, toModel]
                simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
                have hres1 : ((embed cc).runFrom d.oracle os).result.1 =
                    ((checkedCallReal RP.base d i () r wst).run d.oracle).1.1 := by
                  rw [hemb.1, hcc.1]
                have hres21 : ((embed cc).runFrom d.oracle os).result.2.1 = (cc.run d.oracle).1.2.1 := by
                  rw [hemb.1]
                have hres22 : ((embed cc).runFrom d.oracle os).result.2.2 = (cc.run d.oracle).1.2.2 := by
                  rw [hemb.1]
                rw [hres1, hres21, hres22, hargEq]
                exact hsel
            · right
              rcases FmodelAllSlots_eq_or_poleTrace rows fallback entry distinct serialize hearly hsuff
                  r hall d.oracle (d.samplerCoins i).realCoins st wst.history with heq | hpole
              · exact absurd heq hzeq
              · refine ⟨i, le_rfl, by omega, r, deliver,
                  (fun y => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
                    (untagCtx tagFn (inlineFree (fun _ _ => ()) own (next (y.map (Option.map (fun w => (w, tagFn w.usedKey))))) () o))),
                  wst, ss, j, o', ?_, hall, ?_⟩
                · simp only [inlineFree, untagCtx, toModel, seek, ↓reduceIte, PTrace.runFrom]
                · rw [← hst] at hpole
                  exact hpole
          · have hallDec : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = false :=
              decide_eq_false hall
            have hne' :
                (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins) F1
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (next (if deliver then some none else none)) () st (i + 1) j o).run d.oracle ≠
                (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins) F0
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (next (if deliver then some none else none)) () st (i + 1) j o).run d.oracle := by
              intro heq; apply hne
              simp only [fnGame, Trace.run, hallDec, Bool.false_eq_true, ↓reduceIte]
              rw [heq]
            let cc := checkedCall RP.base .real d i () r wst ss
            have hemb := runFrom_embed d.oracle cc os hpatch
            have hccVal : (cc.run d.oracle).1 = (none, wst, ss) := by
              simp only [cc, checkedCall, hallDec, Bool.false_eq_true, ↓reduceIte, Trace.run]
            have hccRVal : ((checkedCallReal RP.base d i () r wst).run d.oracle).1 = (none, wst) := by
              simp only [checkedCallReal, hallDec, Bool.false_eq_true, ↓reduceIte, Trace.run]
            have hargEq :
                (if deliver then some (none : Reply RplWire) else none).map
                  (Option.map (fun w => (w, tagFn w.usedKey))) =
                if deliver then some (none : Reply WireI) else none := by
              cases deliver <;> rfl
            have htag' : ∀ t < rem', TaggedCoins tagFn (d.samplerCoins (i + 1 + t)).realCoins := by
              intro t ht
              have := htag (t + 1) (Nat.add_lt_add_right ht 1)
              simpa only [Nat.add_assoc, Nat.add_comm 1 t] using this
            rcases ih (if deliver then some none else none) st wst ss (i + 1) j o o' q k rem'
                ((embed cc).runFrom d.oracle os).final hst hemb.2.2
                (hB (if deliver then some none else none)) htag' hne' with
                hDis | ⟨kSel, hik, hkr, r', del', nxt', st', ss', j', o'', hsel, hall', hpole'⟩
            · left
              dsimp only [DisagreeSymAt, inlineFree, untagCtx, modelSubs]
              rw [hccRVal, hargEq]
              exact hDis
            · right
              have him : i ≠ kSel := by omega
              refine ⟨kSel, by omega, by omega, r', del', nxt', st', ss', j', o'', ?_, hall', hpole'⟩
              dsimp only [inlineFree, untagCtx, toModel]
              simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
              rw [hemb.1, hccVal, hargEq]
              exact hsel

/-- Log-level divergence on `fnGame`: on any `s`-tagged draw `d`, if `fnLog` with
`FmodelAllSlots` differs from `fnLog` with `Fmodel`, then either `DisagreeSym` holds on
`Cctx_s` or `TablePoleAt` holds at some honest call `kF : Fin b.calls` on `Cmod_s`. -/
theorem fnLog_FmodelAllSlots_diverge_imp_disagreeSym_or_pole
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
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
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (htag : ∀ i < b.calls, TaggedCoins tagFn (d.samplerCoins i).realCoins) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d ≠
      fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d →
    DisagreeSym RP.base Env (pubOf d0) adm rustVerdict () Cctx_s d ∨
    ∃ kF : Fin b.calls,
      TablePoleAt rows fallback entry side initial simInitial cost charges serialize exposed
        Env Cmod_s kF d := by
  intro RP Env A_s Cctx_s Cmod_s hlogNe
  have hrunNe :
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d A () initial.nonces 0 0 0).run d.oracle ≠
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d A () initial.nonces 0 0 0).run d.oracle := by
    intro h; exact hlogNe (congrArg Prod.snd h)
  have hCctxEq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A () 0) :=
    inlineFree_ctxToOwn (fun _ _ => ()) ownTriv _ () 0
  rcases fnGame_diverge_core rows fallback entry distinct side initial simInitial cost charges
      serialize exposed D d0 own tagFn hearly hsuff d A initial.nonces initial simInitial
      0 0 0 0 b.work b.submissions b.calls OracleState.empty rfl rfl hA
      (by intro t ht; simpa only [Nat.zero_add] using htag t ht) hrunNe with
      hDis | ⟨kSel, _, hklt, r, del, nxt, st', ss', j', o'', hsel, hall, hpole⟩
  · left
    change DisagreeSymAt RP.base Env (pubOf d0) adm rustVerdict d Cctx_s () initial 0
    rw [hCctxEq]; exact hDis
  · right
    refine ⟨⟨kSel, by omega⟩, r, del, nxt, st', ss', j', o'', ?_, hall, hpole⟩
    dsimp only [Cmod_s]
    rw [hCctxEq]
    exact hsel

/-- Abstract-table redirect-resistance theorem for `FmodelAllSlots` (corrected all-slots model
call) at any single carrier `dom ⊇ idxTableCarrier ... A`: total error equals the `Fmodel`
bound plus `(b.calls : ℚ) * Kpole b` (with zero double-counting of `DisagreeSym`). -/
theorem redirect_resistance_idx_final_table_allSlots_of_dom
    {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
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
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 +
      1 / (2 : ℚ)^126 + errIdx b.calls + (b.calls : ℚ) * Kpole b +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Ev1 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
    fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d)
  have hEv1 : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed (MultiTable.protocols rows)),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin b.calls, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin b.calls, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev1 d1 ↔ Ev1 d2) :=
    fun d1 d2 hor _ hrc _ =>
      fnLog_idxRedirectContract_iff_of_realCoins RP.base.publicOf RP.base.allowed
        RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0) rustVerdict own
        realSourceParser initial.nonces () b A hA d1 d2 hor hrc
  have hstep1 := lawInd_mass_wallet_le_permMean_tag (MultiTable.protocols rows) dom b.calls rest Ev1 hEv1
  have hstep2 : ∀ s : Equiv.Perm State,
      (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev1 ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      (b.calls : ℚ) * Kpole b +
      mean (fun c' : Bank.Coins =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
          (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
            (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) := by
    intro s
    let side_s := sideTag side s
    let RP_s := MultiTable.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
    let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
    have hdom_s :
        rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
          D rustParser pad rest b
          (toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (inlineFree (fun _ _ => ()) ownTriv A_s () 0)) ⊆ dom := fun x hx =>
      hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
    have hCctx_s : CtxInClass b Cctx_s :=
      ctxCampBounded_inlineFree (fun _ _ => ()) ownTriv A_s b.work b.submissions b.calls () 0
        (untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b () A hA)
    have hCmod_s : InClass b Cmod_s := inClass_toModel (pubOf d0) adm b Cctx_s hCctx_s
    have hModel := redirect_resistance_table_of_avgDom_first rows fallback entry side_s
      initial simInitial cost charges serialize exposed D rustParser pad x0
      (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok)
      (1 / (2 : ℚ)^126) (by positivity)
      (extFast_avgDominates (ManySpend.RplPrem.toInput rustParser) D interp hok)
      rest b dom Cmod_s
      distinct hrowsTag hpos hw hs hc hm hinit hCmod_s hdom_s
    have hPole := tablePole_union_mass_le rows fallback entry distinct side_s initial simInitial
      cost charges serialize exposed D rustParser pad rest b dom Cmod_s hCmod_s hdom_s
    by_cases hBox : ClaimsBoxOK
    · have hInert := multiTable_observeInert rows fallback entry side_s initial simInitial
        cost charges serialize exposed
      have hDis := disagreeSym_mass_le_rust rows fallback entry side_s initial simInitial
        cost charges serialize exposed D d0 pad rest b dom Cctx_s
        ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
        hBox hw hs hc hCctx_s hdom_s
      let UnionEv : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
        fun d =>
          RedirectContract RP_s.base realSourceParser
            ((HonestCall.execution RP_s.base Env .real () Cmod_s d).2) ∨
          DisagreeSym RP_s.base Env (pubOf d0) adm rustVerdict () Cctx_s d ∨
          ∃ kF : Fin b.calls,
            TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
              Env Cmod_s kF d
      have hEv_le_union :
          lawB_s.mass Ev1 ≤ lawB_s.mass UnionEv := by
        have hEqTag :
            lawB_s.mass (fun d => Ev1 d ∧ ∀ i < b.calls,
              TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins) =
            lawB_s.mass Ev1 :=
          (lawInd_mass_eq_of_tagged (MultiTable.protocols rows) dom b.calls rest s wallet_product
            Ev1 (fun d => Ev1 d ∧ ∀ i < b.calls,
              TaggedCoins (fun x => (tag s x).val) (d.samplerCoins i).realCoins)
            (fun d htag => ⟨fun h => ⟨h, htag⟩, fun h => h.1⟩)).symm
        rw [← hEqTag]
        refine law_mass_mono lawB_s _ _ (fun d ⟨hEv1d, htag⟩ => ?_)
        by_cases hlogEq :
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (FmodelAllSlots rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d =
            fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fmodel rows fallback entry serialize)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d
        · have hEv0d : IdxRedirectContract realSourceParser
              (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                (fun sd : MultiTable.Seed rows => sd.realCoins)
                (Fmodel rows fallback entry serialize)
                (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A d) := by
            rw [← hlogEq]; exact hEv1d
          have hOwn : RedirectContract RP_s.base realSourceParser
              (ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv () A_s d) :=
            (fnGame_redirectContract_iff_ownRealLog_untag rows fallback entry side_s initial simInitial
              cost charges serialize exposed realSourceParser (fun x => (tag s x).val) (fun _ _ => ())
              (pubOfIdx d0) rustVerdict own ownTriv b A hA d htag).mp hEv0d
          have hCtx : RedirectContract RP_s.base realSourceParser
              (ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict () Cctx_s d) := by
            have hOwnCtx :
                ownRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv () A_s d =
                ctxRealLog RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict () Cctx_s d := by
              dsimp only [ownRealLog, ctxRealLog, A_s, Cctx_s, untag]
              rw [inlineFree_ctxToOwn]
              exact congrArg (fun t => (t.run d.oracle).2)
                (ownGame_ctxToOwn RP_s.base (fun _ _ => ()) (pubOf d0) rustVerdict ownTriv d _ () initial 0 0 0)
            rw [← hOwnCtx]; exact hOwn
          rcases redirectContract_ctx_imp_model_or_disagreeSym RP_s.base hInert Env realSourceParser
              (pubOf d0) adm rustVerdict () Cctx_s d hCtx with hM | hD
          · exact Or.inl hM
          · exact Or.inr (Or.inl hD)
        · rcases fnLog_FmodelAllSlots_diverge_imp_disagreeSym_or_pole rows fallback entry distinct
              side_s initial simInitial cost charges serialize exposed D d0 own
              (fun x => (tag s x).val) hearly hsuff b A hA d htag hlogEq with hD | hP
          · exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr hP)
      let E_m : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
        fun d => RedirectContract RP_s.base realSourceParser
          ((HonestCall.execution RP_s.base Env .real () Cmod_s d).2)
      let E_d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
        DisagreeSym RP_s.base Env (pubOf d0) adm rustVerdict () Cctx_s
      let E_p : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows) → Prop :=
        fun d => ∃ kF : Fin b.calls,
          TablePoleAt rows fallback entry side_s initial simInitial cost charges serialize exposed
            Env Cmod_s kF d
      have hunion_le :
          lawB_s.mass UnionEv ≤ lawB_s.mass E_m + lawB_s.mass E_d + lawB_s.mass E_p :=
        law_mass_or3_le lawB_s E_m E_d E_p
      have hHalf :
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 =
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 := by ring
      have hM : lawB_s.mass E_m ≤
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 + 1 / (2 : ℚ)^126 +
          mean (fun c' : Bank.Coins =>
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
              (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))) := by
        dsimp only [realLog] at hModel
        change lawB_s.mass E_m ≤ _ + _ + _ at hModel ⊢
        linarith [hModel]
      have hD : lawB_s.mass E_d ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := hDis
      have hP : lawB_s.mass E_p ≤ (b.calls : ℚ) * Kpole b := hPole
      linarith [hEv_le_union, hunion_le, hM, hD, hP, hHalf]
    · have hzero : lawB_s.mass Ev1 = 0 :=
        law_mass_eq_zero_of_false lawB_s Ev1 (fun d =>
          not_idxRedirectContract_fnLog_of_false RP.base.publicOf RP.base.allowed
            RP.base.allowedDecidable (fun sd : MultiTable.Seed rows => sd.realCoins)
            (FmodelAllSlots rows fallback entry serialize) (fun _ _ => ()) (pubOfIdx d0)
            rustVerdict own realSourceParser initial.nonces () A d
            (fun sub => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox sub d.oracle))
      have hModelNN : 0 ≤ lawB_s.mass (fun d => RedirectContract RP_s.base realSourceParser
          (realLog RP_s Env () Cmod_s d)) :=
        law_mass_nonneg lawB_s _
      have hErrNN : (0 : ℚ) ≤ ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 := by
        positivity
      have hPoleNN : (0 : ℚ) ≤ (b.calls : ℚ) * Kpole b :=
        mul_nonneg (Nat.cast_nonneg _) (Kpole_nonneg b)
      have hHalf :
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 =
          ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 := by ring
      linarith
  have hmean :
      permMean (fun s : Equiv.Perm State =>
        (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
          (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev1) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
      (b.calls : ℚ) * Kpole b +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
    calc permMean (fun s =>
            (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
              (PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) (wallet_keysTag s))).mass Ev1)
        ≤ permMean (fun s =>
            (((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^100 + 1 / (2 : ℚ)^126 +
              (b.calls : ℚ) * Kpole b) +
            mean (fun c' : Bank.Coins =>
              let side_s := sideTag side s
              let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
          permMean_mono (fun s => by linarith [hstep2 s])
      _ = _ := by
          rw [permMean_add, permMean_const]
  linarith

end GameDiverge

#check @FmodelAllSlots_eq_or_poleTrace
#check @fnLog_FmodelAllSlots_diverge_imp_disagreeSym_or_pole
#check @redirect_resistance_idx_final_table_allSlots_of_dom
#print axioms FmodelAllSlots_eq_or_poleTrace
#print axioms fnLog_FmodelAllSlots_diverge_imp_disagreeSym_or_pole
#print axioms redirect_resistance_idx_final_table_allSlots_of_dom

end AspisRREmit
