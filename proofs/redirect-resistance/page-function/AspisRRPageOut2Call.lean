import AspisRRPageOutCore
import AspisRRPageOut2QClass
import AspisRRPageOut2Sim

/-!
# AspisRRPageOut2Call — Generic Parameterized `pageOutMaskWrap2` & `CallerLiveBelow` Bound
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2Call

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.TableRoot AspisRR.TableGlue AspisRR.TableEnv AspisRREnv
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealNativeDead
open AspisRR.RealKSBridge (verifyI)
open AspisRR.RoundKSW4
open AspisRR.BlitzBoundary AspisRR.RustGame
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage
open AspisRRPageOut
open AspisRRPageOut2QClass (isNonDead)
open AspisRRPageOut2Sim (callerLive CallerLiveBelow)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

private abbrev RplWire := ManySpend2.AspisPublication.Publication


/-! ## 2. Parameterized Wrapper `pageOutMaskWrap2` & `LogsMatch` Equivalence -/

/-- Parameterized version of `pageOutMaskWrap` taking any post-retry `HonestCall.Program`
`postProg c w`. -/
def pageOutMaskWrap2 {W UA : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA) :
    OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit →
    Nat → UA →
    OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit
  | .stop b, _, _ => .stop b
  | .ask q next, idx, u =>
      .ask q (fun a => pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext (next a) idx u)
  | .call r deliver next, idx, u =>
      if @decide (allowed () r) (allowedDec () r) then
        .call r true (fun optRep =>
          let rep : Reply WireI := match optRep with | some rep => rep | none => none
          let rC := min (rngCap idx) aC
          let sC := storeCapFrom ioOk ioNext 8 u
          let visCore : Reply WireI := truncateReply (min rC sC) rep
          let u' : UA := nextAvailState ioNext rC sC rep u
          match visCore with
          | none =>
              pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext
                (next (if deliver then some none else none)) (idx + 1) u'
          | some w =>
              let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
              let c := schedule[j.val]'j.isLt
              inlineProgFuel none pubFinishQueriesCore (postProg c w)
                (fun visPage =>
                  pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext
                    (next (if deliver then some visPage else none)) (idx + 1) u'))
      else
        .call r deliver (fun rep =>
          pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext (next rep) idx u)
  | .prove x w next, idx, u =>
      .prove x w (fun rep =>
        pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext (next rep) idx u)
  | .submit code next, idx, u =>
      .submit code (fun v =>
        pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext (next v) idx u)
  | .advance proposed next, idx, u =>
      .advance proposed
        (pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext next idx u)

theorem pageOutMaskWrap2_bounded {W UA : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI)) :
    ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n idx : Nat) (u : UA),
      OwnCampBounded own q k n C →
      OwnCampBounded own (q + pubFinishQueriesCore * n) k n
        (pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext C idx u)
  | .stop _, _, _, _, _, _, _ => trivial
  | .ask _ next, q, k, n, idx, u, h => by
      cases q with
      | zero => exact False.elim h
      | succ q' =>
        have hEq : (q' + 1) + pubFinishQueriesCore * n = (q' + pubFinishQueriesCore * n) + 1 := by omega
        rw [hEq]
        intro a
        exact pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
          (next a) q' k n idx u (h a)
  | .call r deliver next, q, k, n, idx, u, h => by
      cases n with
      | zero => exact False.elim h
      | succ n' =>
        unfold pageOutMaskWrap2
        split
        · intro optRep
          dsimp only
          have hStep : q + pubFinishQueriesCore * (n' + 1) =
              (q + pubFinishQueriesCore * n') + pubFinishQueriesCore := by
            rw [Nat.mul_succ]; omega
          cases truncateReply (min (min (rngCap idx) aC) (storeCapFrom ioOk ioNext 8 u))
              (match optRep with | some rep => rep | none => none) with
          | none =>
            exact ownCampBounded_mono_work own _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ n')) q)
              (pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
                (next (if deliver then some none else none)) q k n' (idx + 1) _ (h _))
          | some w =>
            rw [hStep]
            exact inlineProgFuel_bounded own none pubFinishQueriesCore
              (postProg (schedule[(Multi.lookup (compiledRows schedule) fallback r.publicInput).val]'(Multi.lookup (compiledRows schedule) fallback r.publicInput).isLt) w)
              _ (q + pubFinishQueriesCore * n') k n' (fun visPage =>
                pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
                  (next (if deliver then some visPage else none)) q k n' (idx + 1) _ (h _))
        · intro rep
          exact ownCampBounded_mono_work own _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ n')) q)
            (pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
              (next rep) q k n' idx u (h rep))
  | .prove _ _ next, q, k, n, idx, u, h => by
      rcases h with ⟨q1, q2, hle, hown, hnext⟩
      exact ⟨q1, q2 + pubFinishQueriesCore * n, by omega, hown, fun rep =>
        pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
          (next rep) q2 k n idx u (hnext rep)⟩
  | .submit _ next, q, k, n, idx, u, h => by
      cases k with
      | zero => exact False.elim h
      | succ k' =>
        rcases h with ⟨q1, q2, hle, hcode, hnext⟩
        exact ⟨q1, q2 + pubFinishQueriesCore * n, by omega, hcode, fun v =>
          pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
            (next v) q2 k' n idx u (hnext v)⟩
  | .advance _ next, q, k, n, idx, u, h =>
      pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
        next q k n idx u h

theorem pageOutMaskWrap2_inClass {W UA : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (idx : Nat) (u : UA)
    (hC : OwnInClass own b C) :
    OwnInClass own (pageOutBudget b)
      (pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext C idx u) :=
  pageOutMaskWrap2_bounded postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext own
    C b.work b.submissions b.calls idx u hC


/-! ## 3. Parameterized `CallerLiveBelow` Bound (`b.work + kLive * b.calls`) -/

/-- Campaign-level fuel-bounded program inlining (mirrors `inlineProgFuel` on `OwnCampaign`). -/
def campInlineProgFuel {Public W Request Publication Q A Ctx R : Type}
    (fallbackVal : R) :
    Nat → HonestCall.Program Q A R →
    (R → Campaign Public W Request Publication Q A Ctx) →
    Campaign Public W Request Publication Q A Ctx
  | _, .done r, cont => cont r
  | 0, .ask _ _, cont => cont fallbackVal
  | fuel + 1, .ask q next, cont =>
      .ask q (fun a => campInlineProgFuel fallbackVal fuel (next a) cont)

/-- CtxCampaign-level fuel-bounded program inlining. -/
def ctxInlineProgFuel {Public Request Publication Sub Q A Ctx R : Type}
    (fallbackVal : R) :
    Nat → HonestCall.Program Q A R →
    (R → CtxCampaign Public Request Publication Sub Q A Ctx) →
    CtxCampaign Public Request Publication Sub Q A Ctx
  | _, .done r, cont => cont r
  | 0, .ask _ _, cont => cont fallbackVal
  | fuel + 1, .ask q next, cont =>
      .ask q (fun a => ctxInlineProgFuel fallbackVal fuel (next a) cont)

private theorem inlineFree_inlineProgFuel {Public W Request Publication Sub Q A Ctx R : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → OwnCampaign Public W Request Publication Sub Q A Ctx)
      (c : Ctx) (o : Nat),
      inlineFree contextStep own (inlineProgFuel fallbackVal fuel p cont) c o =
        ctxInlineProgFuel fallbackVal fuel p (fun r => inlineFree contextStep own (cont r) c o)
  | fuel, .done _, _, _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _, _, _ => rfl
  | fuel + 1, .ask q next, cont, c, o => by
    simp only [inlineProgFuel, inlineFree, ctxInlineProgFuel]
    congr 1; funext a
    exact inlineFree_inlineProgFuel contextStep own fallbackVal fuel (next a) cont c o

private theorem untagCtx_ctxInlineProgFuel {Sub Ctx R : Type}
    (tag : State → Nat) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (ctxInlineProgFuel fallbackVal fuel p cont) =
        ctxInlineProgFuel fallbackVal fuel p (fun r => untagCtx tag (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, untagCtx]
    congr 1; funext a
    exact untagCtx_ctxInlineProgFuel tag fallbackVal fuel (next a) cont

private theorem inlineFree_ctxToOwn {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext a
    exact inlineFree_ctxToOwn contextStep own (next a) c o
  | .call r deliver next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext y
    exact inlineFree_ctxToOwn contextStep own (next y) c o
  | .submit code next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext v
    exact inlineFree_ctxToOwn contextStep own (next v) c o
  | .advance prop next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1
    exact inlineFree_ctxToOwn contextStep own next (contextStep c prop) o

private theorem toModel_ctxInlineProgFuel {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (ctxInlineProgFuel fallbackVal fuel p cont) =
        campInlineProgFuel fallbackVal fuel p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, toModel, campInlineProgFuel]
    congr 1; funext a
    exact toModel_ctxInlineProgFuel pubOf adm fallbackVal fuel (next a) cont

private theorem toModel_inlineCtxProg {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) :
    ∀ (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (inlineCtxProg p cont) =
        askProg p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, toModel, askProg]
    congr 1; funext a
    exact toModel_inlineCtxProg pubOf adm (next a) cont

private theorem untagCtx_inlineCtxProg {Sub Ctx R : Type}
    (tag : State → Nat) :
    ∀ (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (inlineCtxProg p cont) =
        inlineCtxProg p (fun r => untagCtx tag (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, untagCtx]
    congr 1; funext a
    exact untagCtx_inlineCtxProg tag (next a) cont

/-- Structural non-dead caller-query bound on a `Campaign`, supporting inlined `askBlock`
programs whose non-dead query count is bounded uniformly over all oracles `H`. -/
inductive LiveCamp {Public W Request Publication Ctx : Type} :
    Nat → Campaign Public W Request Publication Bytes State Ctx → Prop
  | stop (q : Nat) (b : Bool) : LiveCamp q (.stop b)
  | ask (q : Nat) (qry : Bytes) (next : State → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ a, LiveCamp q (next a)) →
      LiveCamp (q + 1) (.ask qry next)
  | askBlock {R : Type} (q k fuel : Nat) (fallbackVal : R)
      (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ H : Bytes → State, progCountQueries H isNonDead p ≤ k) →
      (∀ r, LiveCamp q (cont r)) →
      LiveCamp (q + k) (campInlineProgFuel fallbackVal fuel p cont)
  | call (q : Nat) (r : Request) (deliver : Bool)
      (next : Option (Reply Publication) → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ y, LiveCamp q (next y)) →
      LiveCamp q (.call r deliver next)
  | submitDone (q : Nat) (pub : Publication)
      (next : Bool → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ v, LiveCamp q (next v)) →
      LiveCamp q (.submit (.done pub) next)
  | advance (q : Nat) (prop : Ctx)
      (next : Campaign Public W Request Publication Bytes State Ctx) :
      LiveCamp q next →
      LiveCamp q (.advance prop next)
  | mono {q1 q2 : Nat} {C : Campaign Public W Request Publication Bytes State Ctx} :
      q1 ≤ q2 → LiveCamp q1 C → LiveCamp q2 C

private theorem liveCamp_askProg {Public W Request Publication Ctx R : Type} :
    ∀ {q1 q2 : Nat} (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public W Request Publication Bytes State Ctx),
      ProgReadsBounded q1 p →
      (∀ r, LiveCamp q2 (cont r)) →
      LiveCamp (q1 + q2) (askProg p cont)
  | q1, q2, .done r, cont, _, hcont =>
      LiveCamp.mono (Nat.le_add_left q2 q1) (hcont r)
  | 0, _, .ask _ _, _, hp, _ => False.elim hp
  | q1 + 1, q2, .ask q next, cont, hp, hcont => by
      have hEq : (q1 + 1) + q2 = (q1 + q2) + 1 := by omega
      rw [hEq]
      exact LiveCamp.ask (q1 + q2) q _ (fun a => liveCamp_askProg (next a) cont (hp a) hcont)

/-- `toModel ∘ inlineFree ownTriv ∘ untag ∘ pageOutMaskWrap2` satisfies `LiveCamp (b.work + kLive * b.calls)`
whenever `postProg` makes at most `kLive` non-dead queries on every oracle `H`. -/
theorem liveCamp_pageOutMaskWrap2 {W UA W' : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (kLive : Nat)
    (hpostLive : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      progCountQueries H isNonDead (postProg c w) ≤ kLive)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool) :
    ∀ (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n idx o : Nat) (u : UA),
      OwnCampBounded own q k n A →
      LiveCamp (q + kLive * n)
        (toModel (Witness := W') pubOf adm
          (untagCtx tagFn
            (inlineFree (fun _ _ => ()) own
              (pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext A idx u)
              () o)))
  | .stop bOut, q, _, n, _, _, _, _ => LiveCamp.stop (q + kLive * n) bOut
  | .ask qry next, q, k, n, idx, o, u, h => by
      cases q with
      | zero => exact False.elim h
      | succ q' =>
        have hEq : (q' + 1) + kLive * n = (q' + kLive * n) + 1 := by omega
        rw [hEq]
        exact LiveCamp.ask (q' + kLive * n) qry _ (fun a =>
          liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
            rngCap aC ioOk ioNext own tagFn pubOf adm (next a) q' k n idx o u (h a))
  | .call r deliver next, q, k, n, idx, o, u, h => by
      cases n with
      | zero => exact False.elim h
      | succ n' =>
        unfold pageOutMaskWrap2
        split
        · simp only [inlineFree, untagCtx, toModel]
          apply LiveCamp.call
          intro optRep
          split
          · exact LiveCamp.mono (Nat.add_le_add_left (Nat.mul_le_mul_left kLive (Nat.le_succ n')) q)
              (liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                rngCap aC ioOk ioNext own tagFn pubOf adm
                (next (if deliver then some none else none)) q k n' (idx + 1) o _ (h _))
          · rename_i w _
            let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
            let c := schedule[j.val]'j.isLt
            rw [inlineFree_inlineProgFuel, untagCtx_ctxInlineProgFuel, toModel_ctxInlineProgFuel]
            have hEq : q + kLive * (n' + 1) = (q + kLive * n') + kLive := by
              rw [Nat.mul_succ]; omega
            rw [hEq]
            exact LiveCamp.askBlock (q + kLive * n') kLive pubFinishQueriesCore none (postProg c w) _
              (hpostLive c w) (fun visPage =>
                liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                  rngCap aC ioOk ioNext own tagFn pubOf adm
                  (next (if deliver then some visPage else none)) q k n' (idx + 1) o _ (h _))
        · simp only [inlineFree, untagCtx, toModel]
          apply LiveCamp.call
          intro optRep
          exact LiveCamp.mono (Nat.add_le_add_left (Nat.mul_le_mul_left kLive (Nat.le_succ n')) q)
            (liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
              rngCap aC ioOk ioNext own tagFn pubOf adm (next _) q k n' idx o u (h _))
  | .prove x w next, q, k, n, idx, o, u, h => by
      rcases h with ⟨q1, q2, hle, hown, hnext⟩
      simp only [pageOutMaskWrap2, inlineFree]
      rw [untagCtx_inlineCtxProg, toModel_inlineCtxProg]
      exact LiveCamp.mono (by omega)
        (liveCamp_askProg (own o () x w) _ (hown o ()) (fun rep =>
          liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
            rngCap aC ioOk ioNext own tagFn pubOf adm (next rep) q2 k n idx (o + 1) u (hnext rep)))
  | .submit code next, q, k, n, idx, o, u, h => by
      cases k with
      | zero => exact False.elim h
      | succ k' =>
        rcases h with ⟨q1, q2, hle, hcode, hnext⟩
        simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel]
        exact LiveCamp.mono (by omega)
          (liveCamp_askProg code _ hcode (fun s =>
            LiveCamp.submitDone (q2 + kLive * n) (pubOf s) _ (fun v =>
              liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                rngCap aC ioOk ioNext own tagFn pubOf adm (next (v && adm s)) q2 k' n idx o u (hnext _))))
  | .advance prop next, q, k, n, idx, o, u, h => by
      simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel]
      exact LiveCamp.advance (q + kLive * n) prop _
        (liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
          rngCap aC ioOk ioNext own tagFn pubOf adm next q k n idx o u h)

/-! ### Linking `LiveCamp` to `CallerLiveBelow` on `coupledOf` -/

private def umLive {Public Request Publication Ctx : Type} :
    List (Entry Public Request Publication Bytes State Ctx × Option Nat) → Nat
  | [] => 0
  | (.read o q _, none) :: M =>
      (if (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q then 1 else 0) + umLive M
  | (.read _ _ _, some _) :: M => umLive M
  | (.event _, _) :: M => umLive M

private def jourLive {Public Request Publication Ctx : Type} :
    List (Entry Public Request Publication Bytes State Ctx) → Nat
  | [] => 0
  | .read o q _ :: J =>
      (if (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q then 1 else 0) + jourLive J
  | .event _ :: J => jourLive J

private theorem callerLive_append {Publication : Type}
    (L1 L2 : List (CEntry Publication Bytes State)) :
    callerLive (L1 ++ L2) = callerLive L1 + callerLive L2 := by
  induction L1 with
  | nil => simp [callerLive]
  | cons x L1 ih => cases x <;> simp [callerLive, ih, Nat.add_assoc]

private theorem callerLive_map_mapEntry {P1 P2 : Type} (f : P1 → P2)
    (L : List (CEntry P1 Bytes State)) :
    callerLive (L.map (mapEntry f)) = callerLive L := by
  induction L with
  | nil => rfl
  | cons x L ih => cases x <;> simp [mapEntry, callerLive, ih]

private theorem callerLive_map_ver {Publication : Type} (cur : List (Bytes × State)) :
    callerLive (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Bytes State)) = 0 := by
  induction cur with
  | nil => rfl
  | cons z cur ih => simp [callerLive, ih]

private theorem callerLive_cpEv {Public Request Publication Ctx : Type}
    (ev : Event Public Request Publication Ctx) (h : List Nat) (cur : List (Bytes × State)) :
    callerLive (cpEv emitC ev h cur).1 = 0 := by
  cases ev with
  | submitted j pub v =>
    simp only [cpEv]
    split
    · rfl
    · simp only [emitC, callerLive_append, callerLive_map_ver, callerLive]
  | _ => rfl

private theorem callerLive_cjour_emitC {Public Request Publication Ctx : Type}
    (M : List (Entry Public Request Publication Bytes State Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Bytes × State)),
      callerLive (cjour emitC M h cur).1 = umLive M := by
  induction M with
  | nil => intro _ _; rfl
  | cons x M ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none => simp only [cjour, umLive, callerLive, ih]
      | some _ => simp only [cjour, umLive]; exact ih _ _
    | event ev =>
      simp only [cjour, umLive, callerLive_append, callerLive_cpEv, ih, Nat.zero_add]

private theorem umLive_marked_le {Public Request Publication Ctx : Type} :
    ∀ (J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)),
      umLive (marked J) ≤ jourLive (entries J)
  | [] => Nat.le_refl 0
  | .inl e :: J => by
    have ih := umLive_marked_le J
    cases e with
    | read o q a =>
      simp only [marked, entries, jourLive]
      cases hitOwner J with
      | none => simp only [umLive]; omega
      | some _ => simp only [umLive]; omega
    | event ev =>
      simp only [marked, entries, umLive, jourLive]
      exact ih
  | .inr _ :: J => by
    simp only [marked, entries]
    exact umLive_marked_le J

private theorem jourLive_append {Public Request Publication Ctx : Type}
    (J1 J2 : List (Entry Public Request Publication Bytes State Ctx)) :
    jourLive (J1 ++ J2) = jourLive J1 + jourLive J2 := by
  induction J1 with
  | nil => simp [jourLive]
  | cons x J1 ih => cases x <;> simp [jourLive, ih, Nat.add_assoc]

private theorem entries_append {Public Request Publication Ctx : Type}
    (J1 J2 : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)) :
    entries (J1 ++ J2) = entries J1 ++ entries J2 := by
  induction J1 with
  | nil => rfl
  | cons x J1 ih => cases x <;> simp [entries, ih]

private theorem entries_hitList {Public Request Publication Ctx : Type}
    (ps : List (Bytes × State × Nat)) (o : Origin) (q : Bytes) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (hitList ps o q) = [] := by
  unfold hitList
  cases findPatch ps q <;> rfl

private theorem entries_map_inr {Public Request Publication Ctx : Type}
    (L : List (Aux Bytes State)) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (L.map Sum.inr) = [] := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem jourLive_embed_external_nonCaller
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (st : Store) (ss : SimStore) (s : OracleState Bytes State),
      jourLive (entries ((embed (external P o p st ss)).runFrom H s).journal) = 0
  | .done _, _, _, _ => rfl
  | .ask q next, st, ss, s => by
    change jourLive (entries ((PTrace.read o q (fun a =>
      embed (external P o (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only
    rw [entries, entries_append, entries_hitList, List.nil_append, jourLive]
    simp only [ho, false_and, ↓reduceIte, Nat.zero_add]
    exact jourLive_embed_external_nonCaller P o ho H (next _) _ _ _

private theorem jourLive_plift_nonCaller
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (s : OracleState Bytes State),
      jourLive (entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).journal) = 0
  | .done _, _ => rfl
  | .ask q next, s => by
    change jourLive (entries ((PTrace.read o q (fun a => plift o (next a))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only
    rw [entries, entries_append, entries_hitList, List.nil_append, jourLive]
    simp only [ho, false_and, ↓reduceIte, Nat.zero_add]
    exact jourLive_plift_nonCaller RP o ho H (next _) _

private theorem jourLive_pcheckedCall_sim
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Bytes → State) (s : OracleState Bytes State) :
    jourLive (entries ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) = 0 := by
  simp only [pcheckedCall]
  simp only [PTrace.runFrom, entries, jourLive]
  split
  · simp only [PTrace.runFrom, entries, jourLive, simPhaseCall]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append]
    simp only [PTrace.runFrom, entries, jourLive]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append]
    rw [jourLive_plift_nonCaller RP (.simulator i .sampler) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, entries, jourLive]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append]
    rw [jourLive_plift_nonCaller RP (.simulator i .code) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, entries, entries_append, entries_map_inr, List.nil_append, jourLive]
  · simp only [PTrace.runFrom, entries, jourLive]

private theorem jourLive_pscheduled_campInlineProgFuel
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public Witness Request Publication Bytes State Ctx)
      (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Bytes State)
      (qCont : Nat),
      (∀ (r : R) (st' : Store) (ss' : SimStore) (s' : OracleState Bytes State),
        jourLive (entries ((pscheduled RP E (fun _ => .simulated) d (cont r) c st' ss' i j o).runFrom H s').journal) ≤ qCont) →
      jourLive (entries ((pscheduled RP E (fun _ => .simulated) d
        (campInlineProgFuel fallbackVal fuel p cont) c st ss i j o).runFrom H s).journal) ≤
        progCountQueries (effective s.patches H) isNonDead p + qCont
  | _, .done r, cont, c, st, ss, i, j, o, s, qCont, hcont => by
      simp only [campInlineProgFuel, progCountQueries, Nat.zero_add]
      exact hcont r st ss s
  | 0, .ask q next, cont, c, st, ss, i, j, o, s, qCont, hcont => by
      simp only [campInlineProgFuel]
      exact le_trans (hcont fallbackVal st ss s) (Nat.le_add_left qCont _)
  | fuel + 1, .ask q next, cont, c, st, ss, i, j, o, s, qCont, hcont => by
      simp only [campInlineProgFuel, pscheduled]
      rw [runFrom_read_eq]
      dsimp only
      rw [entries, entries_append, entries_hitList, List.nil_append, jourLive]
      have hseg : (segOf Origin.requester).toSeg = .caller := rfl
      simp only [hseg, true_and]
      have hih := jourLive_pscheduled_campInlineProgFuel RP E d H fallbackVal fuel
        (next (effective s.patches H q)) cont c
        (RP.base.observeRead q (effective s.patches H q) st)
        (RP.base.simObserveRead q (effective s.patches H q) ss) i j o
        { s with reads := (q, .requester) :: s.reads } qCont hcont
      simp only [progCountQueries, isNonDead]
      have hpatch : effective ({ s with reads := (q, .requester) :: s.reads }).patches H =
          effective s.patches H := rfl
      rw [hpatch] at hih
      by_cases hq : DeadAddr NodeDec q
      · simp only [hq, not_true_eq_false, ↓reduceIte, Nat.zero_add] at hih ⊢
        exact hih
      · simp only [hq, not_false_eq_true, ↓reduceIte] at hih ⊢
        omega

private theorem jourLive_pscheduled_of_liveCamp
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    {qLive : Nat} {C : Campaign Public Witness Request Publication Bytes State Ctx}
    (hL : LiveCamp qLive C) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Bytes State),
      jourLive (entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) ≤ qLive := by
  induction hL with
  | stop q b =>
    intro _ _ _ _ _ _ _
    simp only [pscheduled, PTrace.runFrom, entries, jourLive]
    exact Nat.zero_le q
  | ask q qry next _ ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    rw [runFrom_read_eq]
    dsimp only
    rw [entries, entries_append, entries_hitList, List.nil_append, jourLive]
    have h1 := ih (effective s.patches H qry) c
      (RP.base.observeRead qry (effective s.patches H qry) st)
      (RP.base.simObserveRead qry (effective s.patches H qry) ss) i j o
      { s with reads := (qry, .requester) :: s.reads }
    split_ifs <;> omega
  | askBlock q k fuel fallbackVal p cont hp _ ih =>
    intro c st ss i j o s
    have h1 := jourLive_pscheduled_campInlineProgFuel RP E d H fallbackVal fuel p cont c st ss i j o s q
      (fun r st' ss' s' => ih r c st' ss' i j o s')
    have h2 := hp (effective s.patches H)
    omega
  | call q r deliver next _ ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append, jourLive_pcheckedCall_sim, Nat.zero_add]
    exact ih _ c _ _ (i + 1) j o _
  | submitDone q pub next _ ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append]
    simp only [external, embed, PTrace.runFrom, entries, jourLive, Nat.zero_add]
    rw [runFrom_bind]
    dsimp only
    rw [entries_append, jourLive_append,
      jourLive_embed_external_nonCaller RP.base (.verifier j) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, entries, jourLive]
    exact ih _ c _ _ i (j + 1) o _
  | advance q prop next _ ih =>
    intro c st ss i j o s
    simp only [pscheduled, PTrace.runFrom, entries, jourLive]
    exact ih _ st ss i j o s
  | mono hle _ ih =>
    intro c st ss i j o s
    exact le_trans (ih c st ss i j o s) hle

/-- **Master `CallerLiveBelow` Theorem**: for ANY post-retry program `postProg` with
`∀ c w H, progCountQueries H isNonDead (postProg c w) ≤ kLive`, the coupled campaign of
`toModel (pubOf d0) adm (inlineFree ... ownTriv (untag ... (pageOutMaskWrap2 postProg ... A)) () 0)`
satisfies `CallerLiveBelow D ... (b.work + kLive * b.calls)`. -/
theorem callerLiveBelow_pageOutMaskWrap2 {F E W UA : Type}
    [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (kLive : Nat)
    (hpostLive : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State),
      progCountQueries H isNonDead (postProg c w) ≤ kLive)
    (schedule : List CompiledPayment) (fallbackS : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool)
    (b : HonestCall.Budget) (u0 : UA)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let A' := pageOutMaskWrap2 postProg schedule fallbackS allowed allowedDec rngCap aC ioOk ioNext A 0 u0
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) pubOf adm Cctx_s
    CallerLiveBelow D
      (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () Cmod_s d))
      (b.work + kLive * b.calls) := by
  intro RPL Env A' A_s Cctx_s Cmod_s H
  rw [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) (fun _ => rfl) H]
  rw [callerLive_map_mapEntry]
  unfold coupledOf
  rw [coupleT_run Env.verify H]
  simp only [stopK, CProg.run, List.append_nil]
  rw [cjour_emitV_emitC RPL Env d H Cmod_s]
  rw [callerLive_cjour_emitC]
  refine le_trans (umLive_marked_le _) ?_
  have hCctx_eq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn (fun _ _ => ()) ownTriv _ () 0
  have hL : LiveCamp (b.work + kLive * b.calls) Cmod_s := by
    dsimp only [Cmod_s]
    rw [hCctx_eq]
    exact liveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallbackS allowed allowedDec
      rngCap aC ioOk ioNext own tagFn pubOf adm A b.work b.submissions b.calls 0 0 u0 hA
  exact jourLive_pscheduled_of_liveCamp RPL Env d H hL () RPL.base.initial RPL.base.simInitial 0 0 0 OracleState.empty

end AspisRRPageOut2Call
end
