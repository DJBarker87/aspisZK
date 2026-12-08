import FixStorePerCall
import FixStoreLaw

/-!
# FixStoreCampaign — General-Store, Per-Call-Availability Emitted Campaign Reduction

Bridges the generalized emitted Rust campaign observation `emittedQuickCampaignObsStore`
(arbitrary `S`, `s0 : S`, `stStore : StateOnlyMaskNonceStore S` satisfying `WalletStoreContract`,
per-call `avail`/`failure`, optional MED-2 `dupAbort`) to `reinsertDeadCalls C effLive 0`
of `pobservation (pexecution RPqAllSlots env .real () (skipDeadCalls effLive C 0) (permDraw n (livePerm effLive n) d))`
on every draw `d` satisfying `CampaignFresh (seen s0) n d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixStore

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  compactProofVecOfPublication PVSim.Prelude.reserve PTOP.R2L.Repair.modelNonceStore
  PTOP.R2L.FixStore.honestCallStore21

private abbrev Wire := ManySpend.AttSampler.Wire

private theorem runProgObsGen_true_answers {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (p : HonestCall.Program Q A R) :
    ∀ e ∈ (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) H true p).2, ∃ q a, e = .answer q a := by
  induction p with
  | done _ => intro e he; cases he
  | ask q next ih =>
    intro e he
    simp only [runProgObsGen, ↓reduceIte, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨q, H q, rfl⟩
    · exact ih (H q) e he'

private theorem runProgObsGen_false_nil {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (p : HonestCall.Program Q A R) :
    (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) H false p).2 = [] := by
  induction p with
  | done _ => rfl
  | ask q next ih =>
    simp only [runProgObsGen, Bool.false_eq_true, ↓reduceIte]
    exact ih (H q)

/-- Direct lemma: when attempt 0 has `avail 0 = fun _ => false`, the emitted Rust
retry entry immediately fails in `attempt_secrets` before touching the oracle or store. -/
theorem emittedRetryReplyAndStoreGen_avail0_false {S : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (avail : Fin 8 → Fin 16 → Bool)
    (hav0 : avail 0 = fun _ => false)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedRetryReplyAndStoreGen stStore chk pub compiled avail failure x H pc store =
      (none, store) := by
  have hprov := publication_provider_step_outcome platform avail failure wrap32 wrap64 row32 row64
  have h0 : ∃ os, getSecrets (coinsOf50 pc 0) (avail 0) = .error os := by
    rw [hav0]
    unfold getSecrets
    split
    · exact ⟨true, by simp [entropy, List.finRange]⟩
    · exact ⟨false, rfl⟩
  obtain ⟨os, hg⟩ := h0
  obtain ⟨p₁, hp₁⟩ := hprov.err_step pc 0 (Asm.initPublicationSecrets pc) os
    (Asm.initPublicationSecrets_ready pc) hg
  unfold emittedRetryReplyAndStoreGen
  rw [retrying_eq Asm.oracleDigest _ stStore chk pub compiled .S2 H store
    (Asm.initPublicationSecrets pc) () platform]
  simp only [↓reduceIte]
  have hstep : retrySpec
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy avail failure)).attempt_secrets
      (prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest stStore chk
        pub compiled .S2 H) 8 0#usize store (Asm.initPublicationSecrets pc) () =
      ok (.Err verifier.Error.Entropy, store, p₁, ()) := by
    have hc0 : (0#usize : Usize) = count 0 := rfl
    rw [hc0]
    unfold retrySpec
    dsimp only [RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider]
    dsimp only [Fin.val_zero] at hp₁
    rw [hp₁]
    simp only [bind_ok]
    rfl
  rw [hstep, extractOk_ok]

/-- Generalized emitted Rust campaign observation parameterized by ANY store type `S`,
initial state `s0 : S`, `stStore : StateOnlyMaskNonceStore S`, per-call availability
`avail : Nat → Fin 8 → Fin 16 → Bool`, per-call RNG failures `failure`, and optional
MED-2 intra-call duplicate-key abort (`dupAbort = true` models `upload.rs:66`). -/
def emittedQuickCampaignObsStore {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopGen
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
          (compiledPubOf U' idx) (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store)
    env d C () s0 0 0 0

/-- Generic campaign-loop simulation under `skipDeadCalls` + `reinsertDeadCalls` + `permDraw`. -/
theorem campaignLoopGen_eq_reinsert_of_inv
    {Secrets Public Witness Request Publication Q A Ctx S M Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callS : Nat → Ctx → Request → Public → (Q → A) → Seed → S → Reply Publication × S)
    (callM : Nat → Ctx → Request → Public → (Q → A) → Seed → M → Reply Publication × M)
    (effLive : Nat → Bool) (n : Nat)
    (Inv : Nat → S → M → Prop)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (hlive : ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (st : S) (ms : M),
      effLive i = true → allowed c r → Inv i st ms →
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let zS := callS i c r x d.oracle sc st
      let zM := callM (liveCount effLive i) c r x d.oracle sc ms
      zS.1 = zM.1 ∧ Inv (i + 1) zS.2 zM.2)
    (hdead : ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (st : S) (ms : M),
      effLive i = false → allowed c r → Inv i st ms →
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let zS := callS i c r x d.oracle sc st
      zS.1 = none ∧ Inv (i + 1) zS.2 ms)
    (hdisallowed : ∀ (i : Nat) (st : S) (ms : M), Inv i st ms → Inv (i + 1) st ms)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : S) (ms : M) (i j o r s cRem p : Nat),
      i + cRem ≤ n →
      ManySpend.CampaignBound.CBounded C r s cRem p →
      Inv i st ms →
      campaignLoopGen publicOf allowed relation callS env d C c st i j o =
        reinsertDeadCalls C effLive i
          (campaignLoopGen publicOf allowed relation callM env (permDraw n (livePerm effLive n) d)
            (skipDeadCalls effLive C i) c ms (liveCount effLive i) j o) := by
  have hor : (permDraw n (livePerm effLive n) d).oracle = d.oracle := rfl
  have hfam : (permDraw n (livePerm effLive n) d).family = d.family := rfl
  have hown : (permDraw n (livePerm effLive n) d).ownCoins = d.ownCoins := rfl
  induction C with
  | stop b =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  | ask q next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hih := ih (d.oracle q) c st ms i j o (r - 1) s cRem p hic (hB.2 (d.oracle q)) hInv
    simp only [campaignLoopGen, skipDeadCalls, hor, reinsertDeadCalls]
    rw [Prod.mk.eta, hih]
  | advance proposed next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hih := ih (env.contextStep c proposed) st ms i j o r s cRem p hic hB hInv
    simp only [campaignLoopGen, skipDeadCalls, reinsertDeadCalls]
    rw [Prod.mk.eta, hih]
  | prove x w next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    simp only [campaignLoopGen, skipDeadCalls, hor, hown]
    set prog := if @decide (relation x w) (Classical.propDecidable _) then
      env.ownProve c x w (d.ownCoins o) else .done none
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) d.oracle true prog
    have hih := ih z.1 c st ms i j (o + 1) r s cRem (p - 1) hic (hB.2 z.1) hInv
    simp only [reinsertDeadCalls]
    rw [splitAtProved_append_answers z.2 _ (runProgObsGen_true_answers d.oracle prog) x z.1]
    dsimp only
    rw [Prod.mk.eta, hih]
  | submit code next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    obtain ⟨_, k, _, _, hnext⟩ := hB
    simp only [campaignLoopGen, skipDeadCalls, hor]
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) d.oracle true code
    set v := runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) d.oracle false (env.verify z.1)
    have hv_nil : v.2 = [] := runProgObsGen_false_nil d.oracle (env.verify z.1)
    have hih := ih v.1 c st ms i (j + 1) o (r - k) (s - 1) cRem p hic (hnext v.1) hInv
    simp only [hv_nil, List.append_nil, reinsertDeadCalls]
    rw [splitAtVerdict_append_answers z.2 _ (runProgObsGen_true_answers d.oracle code) z.1 v.1]
    dsimp only
    rw [Prod.mk.eta, hih]
  | call req del next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hi : i < n := by omega
    have hic' : (i + 1) + (cRem - 1) ≤ n := by omega
    cases hl : effLive i with
    | true =>
      have hlc_succ : liveCount effLive (i + 1) = liveCount effLive i + 1 := by simp [liveCount, hl]
      have hlc_lt : liveCount effLive i < n := by
        have h1 := liveCount_lt_of_true effLive hi hl
        have h2 := liveCount_add_deadCount effLive n
        omega
      have hsc_eq : (permDraw n (livePerm effLive n) d).samplerCoins (liveCount effLive i) = d.samplerCoins i := by
        dsimp only [permDraw]
        simp only [hlc_lt, ↓reduceDIte]
        have hp := livePerm_apply_liveCount effLive n ⟨i, hi⟩ hl
        rw [hp]
      simp only [skipDeadCalls, hl, ↓reduceIte, campaignLoopGen, hor, hfam, hsc_eq]
      by_cases hall : allowed c req
      · have hdec : @decide (allowed c req) (Classical.propDecidable _) = true := decide_eq_true hall
        simp only [hdec, ↓reduceIte]
        obtain ⟨hrep, hInv'⟩ := hlive i hi c req st ms hl hall hInv
        rw [hrep]
        have hih := ih (if del then some (callM (liveCount effLive i) c req (publicOf d.family c req)
            d.oracle (d.samplerCoins i) ms).1 else none)
          c (callS i c req (publicOf d.family c req) d.oracle (d.samplerCoins i) st).2
          (callM (liveCount effLive i) c req (publicOf d.family c req) d.oracle (d.samplerCoins i) ms).2
          (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) hInv'
        rw [hlc_succ] at hih
        cases del
        · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hih ⊢
          unfold reinsertDeadCalls
          simp only [hl, ↓reduceIte, Bool.false_eq_true]
          rw [Prod.mk.eta, hih]
        · simp only [↓reduceIte, List.cons_append, List.nil_append] at hih ⊢
          unfold reinsertDeadCalls
          simp only [hl, ↓reduceIte]
          rw [Prod.mk.eta, hih]
      · have hdec : @decide (allowed c req) (Classical.propDecidable _) = false := decide_eq_false hall
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hInv' := hdisallowed i st ms hInv
        have hih := ih (if del then some none else none) c st ms (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) hInv'
        rw [hlc_succ] at hih
        cases del
        · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hih ⊢
          unfold reinsertDeadCalls
          simp only [hl, ↓reduceIte, Bool.false_eq_true]
          rw [Prod.mk.eta, hih]
        · simp only [↓reduceIte, List.cons_append, List.nil_append] at hih ⊢
          unfold reinsertDeadCalls
          simp only [hl, ↓reduceIte]
          rw [Prod.mk.eta, hih]
    | false =>
      have hlc_same : liveCount effLive (i + 1) = liveCount effLive i := by simp [liveCount, hl]
      simp only [skipDeadCalls, hl, Bool.false_eq_true, ↓reduceIte]
      change (let x := publicOf d.family c req;
        let (reply, nextStore) := if @decide (allowed c req) (Classical.propDecidable _) then
          callS i c req x d.oracle (d.samplerCoins i) st else (none, st);
        let tail := campaignLoopGen publicOf allowed relation callS env d
          (next (if del then some reply else none)) c nextStore (i + 1) j o;
        (tail.1, Seen.called req :: (if del then [Seen.reply reply] else []) ++ tail.2)) = _
      by_cases hall : allowed c req
      · have hdec : @decide (allowed c req) (Classical.propDecidable _) = true := decide_eq_true hall
        simp only [hdec, ↓reduceIte]
        obtain ⟨hrep, hInv'⟩ := hdead i hi c req st ms hl hall hInv
        rw [hrep]
        have hih := ih (if del then some none else none)
          c (callS i c req (publicOf d.family c req) d.oracle (d.samplerCoins i) st).2
          ms (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) hInv'
        rw [hlc_same] at hih
        conv_rhs => unfold reinsertDeadCalls
        simp only [hl, Bool.false_eq_true, ↓reduceIte]
        rw [Prod.mk.eta, hih]
      · have hdec : @decide (allowed c req) (Classical.propDecidable _) = false := decide_eq_false hall
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hInv' := hdisallowed i st ms hInv
        have hih := ih (if del then some none else none) c st ms (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) hInv'
        rw [hlc_same] at hih
        conv_rhs => unfold reinsertDeadCalls
        simp only [hl, Bool.false_eq_true, ↓reduceIte]
        rw [Prod.mk.eta, hih]

private theorem emittedRetryReplyAndStoreGen_eq_old
    (stStore : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedRetryReplyAndStoreGen stStore chk pub compiled available failure x H pc store =
    emittedRetryReplyAndStore stStore chk pub compiled available failure x H pc store := rfl

attribute [local irreducible] PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen
  PTOP.R2L.Asm3.emittedRetryReplyAndStore PVSim.Causal.honestCallGuarded21

private theorem oneCall_live_step {S : Type}
    (cp : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen true)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, cp.effects.allocateWeights m k = true)
    (hae : ∀ q, cp.effects.allocateEvaluation q = true)
    (hret : I3.CompileReturn32 cp.payment cp.compiled)
    (htg : cp.effects.traceGuard = realModelTraceGuard)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true)
    (avail : Fin 8 → Fin 16 → Bool)
    (hav_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = avail k)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (st : S) (ms : Store)
    (hbf : BatchFresh (seen st ∪ pairStoreSeen ms) pc) :
    let zS := emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 cp.payment cp.compiled) cp.compiled avail failure x H pc st
    let zM :=
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) ms)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store)
    zS.1 = zM.1 ∧
    seen zS.2 ⊆ seen st ∪ batchNonces pc ∧
    pairStoreSeen zM.2 ⊆ pairStoreSeen ms ∪ batchNonces pc := by
  have hperS := emittedRetryReplyAndStoreGen_eq_modelStore cp stStore wc.total
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf avail hav_cp failure x H pc st
  have hperM := emittedRetryReplyAndStoreGen_eq_modelStore cp modelNonceStore modelNonceStore_total
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf avail hav_cp failure x H pc ms
  have hagree := honestCallStore21_eq_of_fresh_true
    { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    stStore seen wc modelNonceStore pairStoreSeen modelNonceStore_contract
    avail H pc st ms hbf
  have hmod := emittedRetryReplyAndStore_eq_model_quick_allSlots cp modelNonceStore
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 halloc havail8 haw hae hret htg failure x H pc ms
  have hav_fun : (fun k : Fin 8 => (cp.effects.data k.val).available) = avail := funext hav_cp
  have hM_eq :
      (let z := AspisV8R19.MemoizedProgramLaw.eval H
          (honestCallGuarded21
            (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) ms);
        (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store)) =
      emittedRetryReplyAndStoreGen modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (I3.publicOf32 cp.payment cp.compiled) cp.compiled avail failure x H pc ms := by
    rw [emittedRetryReplyAndStoreGen_eq_old, ← hav_fun, hmod]
  have hM1 := congrArg Prod.fst hM_eq
  have hM2 := congrArg Prod.snd hM_eq
  dsimp only at hM1 hM2 ⊢
  rw [hM1, hM2, hperS, hperM]
  dsimp only
  refine ⟨?_, hagree.2.1, hagree.2.2⟩
  exact congrArg (outcomeWireReply (payloadSerializer compactProofVecOfPublication) x pc) hagree.1

private theorem oneCall_dead_iofalse_step {S : Type}
    (cp : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen false)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, cp.effects.allocateWeights m k = true)
    (hae : ∀ q, cp.effects.allocateEvaluation q = true)
    (hret : I3.CompileReturn32 cp.payment cp.compiled)
    (htg : cp.effects.traceGuard = realModelTraceGuard)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true)
    (avail : Fin 8 → Fin 16 → Bool)
    (hav_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = avail k)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (st : S)
    (hbfS : BatchFresh (seen st) pc) :
    let zS := emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 cp.payment cp.compiled) cp.compiled avail failure x H pc st
    zS.1 = none ∧ seen zS.2 ⊆ seen st ∪ batchNonces pc := by
  have hperS := emittedRetryReplyAndStoreGen_eq_modelStore cp stStore wc.total
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf avail hav_cp failure x H pc st
  have hfalse := honestCallStore21_fresh_false
    { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    stStore seen wc avail (payloadSerializer compactProofVecOfPublication) x H pc st hbfS
  dsimp only
  rw [hperS]
  exact hfalse

/-- **Main Campaign-Level Fresh-Draw Equivalence (NO `hres_agree`, ANY `WalletStoreContract`,
ANY per-call `callLive : Nat → Bool`, optional MED-2 `dupAbort : Bool`)**. -/
theorem emittedQuickCampaignObsStore_eq_reinsert_of_fresh
    {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U')) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (A : Nat → Fin 16 → Bool)
    (hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    -- General wallet nonce store & contract (NO `hres_agree`!)
    (s0 : S) (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    -- Per-call liveness & availability / failure schedules & MED-2 dupAbort
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Platform & Rust stdlib / `zeroize` rows
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Finite host allocation & compiled payment properties
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (returned : ∀ c ∈ U', I3.CompileReturn32 c.payment c.compiled)
    (htg : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ c ∈ U', ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ c ∈ U', ∀ q, c.effects.allocateEvaluation q = true)
    -- Campaign & draw
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (q k n p : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U'))))
    (hfresh : CampaignFresh (seen s0) n d) :
    let rows := compiledRows (anyTable U')
    let effLive : Nat → Bool := fun i => callLive i && ioOk
    let RPqAllSlots := PTOP.R2L.Repair.quickProviderAllSlots rows fallback entry side rel
      blankStore blankStore A eg tg realModelGuard4 realModelNonDegenerateCheck cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d =
      reinsertDeadCalls C effLive 0
        (pobservation (pexecution RPqAllSlots env .real ()
          (skipDeadCalls effLive C 0) (permDraw n (livePerm effLive n) d))) := by
  intro rows effLive RPqAllSlots
  let d' := permDraw n (livePerm effLive n) d
  let callS : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → S → Reply Wire × S :=
    fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
          (compiledPubOf U' idx) (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store
  let callM : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → Store → Reply Wire × Store :=
    fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) sc.realCoins) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x sc.realCoins z.2,
        z.2.store)
  let priorNonces : Nat → Finset State := fun i =>
    (Finset.range i).biUnion (fun t => batchNonces (d.samplerCoins t).realCoins)
  let Inv : Nat → S → Store → Prop := fun i st ms =>
    seen st ⊆ seen s0 ∪ priorNonces i ∧
    pairStoreSeen ms ⊆ priorNonces i
  have hInv0 : Inv 0 s0 ([] : Store) := by
    refine ⟨?_, ?_⟩
    · intro x hx; exact Finset.mem_union_left _ hx
    · intro x hx; simp [pairStoreSeen] at hx
  have hbatchFresh : ∀ (i : Nat) (hi : i < n) (st : S) (ms : Store),
      Inv i st ms → BatchFresh (seen st ∪ pairStoreSeen ms) (d.samplerCoins i).realCoins := by
    intro i hi st ms ⟨hS, hM⟩
    refine ⟨?_, ?_⟩
    · intro kf hmem
      rcases Finset.mem_union.mp hmem with hmemS | hmemM
      · have hsub := hS hmemS
        rcases Finset.mem_union.mp hsub with h0 | hpr
        · exact hfresh.1 ⟨i, hi⟩ kf h0
        · rcases Finset.mem_biUnion.mp hpr with ⟨t, ht, htb⟩
          have ht_lt : t < i := Finset.mem_range.mp ht
          rcases Finset.mem_image.mp htb with ⟨kt, _, hteq⟩
          exact hfresh.2 ⟨t, by omega⟩ ⟨i, hi⟩ kt kf
            (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hteq
      · have hpr := hM hmemM
        rcases Finset.mem_biUnion.mp hpr with ⟨t, ht, htb⟩
        have ht_lt : t < i := Finset.mem_range.mp ht
        rcases Finset.mem_image.mp htb with ⟨kt, _, hteq⟩
        exact hfresh.2 ⟨t, by omega⟩ ⟨i, hi⟩ kt kf
          (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hteq
    · intro k1 k2 hne
      exact hfresh.2 ⟨i, hi⟩ ⟨i, hi⟩ k1 k2 (fun h => hne (congrArg Prod.snd h))
  have hnodup : ∀ (i : Nat) (hi : i < n),
      decide (∃ a b : Fin 8, a ≠ b ∧
        (publicCoins (d.samplerCoins i).realCoins a.val).1 =
        (publicCoins (d.samplerCoins i).realCoins b.val).1) = false := by
    intro i hi
    refine decide_eq_false ?_
    rintro ⟨a, b, hab, heq⟩
    exact hfresh.2 ⟨i, hi⟩ ⟨i, hi⟩ a b (fun h => hab (congrArg Prod.snd h)) heq
  have hprior_succ : ∀ i, priorNonces i ∪ batchNonces (d.samplerCoins i).realCoins = priorNonces (i + 1) := by
    intro i
    ext x
    simp [priorNonces, Finset.range_add_one, Finset.mem_biUnion, Finset.mem_union, or_comm]
  have hprior_sub : ∀ i, priorNonces i ⊆ priorNonces (i + 1) := by
    intro i x hx
    rw [← hprior_succ i]
    exact Finset.mem_union_left _ hx
  have hloop_eq := campaignLoopGen_eq_reinsert_of_inv
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation callS callM effLive n Inv env d
    (by
      intro i hi c req st ms hl hall hInv
      have hcl : callLive i = true := by simpa [effLive] using (Bool.and_eq_true _ _).mp hl |>.1
      have hio : ioOk = true := by simpa [effLive] using (Bool.and_eq_true _ _).mp hl |>.2
      let idx := Multi.lookup rows fallback req.publicInput
      let cp := (anyTable U')[idx]
      have hcp : cp ∈ U' := anyTable_mem U' idx
      have hidx : idx = entry req.note := Multi.allowed_lookup rows fallback entry (anyTable_distinct U') req hall
      have hx : req.publicInput = (rows idx).publicInput := by rw [hall.2, hidx]
      have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true := by
        have h1 : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hall.1
        exact h1
      have hav_i : avail i = fun k : Fin 8 => A k.val := havLive i hcl
      have hav_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = avail i k := by
        intro k; rw [hav_i]; exact hA' cp hcp k.val
      have hstep := oneCall_live_step cp stStore seen (hio ▸ wc)
        platform mapRow contents_exact reserve72
        hco htz hrange hpair sortTotal sortAdopted
        dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
        hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
        wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
        (haw cp hcp) (hae cp hcp) (returned cp hcp) (htg cp hcp) hwf
        (avail i) hav_cp (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st ms
        (hbatchFresh i hi st ms hInv)
      have hcallS_eq : callS i c req req.publicInput d.oracle (d.samplerCoins i) st =
          emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
            (I3.publicOf32 cp.payment cp.compiled) cp.compiled
            (avail i) (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st := by
        dsimp only [callS]
        rw [hnodup i hi, Bool.and_false]
        rfl
      have hcallM_eq : callM (liveCount effLive i) c req req.publicInput d.oracle (d.samplerCoins i) ms =
          (let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
            (honestCallGuarded21
              (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
                (d.samplerCoins i).realCoins) ms)
          (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication)
            req.publicInput (d.samplerCoins i).realCoins z.2, z.2.store)) := by
        have hrow_eq : rowQuickInputAllSlots rows realModelGuard4 idx = rowOf cp realModelGuard4 := rfl
        have hqnd_eq : quickNDModel (rowOf cp realModelGuard4) realModelNonDegenerateCheck =
            { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } := rfl
        dsimp only [callM]
        rw [hrow_eq, hqnd_eq]
      dsimp only
      rw [hcallS_eq, hcallM_eq]
      refine ⟨hstep.1, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.1 hy) with hst | hbn
        · rcases Finset.mem_union.mp (hInv.1 hst) with h0 | hpr
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ (hprior_sub i hpr)
        · exact Finset.mem_union_right _ (by rw [← hprior_succ i]; exact Finset.mem_union_right _ hbn)
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.2 hy) with hms | hbn
        · exact hprior_sub i (hInv.2 hms)
        · rw [← hprior_succ i]; exact Finset.mem_union_right _ hbn)
    (by
      intro i hi c req st ms hl hall hInv
      let idx := Multi.lookup rows fallback req.publicInput
      let cp := (anyTable U')[idx]
      have hcp : cp ∈ U' := anyTable_mem U' idx
      have hcallS_eq : callS i c req req.publicInput d.oracle (d.samplerCoins i) st =
          emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
            (I3.publicOf32 cp.payment cp.compiled) cp.compiled
            (avail i) (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st := by
        dsimp only [callS]
        rw [hnodup i hi, Bool.and_false]
        rfl
      cases hcl : callLive i with
      | false =>
        have hzero := emittedRetryReplyAndStoreGen_avail0_false stStore
          PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 cp.payment cp.compiled) cp.compiled
          platform wrap32 wrap64 row32 row64 (avail i) (havDead i hcl) (failure i)
          req.publicInput d.oracle (d.samplerCoins i).realCoins st
        dsimp only
        rw [hcallS_eq, hzero]
        refine ⟨rfl, ?_, ?_⟩
        · exact hInv.1.trans (Finset.union_subset_union_right (hprior_sub i))
        · exact hInv.2.trans (hprior_sub i)
      | true =>
        have hio : ioOk = false := by
          dsimp only [effLive] at hl
          rw [hcl, Bool.true_and] at hl
          exact hl
        have hidx : idx = entry req.note := Multi.allowed_lookup rows fallback entry (anyTable_distinct U') req hall
        have hx : req.publicInput = (rows idx).publicInput := by rw [hall.2, hidx]
        have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true := by
          have h1 : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hall.1
          exact h1
        have hav_i : avail i = fun k : Fin 8 => A k.val := havLive i hcl
        have hav_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = avail i k := by
          intro k; rw [hav_i]; exact hA' cp hcp k.val
        have hbf := hbatchFresh i hi st ms hInv
        have hbfS : BatchFresh (seen st) (d.samplerCoins i).realCoins :=
          ⟨fun kf hmem => hbf.1 kf (Finset.mem_union_left _ hmem), hbf.2⟩
        have hstep := oneCall_dead_iofalse_step cp stStore seen (hio ▸ wc)
          platform mapRow contents_exact reserve72
          hco htz hrange hpair sortTotal sortAdopted
          dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
          hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
          wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
          (haw cp hcp) (hae cp hcp) (returned cp hcp) (htg cp hcp) hwf
          (avail i) hav_cp (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st hbfS
        dsimp only
        rw [hcallS_eq]
        refine ⟨hstep.1, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_union.mp (hstep.2 hy) with hst | hbn
          · rcases Finset.mem_union.mp (hInv.1 hst) with h0 | hpr
            · exact Finset.mem_union_left _ h0
            · exact Finset.mem_union_right _ (hprior_sub i hpr)
          · exact Finset.mem_union_right _ (by rw [← hprior_succ i]; exact Finset.mem_union_right _ hbn)
        · exact hInv.2.trans (hprior_sub i))
    (by
      intro i st ms hInv
      exact ⟨hInv.1.trans (Finset.union_subset_union_right (hprior_sub i)),
        hInv.2.trans (hprior_sub i)⟩)
    C () s0 ([] : Store) 0 0 0 q k n p (by omega) hclass hInv0
  have hreal_rhs := real_quickProviderAllSlots_obs_eq_with_call rows fallback entry
    (anyTable_distinct U') side rel blankStore blankStore A eg tg realModelGuard4
    realModelNonDegenerateCheck cost charges (payloadSerializer compactProofVecOfPublication)
    exposed
    (fun idx x H pc store =>
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) pc) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store))
    (fun _ _ _ _ _ => rfl)
    env (skipDeadCalls effLive C 0) d'
  change campaignLoopGen _ _ _ callS env d C () s0 0 0 0 = _
  rw [hloop_eq]
  exact congrArg (reinsertDeadCalls C effLive 0) hreal_rhs

#print axioms emittedRetryReplyAndStoreGen_avail0_false
#print axioms emittedQuickCampaignObsStore_eq_reinsert_of_fresh

end PTOP.R2L.FixStore
end
