import AspisRRPageEquiv
import AspisRREmitDiverge

/-!
# AspisRRPageHop — Key Hop, Pure-Model Reduction, and Abstract-Table Page Theorem

Proves the abstract-table redirect-resistance theorem for the page's emitted `client-quick`
Rust prover (`AspisRRPage.Fpage`) over an arbitrary store `(S, s0, stStore, seen, ioOk)`
satisfying `WalletStoreContract`, under the real upload-key law `uploadLawInd`, with
`FixClosure.Stage4AllocSuccess` and `callLive`:
1. `modelVerdict D d0`, `fnModelReadPairs`, `fnModelPoleHit`, `PureModelBad`:
   pure-model event depending on `H` only through `fnModelReadPairs` of length `≤ realNtot b`.
2. `fnLog_allSlots_rust_imp_pureModelBad`: under `ClaimsBoxOK`, any redirect on
   `FmodelAllSlots + rustVerdict` implies `PureModelBad`.
3. `pureModelBad_imp_union_tagged`: under `htag`, `PureModelBad` implies the 3-way union
   `RedirectContract (realLog ...) ∨ (Coll ∨ CircleStepHit on logReads (realLog ...)) ∨ ∃ kF, TablePoleAt ...`.
4. `redirect_resistance_page_table_of_dom`: hops `uploadRealLaw` to `uploadIdealLaw` via
   `FixKeys.rom_upload_keys_game_hop_total` (`Q_cws ≤ realNtot b`), adds the store freshness
   term `pageStoreFreshBound b (seen s0).card` and key-hop term `pageKeyHopBound b` as
   SEPARATE terms on top of the exact `AspisRREmit` bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPage

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame (average)
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.PrefixCandidates ManySpend.CampaignSplice ManySpend.TraceFold
open ManySpend.RrFinalM2 ManySpend.RrFix
open ManySpend.Capacity (providerReadCap native_read_envelope)
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT modelEnvT_hver)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit
open AspisRRAvgDom AspisRRFastDec
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisRREnv (verifyI_reads_le_1111 progReadsBounded_le)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Upload-key ROM game-hop cost with `Q_cws ≤ realNtot b = b.work + b.calls * 28423216 + b.submissions * 1111`. -/
def pageKeyHopBound (b : HonestCall.Budget) : ℚ :=
  (realNtot b : ℚ) * (8 * b.calls : ℚ) / (2 : ℚ) ^ 192 +
  (Nat.choose (8 * b.calls) 2 : ℚ) / (2 : ℚ) ^ 192 +
  (28 * b.calls : ℚ) / (2 : ℚ) ^ 256

/-- Store freshness collision cost `(8 * b.calls * seenCard + 56 * b.calls^2) / 2^190`. -/
def pageStoreFreshBound (b : HonestCall.Budget) (seenCard : Nat) : ℚ :=
  ((8 * b.calls * seenCard + 56 * b.calls * b.calls : Nat) : ℚ) / (2 ^ 190 : ℚ)

/-! ## 1. Generic Oracle-Read Congruence Helpers -/

private theorem progRun_congr {Q A R : Type} (H1 H2 : Q → A)
    (p : HonestCall.Program Q A R)
    (h : ∀ q ∈ (progRun H1 p).2.map Prod.fst, H1 q = H2 q) :
    progRun H1 p = progRun H2 p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    have hq : H1 q = H2 q := h q (by simp [progRun])
    have hrest : ∀ q' ∈ (progRun H1 (next (H1 q))).2.map Prod.fst, H1 q' = H2 q' :=
      fun q' hq' => h q' (by simp [progRun, hq'])
    have hsub := ih (H1 q) hrest
    simp only [progRun, ← hq, hsub]

private theorem progRun_consistent {Q A R : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) :
    ∀ qa ∈ (progRun H p).2, qa.2 = H qa.1 := by
  induction p with
  | done r => intro qa hqa; exact (List.not_mem_nil hqa).elim
  | ask q next ih =>
    intro qa hqa
    simp only [progRun, List.mem_cons] at hqa
    rcases hqa with rfl | hmem
    · rfl
    · exact ih (H q) qa hmem

theorem trace_lift_run_fst_snd {Public Request Publication Q A Ctx R : Type}
    (o : Origin) (H : Q → A) (p : HonestCall.Program Q A R) :
    ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).run H).1 = (progRun H p).1 ∧
    ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).run H).2 =
      (progRun H p).2.map (fun qa => Entry.read o qa.1 qa.2) := by
  induction p with
  | done r => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    rcases ih (H q) with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [HonestCall.lift, HonestCall.Trace.run, progRun, List.map_cons, h2]

private theorem memoEval_congr {Q A R : Type} (H1 H2 : Q → A)
    (p : AspisV8R19.MemoizedProgramLaw.Program Q A R)
    (h : ∀ q ∈ (AspisV8R19.MemoizedProgramLaw.eval H1 p).1.map Prod.fst, H1 q = H2 q) :
    AspisV8R19.MemoizedProgramLaw.eval H1 p = AspisV8R19.MemoizedProgramLaw.eval H2 p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    have hq : H1 q = H2 q := h q (by simp [AspisV8R19.MemoizedProgramLaw.eval])
    have hrest : ∀ q' ∈ (AspisV8R19.MemoizedProgramLaw.eval H1 (next (H1 q))).1.map Prod.fst,
        H1 q' = H2 q' :=
      fun q' hq' => h q' (by simp [AspisV8R19.MemoizedProgramLaw.eval, hq'])
    have hsub := ih (H1 q) hrest
    simp only [AspisV8R19.MemoizedProgramLaw.eval, ← hq, hsub]

private theorem memoEval_consistent {Q A R : Type} (H : Q → A)
    (p : AspisV8R19.MemoizedProgramLaw.Program Q A R) :
    ∀ qa ∈ (AspisV8R19.MemoizedProgramLaw.eval H p).1, qa.2 = H qa.1 := by
  induction p with
  | done r => intro qa hqa; exact (List.not_mem_nil hqa).elim
  | ask q next ih =>
    intro qa hqa
    simp only [AspisV8R19.MemoizedProgramLaw.eval, List.mem_cons] at hqa
    rcases hqa with rfl | hmem
    · rfl
    · exact ih (H q) qa hmem

private theorem guarded33_eval_congr {C D : Type} (s : CallInputs21 C D) (st : NonceStore)
    (H1 H2 : Bytes → State)
    (h : ∀ q ∈ (AspisV8R19.MemoizedProgramLaw.eval H1 (honestCallGuarded21 s st)).1.map Prod.fst,
      H1 q = H2 q) :
    AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H1) (guarded33 s st) =
      AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H2) (guarded33 s st) := by
  apply memoEval_congr
  intro lq hlq
  have he := erase_eval36s H1 (guarded33 s st)
  rw [ManySpend.OperationalJoin.guarded_program] at he
  rcases List.mem_map.mp hlq with ⟨⟨lq', a⟩, hmem, rfl⟩
  have hmem' : (lq'.2, a) ∈ (AspisV8R19.MemoizedProgramLaw.eval H1 (honestCallGuarded21 s st)).1 := by
    rw [congrArg Prod.fst he]
    exact List.mem_map.mpr ⟨(lq', a), hmem, rfl⟩
  exact h lq'.2 (List.mem_map.mpr ⟨(lq'.2, a), hmem', rfl⟩)

theorem trace_bind_run {Public Request Publication Q A Ctx R1 R2 : Type}
    (H : Q → A)
    (t : HonestCall.Trace Public Request Publication Q A Ctx R1)
    (k : R1 → HonestCall.Trace Public Request Publication Q A Ctx R2) :
    (t.bind k).run H =
      let z1 := t.run H
      let z2 := (k z1.1).run H
      (z2.1, z1.2 ++ z2.2) := by
  induction t with
  | done r => rfl
  | read o q next ih =>
    simp only [HonestCall.Trace.bind, HonestCall.Trace.run, ih (H q), List.cons_append]
  | mark e next ih =>
    simp only [HonestCall.Trace.bind, HonestCall.Trace.run, ih, List.cons_append]

/-! ## 2. Pure-Model Verdict, Read Trace, Pole Hit, and `PureModelBad` -/

/-- Pure-model verdict on an `EntryContext`: admitted and accepted by `verifyI D (rustInput d0 c)`. -/
def modelVerdict (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (H : Bytes → State) (c : EntryContext) : Bool :=
  (progRun H (verifyI D (rustInput d0 c))).1 && adm c

section PureModel

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Call input used by `Fmodel` on request `r` (with `row.wallet.history`). -/
def fmodelInput (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (r : ManySpend.Request) : CallInputs21 (ArithmeticColumns23 F) (EarlyRows.Columns F 10) :=
  let x := r.publicInput
  let w := Multi.scheduleFamily rows entry r.note
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    row.aw row.ae w x row.wallet.history

/-- Exact ordered list of `(Bytes × State)` oracle reads made by `fnGame` with `Fmodel`
and `modelVerdict D d0`. -/
def fnModelReadPairs {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit →
    NonceStore → Nat → Nat → List (Bytes × State)
  | .stop _, _, _, _ => []
  | .ask q next, st, i, o =>
      (q, d.oracle q) :: fnModelReadPairs rows fallback entry serialize D d0 own d
        (next (d.oracle q)) st i o
  | .call r deliver next, st, i, o =>
      if @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) then
        let pc := (d.samplerCoins i).realCoins
        let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
          (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r) pc) st)
        let rep := ManySpend.AttProvider.nativeReply serialize r.publicInput pc z.2
        z.1 ++ fnModelReadPairs rows fallback entry serialize D d0 own d
          (next (if deliver then some rep else none)) z.2.store (i + 1) o
      else
        fnModelReadPairs rows fallback entry serialize D d0 own d
          (next (if deliver then some none else none)) st (i + 1) o
  | .prove x w next, st, i, o =>
      let z := progRun d.oracle (own o () x w)
      z.2 ++ fnModelReadPairs rows fallback entry serialize D d0 own d (next z.1) st i (o + 1)
  | .submit code next, st, i, o =>
      let zc := progRun d.oracle code
      let zv := progRun d.oracle (verifyI D (rustInput d0 zc.1))
      zc.2 ++ zv.2 ++ fnModelReadPairs rows fallback entry serialize D d0 own d
        (next (zv.1 && adm zc.1)) st i o
  | .advance _ next, st, i, o =>
      fnModelReadPairs rows fallback entry serialize D d0 own d next st i o

/-- `true` iff some allowed call along `fnGame` with `Fmodel` and `modelVerdict D d0`
hits `hasAllSlotsPoleTrace`. -/
def fnModelPoleHit {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit →
    NonceStore → Nat → Nat → Bool
  | .stop _, _, _, _ => false
  | .ask q next, st, i, o =>
      fnModelPoleHit rows fallback entry serialize D d0 own d (next (d.oracle q)) st i o
  | .call r deliver next, st, i, o =>
      if @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) then
        let pc := (d.samplerCoins i).realCoins
        let w := Multi.scheduleFamily rows entry r.note
        let j := Multi.lookup rows fallback r.publicInput
        let P := (rows j).protocol
        let pole := hasAllSlotsPoleTrace w.pre w.index w.variant (canonicalRep22 P.base P.words P.tower)
          (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
            (guarded33 (withCoins50 (fmodelInput rows fallback entry r) pc) st))
        let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
          (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r) pc) st)
        let rep := ManySpend.AttProvider.nativeReply serialize r.publicInput pc z.2
        pole || fnModelPoleHit rows fallback entry serialize D d0 own d
          (next (if deliver then some rep else none)) z.2.store (i + 1) o
      else
        fnModelPoleHit rows fallback entry serialize D d0 own d
          (next (if deliver then some none else none)) st (i + 1) o
  | .prove x w next, st, i, o =>
      let z := progRun d.oracle (own o () x w)
      fnModelPoleHit rows fallback entry serialize D d0 own d (next z.1) st i (o + 1)
  | .submit code next, st, i, o =>
      let zc := progRun d.oracle code
      let zv := progRun d.oracle (verifyI D (rustInput d0 zc.1))
      fnModelPoleHit rows fallback entry serialize D d0 own d (next (zv.1 && adm zc.1)) st i o
  | .advance _ next, st, i, o =>
      fnModelPoleHit rows fallback entry serialize D d0 own d next st i o

theorem fnModelReadPairs_length_le {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n : Nat) (st : NonceStore) (i o : Nat),
      OwnCampBounded own q k n C →
      (fnModelReadPairs rows fallback entry serialize D d0 own d C st i o).length ≤
        q + n * providerReadCap + k * 1111
  | .stop _, _, _, _, _, _, _, _ => Nat.zero_le _
  | .ask qry next, 0, _, _, _, _, _, h => False.elim h
  | .ask qry next, q + 1, k, n, st, i, o, h => by
      simp only [fnModelReadPairs, List.length_cons]
      have ih := fnModelReadPairs_length_le rows fallback entry serialize D d0 own d
        (next (d.oracle qry)) q k n st i o (h (d.oracle qry))
      omega
  | .call r deliver next, _, _, 0, _, _, _, h => False.elim h
  | .call r deliver next, q, k, n + 1, st, i, o, h => by
      dsimp only [fnModelReadPairs]
      by_cases hallow : Allowed (Multi.schedulePolicy rows entry) r
      · have hdec : @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true :=
          decide_eq_true hallow
        rw [if_pos hdec, List.length_append]
        have h1 := native_read_envelope d.oracle
          (withCoins50 (fmodelInput rows fallback entry r) (d.samplerCoins i).realCoins) st
        have h2 := fnModelReadPairs_length_le rows fallback entry serialize D d0 own d
          (next (if deliver then some (ManySpend.AttProvider.nativeReply serialize r.publicInput
            (d.samplerCoins i).realCoins
            (AspisV8R19.MemoizedProgramLaw.eval d.oracle
              (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                (d.samplerCoins i).realCoins) st)).2) else none))
          q k n
          (AspisV8R19.MemoizedProgramLaw.eval d.oracle
            (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
              (d.samplerCoins i).realCoins) st)).2.store
          (i + 1) o
          (h (if deliver then some (ManySpend.AttProvider.nativeReply serialize r.publicInput
            (d.samplerCoins i).realCoins
            (AspisV8R19.MemoizedProgramLaw.eval d.oracle
              (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                (d.samplerCoins i).realCoins) st)).2) else none))
        have hmul : (n + 1) * providerReadCap = providerReadCap + n * providerReadCap := by ring
        omega
      · have hdec : ¬ @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true := by
          simp [hallow]
        rw [if_neg hdec]
        have h2 := fnModelReadPairs_length_le rows fallback entry serialize D d0 own d
          (next (if deliver then some none else none)) q k n st (i + 1) o
          (h (if deliver then some none else none))
        have hmul : (n + 1) * providerReadCap = providerReadCap + n * providerReadCap := by ring
        omega
  | .prove x w next, q, k, n, st, i, o, ⟨q1, q2, hq, hown, hnext⟩ => by
      dsimp only [fnModelReadPairs]
      rw [List.length_append]
      have h1 := progReadsBounded_le d.oracle q1 (own o () x w) (hown o ())
      have h2 := fnModelReadPairs_length_le rows fallback entry serialize D d0 own d
        (next (progRun d.oracle (own o () x w)).1) q2 k n st i (o + 1)
        (hnext (progRun d.oracle (own o () x w)).1)
      omega
  | .submit code next, _, 0, _, _, _, _, h => False.elim h
  | .submit code next, q, k + 1, n, st, i, o, ⟨q1, q2, hq, hcode, hnext⟩ => by
      dsimp only [fnModelReadPairs]
      rw [List.length_append, List.length_append]
      have h1 := progReadsBounded_le d.oracle q1 code hcode
      have h2 := verifyI_reads_le_1111 D (rustInput d0 (progRun d.oracle code).1) d.oracle
      have h3 := fnModelReadPairs_length_le rows fallback entry serialize D d0 own d
        (next ((progRun d.oracle (verifyI D (rustInput d0 (progRun d.oracle code).1))).1 &&
          adm (progRun d.oracle code).1))
        q2 k n st i o
        (hnext ((progRun d.oracle (verifyI D (rustInput d0 (progRun d.oracle code).1))).1 &&
          adm (progRun d.oracle code).1))
      have hmul : (k + 1) * 1111 = 1111 + k * 1111 := by ring
      omega
  | .advance _ next, q, k, n, st, i, o, h =>
      fnModelReadPairs_length_le rows fallback entry serialize D d0 own d next q k n st i o h

theorem fnModelReadPairs_consistent {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    ∀ (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (st : NonceStore) (i o : Nat) (qa : Bytes × State),
      qa ∈ fnModelReadPairs rows fallback entry serialize D d0 own d C st i o →
      qa.2 = d.oracle qa.1
  | .stop _, _, _, _, _, h => (List.not_mem_nil h).elim
  | .ask qry next, st, i, o, qa, h => by
      simp only [fnModelReadPairs, List.mem_cons] at h
      rcases h with rfl | hmem
      · rfl
      · exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
          (next (d.oracle qry)) st i o qa hmem
  | .call r deliver next, st, i, o, qa, h => by
      dsimp only [fnModelReadPairs] at h
      by_cases hallow : Allowed (Multi.schedulePolicy rows entry) r
      · have hdec : @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true :=
          decide_eq_true hallow
        rw [if_pos hdec] at h
        rcases List.mem_append.mp h with h1 | h2
        · exact memoEval_consistent d.oracle _ qa h1
        · exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
            (next _) _ (i + 1) o qa h2
      · have hdec : ¬ @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true := by
          simp [hallow]
        rw [if_neg hdec] at h
        exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
          (next _) st (i + 1) o qa h
  | .prove x w next, st, i, o, qa, h => by
      dsimp only [fnModelReadPairs] at h
      rcases List.mem_append.mp h with h1 | h2
      · exact progRun_consistent d.oracle (own o () x w) qa h1
      · exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
          (next _) st i (o + 1) qa h2
  | .submit code next, st, i, o, qa, h => by
      dsimp only [fnModelReadPairs] at h
      rcases List.mem_append.mp h with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact progRun_consistent d.oracle code qa h1
        · exact progRun_consistent d.oracle (verifyI D (rustInput d0 (progRun d.oracle code).1)) qa h2
      · exact fnModelReadPairs_consistent rows fallback entry serialize D d0 own d
          (next _) st i o qa h3
  | .advance _ next, st, i, o, qa, h =>
      fnModelReadPairs_consistent rows fallback entry serialize D d0 own d next st i o qa h

/-- Oracle-read congruence for `fnModelReadPairs`, `fnModelPoleHit`, and `fnGame` with
`Fmodel + modelVerdict D d0`. -/
theorem fnModel_congr_reads {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d1 d2 : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    ∀ (q k n : Nat) (st : NonceStore) (i j o : Nat),
      OwnCampBounded own q k n C →
      (∀ t < n, (d1.samplerCoins (i + t)).realCoins = (d2.samplerCoins (i + t)).realCoins) →
      (∀ qry ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1 C st i o).map Prod.fst,
        d1.oracle qry = d2.oracle qry) →
      fnModelReadPairs rows fallback entry serialize D d0 own d1 C st i o =
        fnModelReadPairs rows fallback entry serialize D d0 own d2 C st i o ∧
      fnModelPoleHit rows fallback entry serialize D d0 own d1 C st i o =
        fnModelPoleHit rows fallback entry serialize D d0 own d2 C st i o ∧
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d1 C () st i j o).run d1.oracle =
      (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fmodel rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own d2 C () st i j o).run d2.oracle := by
  intro RP
  induction C with
  | stop b =>
    intro q k n st i j o _ _ _
    exact ⟨rfl, rfl, rfl⟩
  | ask qry next ih =>
    intro q k n st i j o hB hrc hreads
    cases q with
    | zero => exact hB.elim
    | succ q' =>
      have hq : d1.oracle qry = d2.oracle qry :=
        hreads qry (by simp [fnModelReadPairs])
      have hrest : ∀ qry' ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1
          (next (d1.oracle qry)) st i o).map Prod.fst, d1.oracle qry' = d2.oracle qry' :=
        fun qry' hmem => hreads qry' (by simp [fnModelReadPairs, hmem])
      rcases ih (d1.oracle qry) q' k n st i j o (hB _) hrc hrest with ⟨hr, hp, hg⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [fnModelReadPairs, ← hq, hr]
      · simp only [fnModelPoleHit, ← hq, hp]
      · simp only [fnGame, HonestCall.Trace.run, ← hq, hg]
  | call r deliver next ih =>
    intro q k n st i j o hB hrc hreads
    cases n with
    | zero => exact hB.elim
    | succ n' =>
      have hrc0 : (d1.samplerCoins i).realCoins = (d2.samplerCoins i).realCoins := by
        simpa only [Nat.add_zero] using hrc 0 (Nat.zero_lt_succ n')
      have hrc' : ∀ t < n', (d1.samplerCoins (i + 1 + t)).realCoins =
          (d2.samplerCoins (i + 1 + t)).realCoins := by
        intro t ht
        have := hrc (t + 1) (Nat.succ_lt_succ ht)
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
      by_cases hallow : Allowed (Multi.schedulePolicy rows entry) r
      · have hdec1 : @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true :=
          decide_eq_true hallow
        have hdec2 : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true :=
          @decide_eq_true _ (RP.base.allowedDecidable () r) hallow
        have hcallReads : ∀ qry ∈ (AspisV8R19.MemoizedProgramLaw.eval d1.oracle
            (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
              (d1.samplerCoins i).realCoins) st)).1.map Prod.fst,
            d1.oracle qry = d2.oracle qry := by
          intro qry hqry
          apply hreads qry
          dsimp only [fnModelReadPairs]
          rw [if_pos hdec1, List.map_append]
          exact List.mem_append_left _ hqry
        have heval : AspisV8R19.MemoizedProgramLaw.eval d1.oracle
            (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
              (d1.samplerCoins i).realCoins) st) =
          AspisV8R19.MemoizedProgramLaw.eval d2.oracle
            (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
              (d2.samplerCoins i).realCoins) st) := by
          rw [← hrc0]
          exact memoEval_congr d1.oracle d2.oracle _ hcallReads
        have hguard : AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d1.oracle)
            (guarded33 (withCoins50 (fmodelInput rows fallback entry r)
              (d1.samplerCoins i).realCoins) st) =
          AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d2.oracle)
            (guarded33 (withCoins50 (fmodelInput rows fallback entry r)
              (d2.samplerCoins i).realCoins) st) := by
          rw [← hrc0]
          exact guarded33_eval_congr _ st d1.oracle d2.oracle hcallReads
        have hF : Fmodel rows fallback entry serialize r d1.oracle (d1.samplerCoins i).realCoins st =
            Fmodel rows fallback entry serialize r d2.oracle (d2.samplerCoins i).realCoins st := by
          unfold Fmodel
          dsimp only
          rw [← hrc0]
          exact congrArg
            (fun z => (ManySpend.AttProvider.nativeReply serialize r.publicInput
              (d1.samplerCoins i).realCoins z.2, z.2.store))
            (memoEval_congr d1.oracle d2.oracle _ hcallReads)
        have hrest : ∀ qry ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1
            (next (if deliver then some (ManySpend.AttProvider.nativeReply serialize r.publicInput
              (d1.samplerCoins i).realCoins
              (AspisV8R19.MemoizedProgramLaw.eval d1.oracle
                (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                  (d1.samplerCoins i).realCoins) st)).2) else none))
            (AspisV8R19.MemoizedProgramLaw.eval d1.oracle
              (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                (d1.samplerCoins i).realCoins) st)).2.store (i + 1) o).map Prod.fst,
            d1.oracle qry = d2.oracle qry := by
          intro qry hqry
          apply hreads qry
          dsimp only [fnModelReadPairs]
          rw [if_pos hdec1, List.map_append]
          exact List.mem_append_right _ hqry
        rcases ih _ q k n' _ (i + 1) j o (hB _) hrc' hrest with ⟨hr, hp, hg⟩
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [fnModelReadPairs]
          rw [if_pos hdec1, if_pos hdec1]
          rw [hr, heval, hrc0]
        · dsimp only [fnModelPoleHit]
          rw [if_pos hdec1, if_pos hdec1]
          rw [hp, hguard, heval, hrc0]
        · dsimp only [fnGame]
          rw [if_pos hdec2, if_pos hdec2]
          dsimp only [HonestCall.Trace.run]
          have hfam : RP.base.publicOf d1.family () r = RP.base.publicOf d2.family () r := rfl
          rw [hfam, ← hF]
          exact congrArg (fun z => (z.1, _ :: _ :: _ :: z.2)) hg
      · have hdec1 : ¬ @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true := by
          simp [hallow]
        have hdec2 : ¬ @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true := by
          intro hd; exact hallow (@of_decide_eq_true _ (RP.base.allowedDecidable () r) hd)
        have hrest : ∀ qry ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1
            (next (if deliver then some none else none)) st (i + 1) o).map Prod.fst,
            d1.oracle qry = d2.oracle qry := by
          intro qry hqry
          apply hreads qry
          dsimp only [fnModelReadPairs]
          rw [if_neg hdec1]
          exact hqry
        rcases ih _ q k n' st (i + 1) j o (hB _) hrc' hrest with ⟨hr, hp, hg⟩
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [fnModelReadPairs]; rw [if_neg hdec1, if_neg hdec1]; exact hr
        · dsimp only [fnModelPoleHit]; rw [if_neg hdec1, if_neg hdec1]; exact hp
        · dsimp only [fnGame]
          rw [if_neg hdec2, if_neg hdec2]
          dsimp only [HonestCall.Trace.run]
          have hfam : RP.base.publicOf d1.family () r = RP.base.publicOf d2.family () r := rfl
          rw [hfam, hg]
  | prove x w next ih =>
    intro q k n st i j o hB hrc hreads
    rcases hB with ⟨q1, q2, _, _, hnext⟩
    have hownReads : ∀ qry ∈ (progRun d1.oracle (own o () x w)).2.map Prod.fst,
        d1.oracle qry = d2.oracle qry :=
      fun qry hqry => hreads qry (by dsimp only [fnModelReadPairs]; rw [List.map_append]; exact List.mem_append_left _ hqry)
    have hown : progRun d1.oracle (own o () x w) = progRun d2.oracle (own o () x w) :=
      progRun_congr d1.oracle d2.oracle (own o () x w) hownReads
    have hrest : ∀ qry ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1
        (next (progRun d1.oracle (own o () x w)).1) st i (o + 1)).map Prod.fst,
        d1.oracle qry = d2.oracle qry :=
      fun qry hqry => hreads qry (by dsimp only [fnModelReadPairs]; rw [List.map_append]; exact List.mem_append_right _ hqry)
    rcases ih _ q2 k n st i j (o + 1) (hnext _) hrc hrest with ⟨hr, hp, hg⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fnModelReadPairs]; rw [← hown, hr]
    · dsimp only [fnModelPoleHit]; rw [← hown, hp]
    · dsimp only [fnGame]
      rw [trace_bind_run, trace_bind_run]
      have hl1 := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) (.ownProver o) d1.oracle (own o () x w)
      have hl2 := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit) (.ownProver o) d2.oracle (own o () x w)
      dsimp only
      rw [hl1.1, hl1.2, hl2.1, hl2.2, ← hown]
      dsimp only [HonestCall.Trace.run]
      rw [hg]
  | submit code next ih =>
    intro q k n st i j o hB hrc hreads
    cases k with
    | zero => exact hB.elim
    | succ k' =>
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      have hcodeReads : ∀ qry ∈ (progRun d1.oracle code).2.map Prod.fst,
          d1.oracle qry = d2.oracle qry :=
        fun qry hqry => hreads qry (by
          dsimp only [fnModelReadPairs]
          rw [List.map_append, List.map_append]
          exact List.mem_append_left _ (List.mem_append_left _ hqry))
      have hcode : progRun d1.oracle code = progRun d2.oracle code :=
        progRun_congr d1.oracle d2.oracle code hcodeReads
      have hverReads : ∀ qry ∈ (progRun d1.oracle (verifyI D (rustInput d0 (progRun d1.oracle code).1))).2.map Prod.fst,
          d1.oracle qry = d2.oracle qry :=
        fun qry hqry => hreads qry (by
          dsimp only [fnModelReadPairs]
          rw [List.map_append, List.map_append]
          exact List.mem_append_left _ (List.mem_append_right _ hqry))
      have hver : progRun d1.oracle (verifyI D (rustInput d0 (progRun d1.oracle code).1)) =
          progRun d2.oracle (verifyI D (rustInput d0 (progRun d2.oracle code).1)) := by
        rw [← hcode]
        exact progRun_congr d1.oracle d2.oracle _ hverReads
      have hrest : ∀ qry ∈ (fnModelReadPairs rows fallback entry serialize D d0 own d1
          (next ((progRun d1.oracle (verifyI D (rustInput d0 (progRun d1.oracle code).1))).1 &&
            adm (progRun d1.oracle code).1)) st i o).map Prod.fst,
          d1.oracle qry = d2.oracle qry :=
        fun qry hqry => hreads qry (by
          dsimp only [fnModelReadPairs]
          rw [List.map_append, List.map_append]
          exact List.mem_append_right _ hqry)
      rcases ih _ q2 k' n st i (j + 1) o (hnext _) hrc hrest with ⟨hr, hp, hg⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [fnModelReadPairs]; rw [hr, hver, hcode]
      · dsimp only [fnModelPoleHit]; rw [hp, hver, hcode]
      · dsimp only [fnGame]
        rw [trace_bind_run, trace_bind_run]
        have hl1 := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := WireI) (Ctx := Unit) .requester d1.oracle code
        have hl2 := trace_lift_run_fst_snd (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := WireI) (Ctx := Unit) .requester d2.oracle code
        dsimp only
        rw [hl1.1, hl1.2, hl2.1, hl2.2]
        have hmv : modelVerdict D d0 d1.oracle (progRun d1.oracle code).1 =
            modelVerdict D d0 d2.oracle (progRun d2.oracle code).1 := by
          unfold modelVerdict
          rw [hver, hcode]
        have hmv' : modelVerdict D d0 d2.oracle (progRun d2.oracle code).1 =
            ((progRun d1.oracle (verifyI D (rustInput d0 (progRun d1.oracle code).1))).1 &&
              adm (progRun d1.oracle code).1) := hmv.symm
        dsimp only [HonestCall.Trace.run]
        rw [hmv, hcode, hmv']
        exact congrArg (fun z => (z.1, _ ++ _ :: z.2)) hg
  | advance p next ih =>
    intro q k n st i j o hB hrc hreads
    rcases ih q k n st i j o hB hrc hreads with ⟨hr, hp, hg⟩
    refine ⟨hr, hp, ?_⟩
    simp only [fnGame, HonestCall.Trace.run, hg]

/-- Pure-model bad event on `A'`: redirect under `Fmodel + modelVerdict`, or all-slots pole,
or Merkle collision / circle-step hit on `fnModelReadPairs`. -/
def PureModelBad {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) : Prop :=
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  IdxRedirectContract realSourceParser
    (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      (Fmodel rows fallback entry serialize)
      (fun _ _ => ()) (pubOfIdx d0) (modelVerdict D d0) own initial.nonces () A' d) ∨
  fnModelPoleHit rows fallback entry serialize D d0 own d A' initial.nonces 0 0 = true ∨
  BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (realNtot b)
    (fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0, ()) ∨
  CircleStepHit (fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0)

/-! ## 3. Deterministic Implication (`FmodelAllSlots + rustVerdict` → `PureModelBad`) -/

private theorem fnGame_allSlots_rust_diverge_core {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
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
  | stop b =>
    intro st i j o pre _ _ hne; exact absurd rfl hne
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
        let callReads := (AspisV8R19.MemoizedProgramLaw.eval d.oracle
          (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
            (d.samplerCoins i).realCoins) st)).1
        have hcons' : ∀ qa ∈ pre ++ callReads, qa.2 = d.oracle qa.1 := by
          intro qa hqa
          rcases List.mem_append.mp hqa with h1 | h2
          · exact hcons qa h1
          · exact memoEval_consistent d.oracle _ qa h2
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
                (AspisV8R19.MemoizedProgramLaw.eval d.oracle
                  (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                    (d.samplerCoins i).realCoins) st)).2) else none))
              (AspisV8R19.MemoizedProgramLaw.eval d.oracle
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
            (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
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
      · exact progRun_consistent d.oracle (own o () x w) qa h2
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
    let rest := fnModelReadPairs rows fallback entry serialize D d0 own d
      (next (zv.1 && adm zc.1)) st i o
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
          · exact progRun_consistent d.oracle code qa h2
        · exact progRun_consistent d.oracle (verifyI D (rustInput d0 zc.1)) qa h3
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
              have := rustVerdict_true_adm ContractNe ContractReserve zc.1 d.oracle hr
              rw [ha] at this; exact absurd this (by decide)
          have hmf : modelVerdict D d0 d.oracle zc.1 = false := by
            simp [modelVerdict, ha]
          exact absurd (hrf.trans hmf.symm) hvEq
      have hne_ver : rustVerdict d.oracle zc.1 ≠ zv.1 := by
        intro heq; apply hvEq; simp [modelVerdict, hadm, zv, heq]
      have hcons_pc : ∀ qa ∈ pre ++ zc.2, qa.2 = d.oracle qa.1 := by
        intro qa hqa
        rcases List.mem_append.mp hqa with h1 | h2
        · exact hcons qa h1
        · exact progRun_consistent d.oracle code qa h2
      rcases rust_model_disagreement_single D d0 ContractNe ContractMap ContractAny ContractUnwrap
          ContractReserve ContractClone hBox zc.1 d.oracle (pre ++ zc.2) (pre ++ zc.2).length
          hcons_pc le_rfl hadm hne_ver with hcoll | ⟨_, hcoinc⟩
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

theorem fnLog_allSlots_rust_imp_pureModelBad {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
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
    (b : HonestCall.Budget)
    (A' : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA' : OwnInClass own b A')
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (hRed : IdxRedirectContract realSourceParser
      (fnLog (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.publicOf
        (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowed
        (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (FmodelAllSlots rows fallback entry serialize)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own initial.nonces () A' d)) :
    PureModelBad rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 own b A' d := by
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
    exact hRed
  · right
    have hlen : ([] ++ fnModelReadPairs rows fallback entry serialize D d0 own d A' initial.nonces 0 0).length ≤
        realNtot b := by
      simpa only [List.nil_append, realNtot] using
        fnModelReadPairs_length_le rows fallback entry serialize D d0 own d A'
          b.work b.submissions b.calls initial.nonces 0 0 hA'
    have hdiv := fnGame_allSlots_rust_diverge_core rows fallback entry distinct side initial simInitial
      cost charges serialize exposed D d0 own ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone hBox hearly hsuff d (realNtot b) A' initial.nonces 0 0 0 []
      (fun _ h => (List.not_mem_nil h).elim) hlen hrun
    simpa only [List.nil_append] using hdiv

/-! ## 4. Tagged Post-Hop Bridge (`PureModelBad` → `realLog` / `TablePoleAt`) -/

theorem not_disagreeSym_modelVerdict
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (C : CtxCampaign AspisRR.Public ManySpend.Request RplWire EntryContext Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    ¬ DisagreeSym RP.base Env (pubOf d0) adm (modelVerdict D d0) () C d := by
  intro RP Env hDis
  rcases hDis with ⟨sub, v, hmem, hne⟩
  rcases modelSubs_mem_decompose RP.base Env (pubOf d0) adm d C () RP.base.initial RP.base.simInitial
    0 0 0 sub v hmem with ⟨hv, _, _, _⟩
  apply hne
  have hver : Env.verify (pubOf d0 sub) = verifyI D (rustInput d0 sub) :=
    modelEnvT_hver (F := F) (MultiTable.Seed rows) D rustParser (pubOf d0 sub)
  rw [hver] at hv
  simp only [modelVerdict, ← hv]

private theorem logReads_lift_prog {Public Request Publication Ctx R : Type}
    (o : Origin) (H : Bytes → State) (p : HonestCall.Program Bytes State R) :
    logReads ((HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).run H).2 = (progRun H p).2 := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.lift, HonestCall.Trace.run, progRun, logReads, List.filterMap_cons]
    exact congrArg ((q, H q) :: ·) (ih (H q))

private theorem untagCtx_inlineCtxProg {Sub Ctx R : Type}
    (tagFn : State → Nat) (p : HonestCall.Program Bytes State R)
    (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx) :
    untagCtx tagFn (inlineCtxProg p cont) =
      inlineCtxProg p (fun r => untagCtx tagFn (cont r)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [inlineCtxProg, untagCtx]
    congr 1; funext a; exact ih a

private theorem toModel_inlineCtxProg_local {Public Witness Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (p : HonestCall.Program Q A R)
    (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx) :
    toModel (Witness := Witness) pubOf adm (inlineCtxProg p cont) =
      askProg p (fun r => toModel (Witness := Witness) pubOf adm (cont r)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [inlineCtxProg, toModel, askProg]
    congr 1; funext a; exact ih a

theorem inlineFree_ctxToOwn_local {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext a; exact inlineFree_ctxToOwn_local contextStep own (next a) c o
  | .call r deliver next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext y; exact inlineFree_ctxToOwn_local contextStep own (next y) c o
  | .submit code next, c, o => by
      simp only [ctxToOwn, inlineFree]
      congr 1; funext v; exact inlineFree_ctxToOwn_local contextStep own (next v) c o
  | .advance proposed next, c, o => by
      simp only [ctxToOwn, inlineFree]
      exact congrArg (CtxCampaign.advance proposed)
        (inlineFree_ctxToOwn_local contextStep own next (contextStep c proposed) o)

private theorem checkedCall_real_eval
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (i : Nat) (r : ManySpend.Request) (st ss : WalletStore)
    (hallow : Allowed (Multi.schedulePolicy rows entry) r) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
      (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
        (d.samplerCoins i).realCoins) st.nonces)
    ((checkedCall RP.base .real d i () r st ss).run d.oracle).1.2.1.nonces = z.2.store ∧
    logReads ((checkedCall RP.base .real d i () r st ss).run d.oracle).2 = z.1 ∧
    ((checkedCall RP.base .real d i () r st ss).run d.oracle).1.1 =
      ManySpend.PublicProvider.nativeReply serialize r.publicInput (d.samplerCoins i).realCoins z.2 := by
  intro RP z
  have hdec : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true :=
    @decide_eq_true _ (RP.base.allowedDecidable () r) hallow
  let s1 := withCoins50 (fmodelInput rows fallback entry r) (d.samplerCoins i).realCoins
  let s2 := withCoins50
    (ManySpend.input pivot
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.g
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.base
      (protocolLayout (rows (Multi.lookup rows fallback r.publicInput)).protocol)
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.words
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.tower
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.ext
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.terminal
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.domain
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.queryPoint
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.foldPoint
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.earlyGuard
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.traceGuard
      (rows (Multi.lookup rows fallback r.publicInput)).protocol.guard4
      (rows (Multi.lookup rows fallback r.publicInput)).aw
      (rows (Multi.lookup rows fallback r.publicInput)).ae
      (Multi.scheduleFamily rows entry r.note) r.publicInput st.history)
    (d.samplerCoins i).realCoins
  have hhist : honestCallGuarded21 s1 st.nonces = honestCallGuarded21 s2 st.nonces :=
    (ManySpend2.HistoryInert.honest_inert s1 st.history st.nonces).symm
  unfold checkedCall phaseCall
  simp only [hdec, ↓reduceIte]
  dsimp only [HonestCall.Trace.run]
  rw [trace_bind_run]
  dsimp only [HonestCall.Trace.run]
  rw [trace_bind_run]
  have hsamp : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := RplWire) (Ctx := Unit) (.sampler i)
      (.done ((d.samplerCoins i).realCoins, st))).run d.oracle) =
      (((d.samplerCoins i).realCoins, st), []) := rfl
  simp only [RP, MultiTable.provider, HonestCall.Provider.honest, hsamp, List.nil_append,
    List.append_nil, HonestCall.Trace.run]
  erw [ManySpend.PublicProvider.nativeCode_run]
  have hmap : ∀ l : List (Bytes × State),
      logReads (l.map (fun qa => HonestCall.Entry.read (Public := AspisRR.Public)
        (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
        (.code i) qa.1 qa.2)) = l := by
    intro l; induction l with | nil => rfl | cons hd tl ih => simp [logReads, ih]
  dsimp only [z]
  rw [← hhist]
  refine ⟨rfl, ?_, rfl⟩
  have hconsEv : ∀ (e : HonestCall.Event AspisRR.Public ManySpend.Request RplWire Unit)
      (l : List (HonestCall.Entry AspisRR.Public ManySpend.Request RplWire Bytes State Unit)),
      logReads (HonestCall.Entry.event e :: l) = logReads l := fun _ _ => rfl
  rw [hconsEv, hconsEv, hconsEv, hconsEv, hmap]

private def observeProg {Q A Store R : Type} (obs : Q → A → Store → Store) (H : Q → A) :
    HonestCall.Program Q A R → Store → Store
  | .done _, st => st
  | .ask q next, st => observeProg obs H (next (H q)) (obs q (H q) st)

private def readsProg {Q A R : Type} (H : Q → A) :
    HonestCall.Program Q A R → OracleState Q A → OracleState Q A
  | .done _, os => os
  | .ask q next, os => readsProg H (next (H q)) { os with reads := (q, .requester) :: os.reads }

private theorem readsProg_patches {Q A R : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) (os : OracleState Q A) :
    (readsProg H p os).patches = os.patches := by
  induction p generalizing os with
  | done _ => rfl
  | ask q next ih => exact ih (H q) { os with reads := (q, .requester) :: os.reads }

private theorem observeProg_nonces {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    {R : Type} (H : Bytes → State) (p : HonestCall.Program Bytes State R) (st : WalletStore) :
    (observeProg (MultiTable.provider rows fallback entry side initial simInitial cost charges
      serialize exposed).base.observeRead H p st).nonces = st.nonces := by
  induction p generalizing st with
  | done _ => rfl
  | ask q next ih => exact ih (H q) _

private theorem external_run
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : HonestCall.Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (origin : HonestCall.Origin) (H : Q → A) (p : HonestCall.Program Q A R) (st : Store) (ss : SimStore) :
    (HonestCall.external P origin p st ss).run H =
      (((progRun H p).1, observeProg P.observeRead H p st, observeProg P.simObserveRead H p ss),
       (progRun H p).2.map (fun qa => HonestCall.Entry.read origin qa.1 qa.2)) := by
  induction p generalizing st ss with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.external, HonestCall.Trace.run, progRun, observeProg, ih]
    rfl

private theorem seek_askProg_real
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed)
    (kSel : Nat) (d : HonestCall.Draw Secrets Q A Seed)
    (p : HonestCall.Program Q A R)
    (k : R → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat)
    (os : OracleState Q A) (hpatch : os.patches = []) :
    ((seek RP Env (fun _ => .real) kSel d (askProg p k) c st ss i j o).runFrom d.oracle os).result =
      ((seek RP Env (fun _ => .real) kSel d (k (progRun d.oracle p).1) c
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

private theorem askProg_run_reads_obs
    {Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Unit Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : HonestCall.Draw Unit Bytes State Seed)
    (p : HonestCall.Program Bytes State R)
    (k : R → Campaign Public Witness Request Publication Bytes State Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    logReads ((HonestCall.game P Env .real d (askProg p k) c st ss i j o).run d.oracle).2 =
      (progRun d.oracle p).2 ++
        logReads ((HonestCall.game P Env .real d (k (progRun d.oracle p).1) c
          (observeProg P.observeRead d.oracle p st)
          (observeProg P.simObserveRead d.oracle p ss) i j o).run d.oracle).2 := by
  induction p generalizing st ss with
  | done r => rfl
  | ask q next ih =>
    simp only [askProg, HonestCall.game, HonestCall.Trace.run, progRun, observeProg, logReads,
      List.filterMap_cons, List.cons_append]
    exact congrArg ((q, d.oracle q) :: ·)
      (ih (d.oracle q) (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss))

theorem fnModel_reads_and_pole_tagged {W : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (d : HonestCall.Draw Unit Bytes State (MultiTable.Seed rows))
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    ∀ (stN : NonceStore) (st : WalletStore) (ss : WalletStore)
      (i j o o' q k n : Nat) (os : OracleState Bytes State),
      st.nonces = stN →
      os.patches = [] →
      OwnCampBounded own q k n C →
      (∀ t < n, TaggedCoins tagFn (d.samplerCoins (i + t)).realCoins) →
      let Cmod := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
        (untagCtx tagFn (inlineFree (fun _ _ => ()) own C () o'))
      fnModelReadPairs rows fallback entry serialize D d0 own d C stN i o' =
        logReads ((HonestCall.game RP.base Env .real d Cmod () st ss i j o).run d.oracle).2 ∧
      (fnModelPoleHit rows fallback entry serialize D d0 own d C stN i o' = true →
        ∃ kSel, i ≤ kSel ∧ kSel < i + n ∧
          ∃ r deliver next st' ss' j' o'',
            ((seek RP Env (fun _ => .real) kSel d Cmod () st ss i j o).runFrom d.oracle os).result =
              .selected () r deliver next st' ss' kSel j' o'' ∧
            Allowed (Multi.schedulePolicy rows entry) r ∧
            let s := MultiCandidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
            hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
              (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
                (guarded33 (withCoins50 s.s (d.samplerCoins kSel).realCoins) s.store)) = true) := by
  intro RP Env
  induction C with
  | stop b =>
    intro stN st ss i j o o' q k n os _ _ _ _
    refine ⟨rfl, fun h => by cases h⟩
  | ask qry next ih =>
    intro stN st ss i j o o' q k n os hst hpatch hB htag
    cases q with
    | zero => exact hB.elim
    | succ q' =>
      rcases ih (d.oracle qry) stN
        (RP.base.observeRead qry (d.oracle qry) st)
        (RP.base.simObserveRead qry (d.oracle qry) ss)
        i j o o' q' k n { os with reads := (qry, .requester) :: os.reads }
        hst hpatch (hB _) htag with ⟨hr, hp⟩
      refine ⟨?_, ?_⟩
      · simp only [fnModelReadPairs, inlineFree, untagCtx, toModel, HonestCall.game,
          HonestCall.Trace.run, logReads, List.filterMap_cons, hr]
      · intro hpole
        rcases hp hpole with ⟨kSel, hi1, hi2, r, del, nxt, st', ss', j', o'', hsel, hall, htr⟩
        refine ⟨kSel, hi1, hi2, r, del, nxt, st', ss', j', o'', ?_, hall, htr⟩
        simp only [inlineFree, untagCtx, toModel, seek, PTrace.runFrom, hpatch, effective, findPatch]
        simpa only [hpatch] using hsel
  | call r deliver next ih =>
    intro stN st ss i j o o' q k n os hst hpatch hB htag
    cases n with
    | zero => exact hB.elim
    | succ n' =>
      have htag0 : TaggedCoins tagFn (d.samplerCoins i).realCoins := by
        simpa only [Nat.add_zero] using htag 0 (Nat.zero_lt_succ n')
      have htag' : ∀ t < n', TaggedCoins tagFn (d.samplerCoins (i + 1 + t)).realCoins := by
        intro t ht
        have := htag (t + 1) (Nat.succ_lt_succ ht)
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
      by_cases hallow : Allowed (Multi.schedulePolicy rows entry) r
      · have hdec1 : @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true :=
          decide_eq_true hallow
        have hcc := checkedCall_real_eval rows fallback entry side initial simInitial
          cost charges serialize exposed d i r st ss hallow
        have hretag :
            (if deliver then some (ManySpend.PublicProvider.nativeReply serialize r.publicInput
              (d.samplerCoins i).realCoins
              (AspisV8R19.MemoizedProgramLaw.eval d.oracle
                (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                  (d.samplerCoins i).realCoins) stN)).2) else none).map
              (Option.map (fun w => (w, tagFn w.usedKey))) =
            if deliver then some (ManySpend.AttProvider.nativeReply serialize r.publicInput
              (d.samplerCoins i).realCoins
              (AspisV8R19.MemoizedProgramLaw.eval d.oracle
                (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                  (d.samplerCoins i).realCoins) stN)).2) else none := by
          have hfr := Fmodel_reply_retag rows fallback entry serialize tagFn r d.oracle
            (d.samplerCoins i).realCoins stN htag0
          cases deliver <;> simp only [Option.map_none, Option.map_some, Bool.false_eq_true, ↓reduceIte]
          congr 1
          rw [← attNativeReply_map_fst]
          exact hfr
        let cc := checkedCall RP.base .real d i () r st ss
        have hemb := runFrom_embed d.oracle cc os hpatch
        rcases ih _ _
          (cc.run d.oracle).1.2.1
          (cc.run d.oracle).1.2.2
          (i + 1) j o o' q k n'
          ((embed cc).runFrom d.oracle os).final
          (by rw [hcc.1, hst]) hemb.2.2 (hB _) htag' with ⟨hr, hp⟩
        refine ⟨?_, ?_⟩
        · dsimp only [fnModelReadPairs, inlineFree, untagCtx, toModel, HonestCall.game]
          rw [if_pos hdec1]
          rw [trace_bind_run]
          dsimp only [HonestCall.Trace.run]
          have hconsEv : ∀ (e : HonestCall.Event AspisRR.Public ManySpend.Request RplWire Unit)
              (l : List (HonestCall.Entry AspisRR.Public ManySpend.Request RplWire Bytes State Unit)),
              logReads (HonestCall.Entry.event e :: l) = logReads l := fun _ _ => rfl
          change _ ++ fnModelReadPairs rows fallback entry serialize D d0 own d _ _ _ _ =
            logReads ((cc.run d.oracle).2 ++ HonestCall.Entry.event _ :: _)
          rw [logReads_append, hconsEv, hcc.2.1, hst]
          have hrep : (cc.run d.oracle).1.1 =
              ManySpend.PublicProvider.nativeReply serialize r.publicInput (d.samplerCoins i).realCoins
                (AspisV8R19.MemoizedProgramLaw.eval d.oracle
                  (honestCallGuarded21 (withCoins50 (fmodelInput rows fallback entry r)
                    (d.samplerCoins i).realCoins) stN)).2 := by
            rw [← hst]; exact hcc.2.2
          rw [hrep, hretag]
          exact congrArg (_ ++ ·) hr
        · intro hpole
          dsimp only [fnModelPoleHit] at hpole
          rw [if_pos hdec1] at hpole
          rcases Bool.or_eq_true _ _ |>.mp hpole with hhere | hlater
          · refine ⟨i, le_rfl, by omega, r, deliver,
              fun rep => toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
                (untagCtx tagFn (inlineFree (fun _ _ => ()) own
                  (next (rep.map (Option.map (fun w => (w, tagFn w.usedKey))))) () o')),
              st, ss, j, o, ?_, hallow, ?_⟩
            · simp only [inlineFree, untagCtx, toModel, seek, ↓reduceIte, PTrace.runFrom]
            · have hhistG :
                  guarded33 (withCoins50 (fmodelInput rows fallback entry r)
                    (d.samplerCoins i).realCoins) stN =
                  guarded33 (withCoins50
                    (MultiCandidates.dataAt rows fallback
                      ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st⟩).s
                    (d.samplerCoins i).realCoins) st.nonces := by
                rw [← hst]
                exact (ManySpend2.HistoryInert.guarded33_inert
                  (withCoins50 (fmodelInput rows fallback entry r) (d.samplerCoins i).realCoins)
                  st.history st.nonces).symm
              dsimp only [MultiCandidates.dataAt, AdaptivePublic.candidateData]
              change hasAllSlotsPoleTrace _ _ _ _ (eval (nativeLabelHash36s d.oracle)
                (guarded33 (withCoins50
                  (MultiCandidates.dataAt rows fallback
                    ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st⟩).s
                  (d.samplerCoins i).realCoins) st.nonces)) = true
              rw [← hhistG]
              exact hhere
          · rcases hp hlater with ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
            have him : i ≠ kSel := by omega
            refine ⟨kSel, by omega, by omega, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
            dsimp only [inlineFree, untagCtx, toModel]
            simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
            rw [hemb.1, hcc.2.2, hst, hretag]
            exact hsel
      · have hdec1 : ¬ @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _) = true := by
          simp [hallow]
        have hdec2 : @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = false :=
          @decide_eq_false _ (RP.base.allowedDecidable () r) hallow
        let cc := checkedCall RP.base .real d i () r st ss
        have hemb := runFrom_embed d.oracle cc os hpatch
        have hccN : cc.run d.oracle =
            ((none, st, ss),
              [.event (.request i r (RP.base.publicOf d.family () r)),
               .event (.checked i (RP.base.publicOf d.family () r) false)]) := by
          dsimp only [cc]; unfold checkedCall; simp only [hdec2, Bool.false_eq_true, ↓reduceIte]; rfl
        have hcond :
            (if deliver then some (none : Reply RplWire) else none).map
              (Option.map (fun w => (w, tagFn w.usedKey))) =
            if deliver then some (none : Reply WireI) else none := by
          cases deliver <;> rfl
        rcases ih (if deliver then some none else none) stN st ss (i + 1) j o o' q k n'
          ((embed cc).runFrom d.oracle os).final hst hemb.2.2 (hB _) htag' with ⟨hr, hp⟩
        refine ⟨?_, ?_⟩
        · dsimp only [fnModelReadPairs, inlineFree, untagCtx, toModel, HonestCall.game]
          rw [if_neg hdec1]
          rw [trace_bind_run, hccN]
          dsimp only [logReads]
          rw [hcond]
          exact hr
        · intro hpole
          dsimp only [fnModelPoleHit] at hpole
          rw [if_neg hdec1] at hpole
          rcases hp hpole with ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
          have him : i ≠ kSel := by omega
          refine ⟨kSel, by omega, by omega, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
          dsimp only [inlineFree, untagCtx, toModel]
          simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
          rw [hemb.1, hccN, hcond]
          exact hsel
  | prove x w next ih =>
    intro stN st ss i j o o' q k n os hst hpatch hB htag
    rcases hB with ⟨q1, q2, _, _, hnext⟩
    have hmod :
        toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
          (untagCtx tagFn (inlineFree (fun _ _ => ()) own (.prove x w next) () o')) =
        askProg (own o' () x w) (fun rep =>
          toModel (Witness := ManySpend.Witness F) (pubOf d0) adm
            (untagCtx tagFn (inlineFree (fun _ _ => ()) own (next rep) () (o' + 1)))) := by
      dsimp only [inlineFree]
      rw [untagCtx_inlineCtxProg, toModel_inlineCtxProg_local]
    rcases ih (progRun d.oracle (own o' () x w)).1 stN
      (observeProg RP.base.observeRead d.oracle (own o' () x w) st)
      (observeProg RP.base.simObserveRead d.oracle (own o' () x w) ss)
      i j o (o' + 1) q2 k n (readsProg d.oracle (own o' () x w) os)
      (by rw [observeProg_nonces]; exact hst)
      (by rw [readsProg_patches, hpatch]) (hnext _) htag with ⟨hr, hp⟩
    refine ⟨?_, ?_⟩
    · dsimp only [fnModelReadPairs]
      rw [hmod, askProg_run_reads_obs]
      rw [← hr]
    · intro hpole
      dsimp only [fnModelPoleHit] at hpole
      rcases hp hpole with ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
      refine ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
      rw [hmod, seek_askProg_real RP Env kSel d (own o' () x w) _ () st ss i j o os hpatch]
      exact hsel
  | submit code next ih =>
    intro stN st ss i j o o' q k n os hst hpatch hB htag
    cases k with
    | zero => exact hB.elim
    | succ k' =>
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      let zc := progRun d.oracle code
      let zv := progRun d.oracle (verifyI D (rustInput d0 zc.1))
      have hver : Env.verify (pubOf d0 zc.1) = verifyI D (rustInput d0 zc.1) :=
        modelEnvT_hver (F := F) (MultiTable.Seed rows) D rustParser (pubOf d0 zc.1)
      let st1 := observeProg RP.base.observeRead d.oracle code st
      let ss1 := observeProg RP.base.simObserveRead d.oracle code ss
      let os1 := readsProg d.oracle code os
      have hpatch1 : os1.patches = [] := by rw [readsProg_patches, hpatch]
      have hst1 : st1.nonces = stN := by rw [observeProg_nonces]; exact hst
      let st2 := observeProg RP.base.observeRead d.oracle (verifyI D (rustInput d0 zc.1)) st1
      let ss2 := observeProg RP.base.simObserveRead d.oracle (verifyI D (rustInput d0 zc.1)) ss1
      have hst2 : st2.nonces = stN := by rw [observeProg_nonces]; exact hst1
      let tV := HonestCall.external RP.base (.verifier j) (Env.verify (pubOf d0 zc.1)) st1 ss1
      have hembV := runFrom_embed d.oracle tV os1 hpatch1
      have htVrun : tV.run d.oracle =
          ((zv.1, st2, ss2),
           zv.2.map (fun qa => HonestCall.Entry.read (Public := AspisRR.Public)
             (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
             (.verifier j) qa.1 qa.2)) := by
        dsimp only [tV, zv, st2, ss2]
        rw [hver]
        exact external_run RP.base (.verifier j) d.oracle (verifyI D (rustInput d0 zc.1)) st1 ss1
      have hmapV : ∀ l : List (Bytes × State),
          logReads (l.map (fun qa => HonestCall.Entry.read (Public := AspisRR.Public)
            (Request := ManySpend.Request) (Publication := RplWire) (Ctx := Unit)
            (.verifier j) qa.1 qa.2)) = l := by
        intro l; induction l with | nil => rfl | cons hd tl ih => simp [logReads, ih]
      rcases ih (zv.1 && adm zc.1) stN st2 ss2 i (j + 1) o o' q2 k' n
        ((embed tV).runFrom d.oracle os1).final hst2 hembV.2.2 (hnext _) htag with ⟨hr, hp⟩
      refine ⟨?_, ?_⟩
      · dsimp only [fnModelReadPairs, inlineFree, untagCtx, toModel]
        rw [askProg_run_reads_obs]
        dsimp only [HonestCall.game, HonestCall.external, HonestCall.Trace.run]
        rw [trace_bind_run]
        dsimp only [HonestCall.Trace.run]
        rw [trace_bind_run]
        dsimp only [HonestCall.Trace.run]
        have hconsEv : ∀ (e : HonestCall.Event AspisRR.Public ManySpend.Request RplWire Unit)
            (l : List (HonestCall.Entry AspisRR.Public ManySpend.Request RplWire Bytes State Unit)),
            logReads (HonestCall.Entry.event e :: l) = logReads l := fun _ _ => rfl
        change (zc.2 ++ zv.2) ++ fnModelReadPairs rows fallback entry serialize D d0 own d _ _ _ _ =
          zc.2 ++ logReads ([] ++ ((tV.run d.oracle).2 ++ HonestCall.Entry.event _ :: _))
        rw [List.nil_append, logReads_append, hconsEv, htVrun, hmapV, List.append_assoc]
        exact congrArg (fun l => zc.2 ++ (zv.2 ++ l)) hr
      · intro hpole
        dsimp only [fnModelPoleHit] at hpole
        rcases hp hpole with ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', hsel, hall', htr'⟩
        refine ⟨kSel, hi1, hi2, r', del', nxt', st', ss', j', o'', ?_, hall', htr'⟩
        dsimp only [inlineFree, untagCtx, toModel]
        rw [seek_askProg_real RP Env kSel d code _ () st ss i j o os hpatch]
        dsimp only [seek, HonestCall.external]
        rw [runFrom_bind]
        dsimp only [embed, PTrace.runFrom]
        change (((embed tV).bind _).runFrom d.oracle os1).result = _
        rw [runFrom_bind]
        dsimp only [PTrace.runFrom]
        rw [hembV.1, htVrun]
        exact hsel
  | advance _ next ih =>
    intro stN st ss i j o o' q k n os hst hpatch hB htag
    rcases ih stN st ss i j o o' q k n os hst hpatch hB htag with ⟨hr, hp⟩
    refine ⟨?_, ?_⟩
    · simpa only [fnModelReadPairs, inlineFree, untagCtx, toModel, HonestCall.game,
        HonestCall.Trace.run, logReads, List.filterMap_cons] using hr
    · intro hpole
      exact hp hpole

end PureModel

end AspisRRPage
