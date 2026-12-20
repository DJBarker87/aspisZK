import E2ETheoremB4Run

/-!
# E2ETheoremB5Run — Ordered Receipt-List Synchronisation and Submitting-Adversary Nontriviality (Theorem B5)

Extends `E2ETheoremB4Run` (kept untouched) with three results addressing `AUDIT-B4.md`
Findings 3, 4, and 6:

1. **Ordered receipt-list synchronisation (`driver5_sync_sublist_of_fresh_nz`)**:
   On `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`, the entire chronologically ordered
   list `f1ReceiptVerdicts` of non-idle F1 verifier receipts from `driver4` is a `List.Sublist`
   of `HonestCall.visible f2Log` from `Fwallet`'s `fnGame` (preserving chronological order and
   multiplicity, not merely set membership).  `E2ETheoremB5` then proves explicitly why this
   sublist correspondence suffices for the probability transfer onto `unifiedSeedMass` without
   requiring whole-trace or internal-store equality.
2. **Exact characterization of `extractedPoolCalls` and nontriviality for submitting adversaries**:
   - `stopped_adversary_calls_empty_b5`: a stopped adversary (`UnifiedAdversary4.stop ()`) emits
     only `idleNoopCall` frames, so `extractedPoolCalls = []` and `f1ReceiptVerdicts = []`.
   - `extractedPoolCalls_nonempty_iff`: `extractedPoolCalls pool (frames.map ShaFrame.visible) ≠ []`
     iff at least one round executed a succeeding `.terminal` call targeting `pool`.
   - `submitting_adversary_emits_terminal_b5`: every adversary whose first Pool submission
     (`stepSeg4`) is a succeeding `.terminal` call targeting `pool` under `1 ≤ b.submissions`
     produces a nonempty `extractedPoolCalls` containing that call and a nonempty
     `f1ReceiptVerdicts` whose head verdict appears in `HonestCall.visible f2Log` on
     `KeysFresh ∧ AllBatchNonZeroTape0`.
3. **Exact SHA-256 cap breakdown (`honestCallShaCap_breakdown`)**:
   Proves `honestCallShaCap = 8 + 8 * 3552902 + (136 + 1390)` (`= 28,424,750`), documenting
   the exact prover read-envelope breakdown (`8` upload-key derivations + `8` retry attempts
   at `3,552,902` each + `136` pack + `1,390` verify_unobserved).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB5

open Classical
open Aeneas Aeneas.Std
open AspisX2
open ProverAspis PVQM31
open V1Close
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisE2E.PortH AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.CampaignTrace
open AspisE2E.TheoremB3 (toV8Prog toHonestProg callReceiptContext callSucceededBool
  extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB4.UnifiedAdversary4
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (realKDF)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.PoolRR (PoolTerminalCall)
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.RrFix
open ManySpend.Capacity (providerReadCap providerReadCap_eq native_read_envelope)
open HonestCall HonestCall.Rev2
open AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRRPageOut3Call (Fwallet walletPostReply Fwallet_fresh_nz_step)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Final7 (walletPostProg7Map)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

/-! ## 1. Exact SHA-256 Cap Breakdown (Requirement 6 / AUDIT-B4 Finding 6) -/

/-- Exact arithmetic breakdown of `honestCallShaCap`:
- `8` upload-key derivations (`upload.rs:62`, `cwsAddr`),
- `8 * 3,552,902 = 28,423,216` (`providerReadCap`, 8 retry attempts of `honestCallGuarded21`),
- `136 + 1,390 = 1,526` (`pubFinishQueriesCore`, `pack` + `verify_unobserved`). -/
theorem honestCallShaCap_breakdown :
    honestCallShaCap = 8 + 8 * 3552902 + (136 + 1390) := by
  rw [honestCallShaCap_eq]

/-! ## 2. Ordered Receipt-Verdict Projection and Sublist Synchronisation (Requirement 4) -/

/-- Chronologically ordered list of verifier-receipt verdicts emitted by all non-idle frames
of `driver4`. -/
def f1ReceiptVerdicts (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (otherProgId : solana_pubkey.Pubkey) (H : Bytes → State) (frames : List (ShaFrame Unit)) :
    List (HonestCall.Seen AspisRR.Public ManySpend.Request WireI Bytes State Unit) :=
  (frames.filter (fun f => decide (f.call ≠ idleNoopCall otherProgId))).map
    (fun f => HonestCall.Seen.verdict
      (pubOfIdx d0 (callReceiptContext dc lc padding f.call f.answer))
      (rustVerdict H (callReceiptContext dc lc padding f.call f.answer)))

private theorem ownCampBounded_scriptBindDriver5 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) :
    ∀ q sub calls,
      OwnCampBounded own q sub calls ((scriptBindDriver p k).project realKDF) →
      let ev := eval H (toV8Prog (p.sha realKDF))
      ev.1.length ≤ q ∧
      OwnCampBounded own (q - ev.1.length) sub calls ((k ev.2).project realKDF) := by
  induction p with
  | done r =>
    intro q sub calls hB
    exact ⟨Nat.zero_le _, by simpa [scriptBindDriver, AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval] using hB⟩
  | ask qry f ih =>
    intro q sub calls hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      obtain ⟨hLen, hNext⟩ := ih (H qry) q' sub calls (hB (H qry))
      refine ⟨Nat.succ_le_succ hLen, ?_⟩
      simpa [AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval, Nat.succ_sub_succ] using hNext
  | derive pt f ih =>
    intro q sub calls hB
    exact ih (realKDF pt) q sub calls hB

private theorem ownCampBounded_progBindDriver5 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) :
    ∀ q sub calls,
      OwnCampBounded own q sub calls ((progBindDriver p k).project realKDF) →
      let ev := eval H p
      ev.1.length ≤ q ∧
      OwnCampBounded own (q - ev.1.length) sub calls ((k ev.2).project realKDF) := by
  induction p with
  | done r =>
    intro q sub calls hB
    exact ⟨Nat.zero_le _, by simpa [progBindDriver, eval] using hB⟩
  | ask qry f ih =>
    intro q sub calls hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      obtain ⟨hLen, hNext⟩ := ih (H qry) q' sub calls (hB (H qry))
      refine ⟨Nat.succ_le_succ hLen, ?_⟩
      simpa [eval, Nat.succ_sub_succ] using hNext

private theorem replayToNextPoolCall4_cached_prefix5 {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (hist : ShaHistory)
    (hCons : ∀ p ∈ hist, p.2 = H p.1)
    (a : UnifiedAdversary4 W) :
    ∀ (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA)
      (prior : List ((c : ShaCall Unit) × c.Answer)),
      match prior with
      | [] =>
        let seg := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        let ev := eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)
        ev.1.length ≤ seg.1.length ∧
        (∀ qa ∈ seg.1, qa ∈ hist ∨ qa ∈ ev.1) ∧
        (match seg.2 with
         | none => ev.2 = idleNoopCall otherProgId
         | some tup => ev.2 = tup.1)
      | ⟨c0, ans0⟩ :: rest =>
        let seg := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        (∀ qa ∈ seg.1, qa ∈ hist) →
        match seg.2 with
        | none =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          ([], idleNoopCall otherProgId)
        | some (_, cont, ci', i', oi', sm', u') =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist (cont c0 ans0) rest ci' i' oi' sm' u') := by
  induction a with
  | stop _ =>
    intro _ _ _ _ _ prior
    cases prior with
    | nil => exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | cons _ _ => intro _; dsimp only [stepSeg4, replayToNextPoolCall4]; rfl
  | ask qry cont ih =>
    intro callIdx idx ownIdx stM u prior
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      cases hLook : lookupShaHist hist qry with
      | some st =>
        have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
        subst hst
        have hRec := ih (H qry) callIdx idx ownIdx stM u []
        dsimp only at hRec ⊢
        refine ⟨Nat.le_trans hRec.1 (Nat.le_succ _), fun qa hqa => ?_, hRec.2.2⟩
        rcases List.mem_cons.mp hqa with rfl | htail
        · left
          unfold lookupShaHist at hLook
          cases hf : hist.find? (fun p => decide (p.1 = qry)) with
          | none => rw [hf] at hLook; cases hLook
          | some p =>
            rw [hf] at hLook
            have hpDec : decide (p.1 = qry) = true := List.find?_some (p := fun x : Bytes × State => decide (x.1 = qry)) hf
            have hpEq : p = (qry, H qry) := Prod.ext (of_decide_eq_true hpDec) (Option.some.inj hLook)
            exact hpEq ▸ List.mem_of_find?_eq_some hf
        · exact hRec.2.1 qa htail
      | none =>
        have hRec := ih (H qry) callIdx idx ownIdx stM u []
        dsimp only at hRec ⊢
        simp only [eval, List.length_cons]
        refine ⟨Nat.succ_le_succ hRec.1, fun qa hqa => ?_, hRec.2.2⟩
        rcases List.mem_cons.mp hqa with rfl | htail
        · exact Or.inr List.mem_cons_self
        · rcases hRec.2.1 qa htail with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hHead : (qry, H qry) ∈ hist := hCached (qry, H qry) List.mem_cons_self
      obtain ⟨st, hLook⟩ := lookupShaHist_isSome_of_mem hist qry (H qry) hHead
      have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
      subst hst
      simp only [replayToNextPoolCall4, hLook]
      exact ih (H qry) callIdx idx ownIdx stM u (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_cons_of_mem _ hqa))
  | derive pt cont ih =>
    intro callIdx idx ownIdx stM u prior
    exact ih (realKDF pt) callIdx idx ownIdx stM u prior
  | prove x w cont ih =>
    intro callIdx idx ownIdx stM u prior
    have hRep := eval_replayV8Prog_val_and_le H hist hCons (toV8Prog (own ownIdx () x w))
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      simp only [eval_bind, hRep.1, List.length_append]
      have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u []
      dsimp only at hRec ⊢
      refine ⟨Nat.add_le_add hRep.2.1 hRec.1, fun qa hqa => ?_, hRec.2.2⟩
      rcases List.mem_append.mp hqa with h1 | h2
      · rcases hRep.2.2 qa h1 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_left _ hr)
      · rcases hRec.2.1 qa h2 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hr)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons (toV8Prog (own ownIdx () x w))
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
      exact ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_append_right _ hqa))
  | call req del cont ih =>
    intro callIdx idx ownIdx stM u prior
    have hRep := eval_replayV8Prog_val_and_le H hist hCons
      (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      simp only [eval_bind, hRep.1, List.length_append]
      have hRec := ih (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none)
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2 []
      dsimp only at hRec ⊢
      refine ⟨Nat.add_le_add hRep.2.1 hRec.1, fun qa hqa => ?_, hRec.2.2⟩
      rcases List.mem_append.mp hqa with h1 | h2
      · rcases hRep.2.2 qa h1 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_left _ hr)
      · rcases hRec.2.1 qa h2 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hr)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons
        (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
      exact ih (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none)
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2 (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_append_right _ hqa))
  | submitPool p cont =>
    intro callIdx idx ownIdx stM u prior
    cases prior with
    | nil =>
      have hRep := eval_replayV8Prog_val_and_le H hist hCons (toV8Prog (p.sha realKDF))
      exact ⟨hRep.2.1, hRep.2.2, hRep.1⟩
    | cons hd rest =>
      intro _
      rcases hd with ⟨c0, ans0⟩
      rfl

private def PrefixAligned5 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State)
    (fullAdv : UnifiedAdversary4 W) (u0 : UA) :
    List ((c : ShaCall Unit) × c.Answer) → ShaHistory →
    Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA) → Prop
  | prior, hist, target =>
    (∀ p ∈ hist, p.2 = H p.1) ∧
    ∀ (hist' : ShaHistory), (∀ p ∈ hist', p.2 = H p.1) → (∀ qa ∈ hist, qa ∈ hist') →
      ∀ (extra : List ((c : ShaCall Unit) × c.Answer)),
        eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist' fullAdv (prior ++ extra) 0 0 0 [] u0) =
        match target with
        | none => ([], idleNoopCall otherProgId)
        | some (a, callIdx, idx, ownIdx, stM, u) =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist' a extra callIdx idx ownIdx stM u)

private theorem prefixAligned5_init {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (fullAdv : UnifiedAdversary4 W) (u0 : UA) :
    PrefixAligned5 dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId H fullAdv u0 [] [] (some (fullAdv, 0, 0, 0, [], u0)) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ _ => rfl⟩

private theorem fnGame_scriptBindDriver_sublist {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed)
    (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
    (k : α → OwnDriver W EntryContext Unit)
    (st : Store) (i j o : Nat) :
    (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((k (eval d.oracle (toV8Prog (p.sha realKDF))).2).project realKDF) () st i j o).run d.oracle).2).Sublist
    (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((scriptBindDriver p k).project realKDF) () st i j o).run d.oracle).2) := by
  induction p with
  | done r => exact List.Sublist.refl _
  | ask qry f ih =>
    have hRec := ih (d.oracle qry)
    simp only [scriptBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
      HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
    exact List.Sublist.cons _ hRec
  | derive pt f ih => exact ih (realKDF pt)

private theorem fnGame_progBindDriver_sublist {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit)
    (st : Store) (i j o : Nat) :
    (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((k (eval d.oracle p).2).project realKDF) () st i j o).run d.oracle).2).Sublist
    (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((progBindDriver p k).project realKDF) () st i j o).run d.oracle).2) := by
  induction p with
  | done r => exact List.Sublist.refl _
  | ask qry f ih =>
    have hRec := ih (d.oracle qry)
    simp only [progBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
      HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
    exact List.Sublist.cons _ hRec

private theorem fnGame_lift_visible_sublist {Store : Type}
    (origin : HonestCall.Origin) (p : HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (cont : Reply WireI → HonestCall.Trace AspisRR.Public ManySpend.Request WireI Bytes State Unit (Bool × Store)) :
    (visible ((cont (eval H (toV8Prog p)).2).run H).2).Sublist
    (visible (((HonestCall.lift origin p).bind cont).run H).2) := by
  induction p with
  | done r => exact List.Sublist.refl _
  | ask qry f ih =>
    have hRec := ih (H qry)
    change (visible ((cont (eval H (toV8Prog (f (H qry)))).2).run H).2).Sublist
      (visible (HonestCall.Entry.read origin qry (H qry) ::
        (((HonestCall.lift origin (f (H qry))).bind cont).run H).2))
    unfold visible
    rw [List.filterMap_cons]
    cases HonestCall.visibleEntry (HonestCall.Entry.read origin qry (H qry)) with
    | none => exact hRec
    | some _ => exact List.Sublist.cons _ hRec

/-- **Ordered receipt-list synchronisation (`driver5_sync_sublist_of_fresh_nz`)**:
On every sample `(H, seeds, rc)` satisfying `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`,
the chronologically ordered list `f1ReceiptVerdicts dc lc d0 padding otherProgId H frames` of all
non-idle F1 verifier receipts is a `List.Sublist` of `HonestCall.visible f2Log`.

In particular:
- chronological order and multiplicity of every non-idle F1 receipt are preserved in `f2Log`;
- every non-idle F1 receipt appears at a distinct index in `HonestCall.visible f2Log`. -/
theorem driver5_sync_sublist_of_fresh_nz {S UA W : Type}
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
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
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (base program : Fin b.calls → State)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((fullAdv.toOwnDriver4 dc lc padding).project realKDF))
    (H : Bytes → State) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50)
    (hFresh : KeysFresh (seen s0) (uploadKeys H base program seeds))
    (hNz : AllBatchNonZeroTape0 (uploadKeys H base program seeds) rc) :
    let rows := compiledRows schedule
    let fb := fixedFallback schedule.length hnonempty
    let en := fixedEntry schedule.length hnonempty
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fb en side initial simInitial cost charges serialize exposed
    let K := uploadKeys H base program seeds
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    let frames := (eval H (driver4 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) b.submissions fullAdv)).2
    let f2Log := fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      (Fwallet schedule fb stStore avail failure dupAbort)
      (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) ()
      ((fullAdv.toOwnDriver4 dc lc padding).project realKDF) d
    (f1ReceiptVerdicts dc lc d0 padding otherProgId H frames).Sublist
      (HonestCall.visible f2Log) := by
  intro rows fb en serialize RP K d frames f2Log
  have hHoracle : d.oracle = H := rfl
  -- Step 1: Segment-level sublist preservation `(verdict :: visNext).Sublist visCur`.
  have hSegSync : ∀ (a : UnifiedAdversary4 W) (callIdx idx ownIdx j : Nat)
      (s : S) (stM : NonceStore) (q k n : Nat),
      callIdx + n ≤ b.calls →
      (∀ t : Fin b.calls, callIdx ≤ t.val →
        BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) →
      OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF) →
      let seg := stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
        a callIdx idx ownIdx stM (availState s)
      match seg.2 with
      | none => True
      | some (sc, cont, callIdx', idx', ownIdx', stM', u') =>
        ∃ s' qRem k' nRem,
          k = k' + 1 ∧
          callIdx' + nRem ≤ b.calls ∧
          u' = availState s' ∧
          (∀ t : Fin b.calls, callIdx' ≤ t.val →
            BatchFresh (seen s' ∪ pairStoreSeen stM') (setNonces (rc t) (K t))) ∧
          OwnCampBounded own qRem k' nRem
            (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF) ∧
          let ctx := callReceiptContext dc lc padding sc (sc.run dc lc H)
          let visCur := visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((a.toOwnDriver4 dc lc padding).project realKDF) () (idx, s) callIdx j ownIdx).run H).2
          let visNext := visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF)
            () (idx', s') callIdx' (j + 1) ownIdx').run H).2
          (HonestCall.Seen.verdict (pubOfIdx d0 ctx) (rustVerdict H ctx) :: visNext).Sublist visCur := by
    intro a
    induction a with
    | stop _ => intros; trivial
    | ask qry cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        have hRec := ih (H qry) callIdx idx ownIdx j s stM q' k n hcn hFr (hB (H qry))
        dsimp only [stepSeg4] at hRec ⊢
        cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            (cont (H qry)) callIdx idx ownIdx stM (availState s)).2 with
        | none => trivial
        | some tup =>
          rw [hSeg] at hRec
          rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
          refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
          simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
            HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
          exact List.Sublist.cons _ hSub
    | derive pt cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      exact ih (realKDF pt) callIdx idx ownIdx j s stM q k n hcn hFr hB
    | prove x w cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      rcases hB with ⟨q1, q2, _, _, hNextB⟩
      have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) j s stM q2 k n
        hcn hFr (hNextB _)
      dsimp only [stepSeg4] at hRec ⊢
      cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
          (cont (eval H (toV8Prog (own ownIdx () x w))).2) callIdx idx (ownIdx + 1) stM (availState s)).2 with
      | none => trivial
      | some tup =>
        rw [hSeg] at hRec
        rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
        obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
        refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
        simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame]
        apply List.Sublist.trans _ (fnGame_lift_visible_sublist _ _ H _)
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
        exact List.Sublist.cons _ hSub
    | call req del cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      cases n with
      | zero => exact False.elim hB
      | succ n' =>
        have hlt : callIdx < b.calls := by omega
        have hCoinEq : (d.samplerCoins callIdx).realCoins = setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩) :=
          drawWithUploadKeys_samplerCoins_realCoins (MultiTable.protocols rows) dom b.calls rest H K rc callIdx hlt
        by_cases hAllow : Allowed (Multi.schedulePolicy rows en) req
        · have hDec : @decide (RP.base.allowed () req) (RP.base.allowedDecidable () req) = true :=
            @decide_eq_true _ (RP.base.allowedDecidable () req) hAllow
          have hSync := honestWalletModelProg_sync_Fwallet schedule hnonempty distinct
            stStore seen availState ioOk ioNext wc
            contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
            zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
            A hA haw hae returned htg hg4 side rngCap avail havBelow havFail failure dupAbort
            base program seeds rc H callIdx hlt idx s stM req hAllow
            (hFr ⟨callIdx, hlt⟩ (le_refl _)) (hNz ⟨callIdx, hlt⟩)
          let cRes := (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
            base program seeds rc callIdx idx stM (availState s) req)).2
          let wRes := Fwallet schedule fb stStore avail failure dupAbort req H
            (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) (idx, s)
          have hFrNext : ∀ t : Fin b.calls, callIdx + 1 ≤ t.val →
              BatchFresh (seen wRes.2.2 ∪ pairStoreSeen cRes.2.2.1) (setNonces (rc t) (K t)) := by
            intro t ht
            have hTNe : t ≠ ⟨callIdx, hlt⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            have hOld := hFr t (by omega)
            have hSubU : seen wRes.2.2 ∪ pairStoreSeen cRes.2.2.1 ⊆
                (seen s ∪ pairStoreSeen stM) ∪ batchNonces (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · rcases Finset.mem_union.mp (hSync.2.2.2.1 h1) with ha | hb
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                · exact Finset.mem_union_right _ hb
              · rcases Finset.mem_union.mp (hSync.2.2.2.2 h2) with ha | hb
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
                · exact Finset.mem_union_right _ hb
            refine ⟨fun a hMem => ?_, hOld.2⟩
            rcases Finset.mem_union.mp (hSubU hMem) with hInOld | hInPrev
            · exact hOld.1 a hInOld
            · unfold batchNonces at hInPrev
              obtain ⟨b8, _, hbEq⟩ := Finset.mem_image.mp hInPrev
              have hKa : (publicCoins (setNonces (rc t) (K t)) a.val).1 = K t a := by
                simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a.isLt]
              have hKb : (publicCoins (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) b8.val).1 = K ⟨callIdx, hlt⟩ b8 := by
                simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt b8.isLt]
              rw [hKa, hKb] at hbEq
              exact hFresh.2 ⟨callIdx, hlt⟩ t b8 a (fun h => hTNe (congrArg Prod.fst h).symm) hbEq
          have hRec := ih (if del then some cRes.1 else none)
            (callIdx + 1) wRes.2.1 ownIdx j wRes.2.2 cRes.2.2.1 q k n' (by omega) hFrNext (hB _)
          dsimp only [stepSeg4] at hRec ⊢
          rw [← hSync.2.1, ← hSync.2.2.1] at hRec
          cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some cRes.1 else none))
              (callIdx + 1) cRes.2.1 ownIdx cRes.2.2.1 cRes.2.2.2).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
            refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
            simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec, ↓reduceIte,
              hHoracle, hCoinEq]
            have hEq1 : cRes.1 = wRes.1 := hSync.1
            have hEq2 : cRes.2.1 = wRes.2.1 := hSync.2.1
            rw [hEq1, hEq2] at hSub
            change List.Sublist _ (visible (HonestCall.Entry.event (.request callIdx req _) ::
              HonestCall.Entry.event (.checked callIdx _ true) ::
              HonestCall.Entry.event (.replyReturned callIdx wRes.1 del) :: _))
            cases del with
            | false =>
              simp only [visible, List.filterMap_cons, visibleEntry, Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons _ hSub
            | true =>
              simp only [visible, List.filterMap_cons, visibleEntry, ↓reduceIte]
              exact List.Sublist.cons _ (List.Sublist.cons _ hSub)
        · have hDec : @decide (RP.base.allowed () req) (RP.base.allowedDecidable () req) = false :=
            @decide_eq_false _ (RP.base.allowedDecidable () req) hAllow
          have hProgDis : (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc callIdx idx stM (availState s) req)).2 = (none, idx, stM, availState s) := by
            unfold honestWalletModelProg
            rw [dite_eq_right hAllow]
            rfl
          have hFrNext : ∀ t : Fin b.calls, callIdx + 1 ≤ t.val →
              BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t)) :=
            fun t ht => hFr t (by omega)
          have hRec := ih (if del then some none else none)
            (callIdx + 1) idx ownIdx j s stM q k n' (by omega) hFrNext (hB _)
          dsimp only [stepSeg4] at hRec ⊢
          rw [hProgDis]
          cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some none else none))
              (callIdx + 1) idx ownIdx stM (availState s)).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
            refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
            simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec,
              Bool.false_eq_true, ↓reduceIte]
            cases del with
            | false =>
              simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
                Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons _ hSub
            | true =>
              simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry, ↓reduceIte]
              exact List.Sublist.cons _ (List.Sublist.cons _ hSub)
    | submitPool p cont =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      dsimp only [stepSeg4, toOwnDriver4] at hB ⊢
      obtain ⟨_, hAfterP⟩ := ownCampBounded_scriptBindDriver5 own H p _ q k n hB
      let sc := (eval H (toV8Prog (p.sha realKDF))).2
      obtain ⟨_, hAfterC⟩ := ownCampBounded_progBindDriver5 own H (sc.canonicalProgram dc lc) _ _ k n hAfterP
      cases k with
      | zero => exact False.elim hAfterC
      | succ k' =>
        rcases hAfterC with ⟨_, q2, _, _, hAfterSub⟩
        have hSpec := (ShaCall.canonicalProgram_spec dc lc H sc).1
        refine ⟨s, q2, k', n, rfl, hcn, rfl, hFr, ?_, ?_⟩
        · have hSub0 := hAfterSub (rustVerdict H (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
          rw [hSpec] at hSub0
          exact hSub0
        · have hSub1 := fnGame_scriptBindDriver_sublist RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (pubOfIdx d0) rustVerdict own d p
            (fun sc' => progBindDriver (sc'.canonicalProgram dc lc) fun ans' =>
              OwnDriver.submit (.done (callReceiptContext dc lc padding sc' ans'))
                (fun _ => (cont sc' ans').toOwnDriver4 dc lc padding))
            (idx, s) callIdx j ownIdx
          have hSub2 := fnGame_progBindDriver_sublist RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (pubOfIdx d0) rustVerdict own d (sc.canonicalProgram dc lc)
            (fun ans' => OwnDriver.submit (.done (callReceiptContext dc lc padding sc ans'))
              (fun _ => (cont sc ans').toOwnDriver4 dc lc padding))
            (idx, s) callIdx j ownIdx
          have hSub12 := hSub2.trans hSub1
          rw [hHoracle] at hSub12
          have hBase :
              (HonestCall.Seen.verdict (pubOfIdx d0 (callReceiptContext dc lc padding sc (sc.run dc lc H)))
                (rustVerdict H (callReceiptContext dc lc padding sc (sc.run dc lc H))) ::
               visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                 (fun sd : MultiTable.Seed rows => sd.realCoins)
                 (Fwallet schedule fb stStore avail failure dupAbort)
                 (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                 (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF)
                 () (idx, s) callIdx (j + 1) ownIdx).run H).2) =
              visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                (fun sd : MultiTable.Seed rows => sd.realCoins)
                (Fwallet schedule fb stStore avail failure dupAbort)
                (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                ((OwnDriver.submit (.done (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
                  (fun _ => (cont sc (eval H (sc.canonicalProgram dc lc)).2).toOwnDriver4 dc lc padding)).project realKDF)
                () (idx, s) callIdx j ownIdx).run H).2 := by
            rw [hSpec]
            rfl
          rw [hBase]
          exact hSub12
  -- Step 2: Induct over `rem` rounds of `canonicalShaCampaign` to lift to `List.Sublist`.
  have hRounds : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
      (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA)),
      PrefixAligned5 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
        own otherProgId H fullAdv (availState s0) prior hist target →
      ∀ (j : Nat) (s : S) (q k n : Nat),
      (match target with
       | none => True
       | some (a, callIdx, idx, ownIdx, stM, u) =>
         u = availState s ∧
         callIdx + n ≤ b.calls ∧
         (∀ t : Fin b.calls, callIdx ≤ t.val →
           BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) ∧
         OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF)) →
      let fs := (eval H (canonicalShaCampaign dc lc
        (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own otherProgId (availState s0) fullAdv)
        step4 rem prior hist)).2
      match target with
      | none => f1ReceiptVerdicts dc lc d0 padding otherProgId H fs = []
      | some (a, callIdx, idx, ownIdx, _, _) =>
        (f1ReceiptVerdicts dc lc d0 padding otherProgId H fs).Sublist
          (visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((a.toOwnDriver4 dc lc padding).project realKDF) () (idx, s) callIdx j ownIdx).run H).2) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ target _ _ _ _ _ _ _
      cases target with
      | none => rfl
      | some _ =>
        change ([] : List _).Sublist _
        exact List.nil_sublist _
    | succ rem' ih =>
      intro prior hist target hAlign j s q k n hInv
      dsimp only
      rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
      simp only [eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]
      cases target with
      | none =>
        have hSel0 : eval H (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) = ([], idleNoopCall otherProgId) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0]
        dsimp only [f1ReceiptVerdicts]
        rw [List.filter_cons]
        have hDecFalse : decide (idleNoopCall otherProgId ≠ idleNoopCall otherProgId) = false :=
          decide_eq_false (not_not.mpr rfl)
        rw [hDecFalse]
        have hAlignNext : PrefixAligned5 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
            base program seeds rc own otherProgId H fullAdv (availState s0)
            (step4 prior (idleNoopCall otherProgId)
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
            (hist ++ []) none := by
          refine ⟨by simpa using hAlign.1, fun hist' hC' hSub extra => ?_⟩
          have := hAlign.2 hist' hC' (by simpa using hSub)
            (⟨idleNoopCall otherProgId,
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
          simpa [step4, List.append_assoc] using this
        exact ih _ _ none hAlignNext j s q k n trivial
      | some tup =>
        rcases tup with ⟨a, callIdx, idx, ownIdx, stM, u⟩
        have hSel0 : eval H (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) =
            eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0]
        obtain ⟨huEq, hcn, hFr, hB⟩ := hInv
        subst huEq
        have hRep := replayToNextPoolCall4_cached_prefix5 schedule hnonempty rngCap (aCap A) ioOk ioNext
          base program seeds rc own otherProgId H hist hAlign.1 a callIdx idx ownIdx stM (availState s) []
        have hSync := hSegSync a callIdx idx ownIdx j s stM q k n hcn hFr hB
        dsimp only at hRep hSync ⊢
        cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            a callIdx idx ownIdx stM (availState s)).2 with
        | none =>
          rw [hSeg] at hRep
          have hCallEq : (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 =
              idleNoopCall otherProgId := hRep.2.2
          rw [hCallEq]
          have hConsNew : ∀ p ∈ hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · exact eval_consistent_local H _ p h2
          have hAlignNext : PrefixAligned5 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H fullAdv (availState s0)
              (step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
              (hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
              none := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            rw [show step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra) by
              simp [step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix5 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTailNil := ih _ _ none hAlignNext j s 0 0 0 trivial
          have hDecFalse : decide (idleNoopCall otherProgId ≠ idleNoopCall otherProgId) = false :=
            decide_eq_false (not_not.mpr rfl)
          unfold f1ReceiptVerdicts
          rw [List.filter_cons, hDecFalse]
          change f1ReceiptVerdicts dc lc d0 padding otherProgId H _ |>.Sublist _
          rw [hTailNil]
          exact List.nil_sublist _
        | some nextTup =>
          rw [hSeg] at hRep hSync
          rcases nextTup with ⟨sc, cont, ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, _, hcn', hu', hFr', hNB', hSubVis⟩ := hSync
          have hCallEq : (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 = sc := hRep.2.2
          rw [hCallEq]
          have hAnsEq : (eval H (sc.canonicalProgram dc lc)).2 = sc.run dc lc H :=
            (ShaCall.canonicalProgram_spec dc lc H sc).1
          have hConsNew : ∀ p ∈ hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · exact eval_consistent_local H _ p h2
          have hAlignNext : PrefixAligned5 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H fullAdv (availState s0)
              (step4 prior sc (eval H (sc.canonicalProgram dc lc)).2)
              (hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
              (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u')) := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            rw [show step4 prior sc (eval H (sc.canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra) by
              simp [step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix5 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTailSub := ih _ _ (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u'))
            hAlignNext (j + 1) s' qRem k' nRem ⟨hu', hcn', hFr', by rw [hAnsEq]; exact hNB'⟩
          rw [hAnsEq] at hTailSub
          unfold f1ReceiptVerdicts
          rw [List.filter_cons]
          by_cases hIdle : sc = idleNoopCall otherProgId
          · have hDecFalse : decide (sc ≠ idleNoopCall otherProgId) = false :=
              decide_eq_false (not_not.mpr hIdle)
            simp only [hDecFalse, Bool.false_eq_true, ↓reduceIte]
            rw [hAnsEq]
            exact hTailSub.trans ((List.Sublist.cons _ (List.Sublist.refl _)).trans hSubVis)
          · have hDecTrue : decide (sc ≠ idleNoopCall otherProgId) = true := decide_eq_true hIdle
            simp only [hDecTrue, ↓reduceIte, List.map_cons]
            rw [hAnsEq]
            exact (List.Sublist.cons_cons _ hTailSub).trans hSubVis
  -- Step 3: Specialize to `(0, s0)`.
  have hInitFr : ∀ t : Fin b.calls, 0 ≤ t.val →
      BatchFresh (seen s0 ∪ pairStoreSeen ([] : NonceStore)) (setNonces (rc t) (K t)) := by
    intro t _
    have hEmpty : pairStoreSeen ([] : NonceStore) = ∅ := rfl
    rw [hEmpty, Finset.union_empty]
    refine ⟨fun a hMem => ?_, fun a1 a2 hne hEq => ?_⟩
    · have hKa : (publicCoins (setNonces (rc t) (K t)) a.val).1 = K t a := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a.isLt]
      rw [hKa] at hMem
      exact hFresh.1 t a hMem
    · have hKa1 : (publicCoins (setNonces (rc t) (K t)) a1.val).1 = K t a1 := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a1.isLt]
      have hKa2 : (publicCoins (setNonces (rc t) (K t)) a2.val).1 = K t a2 := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a2.isLt]
      rw [hKa1, hKa2] at hEq
      exact hFresh.2 t t a1 a2 (fun h => hne (congrArg Prod.snd h)) hEq
  have hSub := hRounds b.submissions [] [] (some (fullAdv, 0, 0, 0, [], availState s0))
    (prefixAligned5_init dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
      own otherProgId H fullAdv (availState s0))
    0 s0 b.work b.submissions b.calls ⟨rfl, by omega, hInitFr, hC⟩
  dsimp only [f2Log, fnLog, fnExecution]
  rw [hHoracle]
  exact hSub

/-! ## 3. Exact Characterization of `extractedPoolCalls` and Submitting-Adversary Nontriviality (Requirement 3) -/

/-- Exact characterization of when `extractedPoolCalls pool (frames.map ShaFrame.visible)` is nonempty:
iff at least one visible frame is a succeeding `.terminal` call targeting `pool` with terminal magic. -/
theorem extractedPoolCalls_nonempty_iff (pool : solana_pubkey.Pubkey) (frames : List (ShaFrame Unit)) :
    extractedPoolCalls pool (frames.map ShaFrame.visible) ≠ [] ↔
      ∃ (c : TerminalCall Unit) (ans : (ShaCall.terminal c).Answer) (hist : ShaHistory),
        (⟨.terminal c, ans, hist⟩ : VisibleCall) ∈ frames.map ShaFrame.visible ∧
        c.pool = pool ∧
        hasTerminalMagic c.data ∧
        terminalCallSucceeded pool c ans := by
  constructor
  · intro hNe
    cases hEq : extractedPoolCalls pool (frames.map ShaFrame.visible) with
    | nil => exact False.elim (hNe hEq)
    | cons tc _ =>
      have hMem : tc ∈ extractedPoolCalls pool (frames.map ShaFrame.visible) := by
        rw [hEq]; exact List.mem_cons_self
      unfold extractedPoolCalls at hMem
      obtain ⟨ev, hEvMem, hEvSome⟩ := List.mem_filterMap.mp hMem
      rcases ev with ⟨call, ans, hist⟩
      cases call with
      | direct ix infos => cases hEvSome
      | terminal c =>
        dsimp only at hEvSome
        split at hEvSome
        · rename_i hCond
          exact ⟨c, ans, hist, hEvMem, hCond.1, hCond.2.1, hCond.2.2⟩
        · cases hEvSome
  · rintro ⟨c, ans, hist, hEvMem, hPool, hMagic, hSucc⟩ hNil
    let tc0 : PoolTerminalCall Unit :=
      { program_id := c.pool, accounts := c.accounts, data := c.data,
        slot := c.slot, rent := c.rent, runtime := (), runtimeOut := () }
    have hMem : tc0 ∈ extractedPoolCalls pool (frames.map ShaFrame.visible) := by
      unfold extractedPoolCalls
      refine List.mem_filterMap.mpr ⟨⟨.terminal c, ans, hist⟩, hEvMem, ?_⟩
      simp [tc0, hPool, hMagic, hSucc]
    rw [hNil] at hMem
    exact List.not_mem_nil hMem

/-- A stopped adversary (`UnifiedAdversary4.stop bStop`) emits only `idleNoopCall` frames,
so both `extractedPoolCalls` and `f1ReceiptVerdicts` are empty for every oracle `H` and
every round count `nRounds`. -/
theorem stopped_adversary_calls_empty_b5 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (pool : solana_pubkey.Pubkey)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey) (u0 : UA) (nRounds : Nat) (bStop : Bool) (H : Bytes → State) :
    let frames := (eval H (driver4 dc lc schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId u0 nRounds (.stop bStop))).2
    extractedPoolCalls pool (frames.map ShaFrame.visible) = [] ∧
    f1ReceiptVerdicts dc lc d0 padding otherProgId H frames = [] := by
  intro frames
  have hAllIdle : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory),
      ∀ f ∈ (eval H (canonicalShaCampaign dc lc
        (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own otherProgId u0 (.stop bStop))
        step4 rem prior hist)).2,
      f.call = idleNoopCall otherProgId := by
    intro rem
    induction rem with
    | zero => intro _ _ f hf; simp [canonicalShaCampaign, eval] at hf
    | succ rem' ih =>
      intro prior hist f hf
      rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record] at hf
      simp only [eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil] at hf
      have hSel : eval H (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
          own otherProgId u0 (.stop bStop) prior hist) = ([], idleNoopCall otherProgId) := by
        cases prior <;> rfl
      rw [hSel] at hf
      rcases List.mem_cons.mp hf with rfl | htail
      · rfl
      · exact ih _ _ f htail
  have hIdleFrames : ∀ f ∈ frames, f.call = idleNoopCall otherProgId := hAllIdle nRounds [] []
  refine ⟨?_, ?_⟩
  · by_contra hNe
    obtain ⟨c, ans, hist, hEvMem, _, _, _⟩ := (extractedPoolCalls_nonempty_iff pool frames).mp hNe
    obtain ⟨f, hfMem, hVisEq⟩ := List.mem_map.mp hEvMem
    have hId := hIdleFrames f hfMem
    have hCallEq : f.call = .terminal c := congrArg (fun v : VisibleCall => v.1) hVisEq
    rw [hId] at hCallEq
    cases hCallEq
  · unfold f1ReceiptVerdicts
    have hFilt : frames.filter (fun f => decide (f.call ≠ idleNoopCall otherProgId)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro f hf
      simp [hIdleFrames f hf]
    rw [hFilt]
    rfl

/-- **Nontriviality for submitting adversaries (`submitting_adversary_emits_terminal_b5`)**:
For ANY `1 ≤ nRounds` and ANY adversary `fullAdv` whose first Pool submission (`stepSeg4` from
start) is a `.terminal` call targeting `pool` with terminal magic that succeeds under `H`:
1. `extractedPoolCalls pool (frames.map ShaFrame.visible)` is **nonempty** and explicitly contains
   `{ program_id := pool, accounts := accounts, data := data, slot := slot, rent := rent, runtime := (), runtimeOut := () }`,
2. `f1ReceiptVerdicts dc lc d0 padding otherProgId H frames` is **nonempty** and contains that
   call's verifier receipt verdict. -/
theorem submitting_adversary_emits_terminal_b5 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (pool : solana_pubkey.Pubkey)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey) (u0 : UA) (nRounds : Nat) (hn : 1 ≤ nRounds)
    (fullAdv : UnifiedAdversary4 W) (H : Bytes → State)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (cont : (c : ShaCall Unit) → c.Answer → UnifiedAdversary4 W)
    (ci idx oi : Nat) (stM : NonceStore) (u' : UA)
    (hFirst : (stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      fullAdv 0 0 0 [] u0).2 =
      some (.terminal (terminalInput pool accounts data slot rent), cont, ci, idx, oi, stM, u'))
    (hMagic : hasTerminalMagic data)
    (hSucc : terminalCallSucceeded pool (terminalInput pool accounts data slot rent)
      ((ShaCall.terminal (terminalInput pool accounts data slot rent)).run dc lc H)) :
    let frames := (eval H (driver4 dc lc schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId u0 nRounds fullAdv)).2
    let tc : PoolTerminalCall Unit :=
      { program_id := pool, accounts := accounts, data := data,
        slot := slot, rent := rent, runtime := (), runtimeOut := () }
    let ctx := callReceiptContext dc lc padding
      (.terminal (terminalInput pool accounts data slot rent))
      ((ShaCall.terminal (terminalInput pool accounts data slot rent)).run dc lc H)
    tc ∈ extractedPoolCalls pool (frames.map ShaFrame.visible) ∧
    extractedPoolCalls pool (frames.map ShaFrame.visible) ≠ [] ∧
    HonestCall.Seen.verdict (pubOfIdx d0 ctx) (rustVerdict H ctx) ∈
      f1ReceiptVerdicts dc lc d0 padding otherProgId H frames := by
  intro frames tc ctx
  cases nRounds with
  | zero => omega
  | succ rem' =>
    have hRep := replayToNextPoolCall4_cached_prefix5 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId H [] (fun _ h => False.elim (List.not_mem_nil h))
      fullAdv 0 0 0 [] u0 []
    dsimp only at hRep
    rw [hFirst] at hRep
    have hCallEq : (eval H (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId u0 fullAdv [] [])).2 =
        .terminal (terminalInput pool accounts data slot rent) := hRep.2.2
    have hAnsEq : (eval H ((ShaCall.terminal (terminalInput pool accounts data slot rent)).canonicalProgram dc lc)).2 =
        (ShaCall.terminal (terminalInput pool accounts data slot rent)).run dc lc H :=
      (ShaCall.canonicalProgram_spec dc lc H _).1
    have hHeadMem :
        ∃ ownH histH,
          (⟨.terminal (terminalInput pool accounts data slot rent),
            (ShaCall.terminal (terminalInput pool accounts data slot rent)).run dc lc H,
            ownH, histH⟩ : ShaFrame Unit) ∈ frames := by
      dsimp only [frames, driver4]
      rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
      simp only [eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]
      rw [hCallEq, hAnsEq]
      exact ⟨_, _, List.mem_cons_self⟩
    obtain ⟨ownH, histH, hfMem⟩ := hHeadMem
    have hTcMem : tc ∈ extractedPoolCalls pool (frames.map ShaFrame.visible) := by
      unfold extractedPoolCalls
      refine List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨_, hfMem, rfl⟩, ?_⟩
      simp only [ShaFrame.visible, tc, hSucc]
      simp [terminalInput, hMagic]
    have hNe : extractedPoolCalls pool (frames.map ShaFrame.visible) ≠ [] := by
      intro hNil
      rw [hNil] at hTcMem
      exact List.not_mem_nil hTcMem
    have hVerdictMem :
        HonestCall.Seen.verdict (pubOfIdx d0 ctx) (rustVerdict H ctx) ∈
          f1ReceiptVerdicts dc lc d0 padding otherProgId H frames := by
      unfold f1ReceiptVerdicts
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hfMem, ?_⟩, rfl⟩
      exact decide_eq_true (fun h => by cases h)
    exact ⟨hTcMem, hNe, hVerdictMem⟩

#print axioms honestCallShaCap_breakdown
#print axioms driver5_sync_sublist_of_fresh_nz
#print axioms extractedPoolCalls_nonempty_iff
#print axioms stopped_adversary_calls_empty_b5
#print axioms submitting_adversary_emits_terminal_b5

end AspisE2E.TheoremB5
