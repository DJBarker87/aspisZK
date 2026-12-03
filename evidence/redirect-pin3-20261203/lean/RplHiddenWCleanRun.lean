import RplInstHiddenWCleanCore
import RplInstHiddenWEvents
import RplGrammar
import RplFiniteReadback

/-! Truncated clean-run transcript, fiber locality, and lockstep reduction
for withheld calls of `ManySpend.Rpl.provider` (JOB gm-hidden2). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.RplCoupling
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

/-! ### 1. CleanTrace and cap-truncated interpreter -/

section CampaignClean
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RPL_inst" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

def cleanCampaign (k : Nat)
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit →
    Unit → WalletStore → WalletStore → Nat → Nat → Nat → CleanTrace
  | .stop _, _, _, _, _, _, _ => .done
  | .ask q next, c, st, ss, i, j, o =>
    .read .requester q fun a =>
      cleanCampaign k Env d (next a) c (observeRead q a st) (observeRead q a ss) i j o
  | .prove x w next, c, st, ss, i, j, o =>
    extClean (.ownProver o)
      (if @decide ((RPL_inst).base.relation x w) ((RPL_inst).base.relationDecidable x w)
       then Env.ownProve c x w (d.ownCoins o) else .done none) st ss fun z =>
      cleanCampaign k Env d (next z.1) c z.2.1 z.2.2 i j (o + 1)
  | .submit code next, c, st, ss, i, j, o =>
    extClean .requester code st ss fun z =>
      extClean (.verifier j) (Env.verify z.1) z.2.1 z.2.2 fun v =>
        cleanCampaign k Env d (next v.1) c v.2.1 v.2.2 i (j + 1) o
  | .advance proposed next, c, st, ss, i, j, o =>
    cleanCampaign k Env d next (Env.contextStep c proposed) st ss i j o
  | .call r deliver next, c, st, ss, i, j, o =>
    let x := (RPL_inst).base.publicOf d.family c r
    if i = k then
      if deliver then .done
      else if @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r) then
        .withheldCall x ss fun dig =>
          cleanCampaign k Env d (next none) c st (retainReads ss [(x.pubBytes, dig)]) (i + 1) j o
      else .done
    else
      if @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r) then
        liftProgClean (.simulator i .code)
          ((RPL_inst).simulateP.code i c r x ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).publicTape) ss (d.simCodeCoins i))
          fun w =>
            .program i w.1.2
              (cleanCampaign k Env d (next (if deliver then some w.1.1 else none)) c st w.2 (i + 1) j o)
      else
        cleanCampaign k Env d (next (if deliver then some none else none)) c st ss (i + 1) j o

theorem cleanCampaign_indep_k (k : Nat)
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d1 d2 : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (hown : d1.ownCoins = d2.ownCoins)
    (hsimS : ∀ i, i ≠ k → d1.simSamplerCoins i = d2.simSamplerCoins i)
    (hsimC : ∀ i, i ≠ k → d1.simCodeCoins i = d2.simCodeCoins i)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) :
    cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      k Env d1 C c st ss i j o =
    cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      k Env d2 C c st ss i j o := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih =>
    simp only [cleanCampaign]; congr 1; funext a; exact ih a c _ _ i j o
  | prove x w next ih =>
    simp only [cleanCampaign, hown]
    congr 1; funext z; exact ih z.1 c z.2.1 z.2.2 i j (o + 1)
  | submit code next ih =>
    simp only [cleanCampaign]
    congr 1; funext z; congr 1; funext v; exact ih v.1 c v.2.1 v.2.2 i (j + 1) o
  | advance proposed next ih =>
    simp only [cleanCampaign]; exact ih (Env.contextStep c proposed) st ss i j o
  | call r deliver next ih =>
    simp only [cleanCampaign]
    have hfam : d1.family = d2.family := Subsingleton.elim _ _
    rw [hfam]
    by_cases hik : i = k
    · simp only [hik, ite_true]
      cases deliver
      · simp only [Bool.false_eq_true, ite_false]
        cases @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
        · simp only [Bool.false_eq_true, ite_false]
        · simp only [ite_true]
          congr 1; funext dig; exact ih none c st _ (k + 1) j o
      · simp only [ite_true]
    · simp only [hik, ite_false]
      cases @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih (if deliver then some none else none) c st ss (i + 1) j o
      · simp only [ite_true]
        rw [hsimS i hik, hsimC i hik]
        congr 1; funext w; congr 1; exact ih (if deliver then some w.1.1 else none) c st w.2 (i + 1) j o

/-! ### 3. Patch-length bound on `cleanCampaign` -/

theorem adapterProgram_patch_length_le (x : AspisRR.Public) (ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (dig : State) (H : Bytes → State) :
    (evalProgram H (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss pc tape dig)).1.2.length ≤ 120 := by
  unfold adapterProgram
  dsimp only
  split
  · next i pub replay _ =>
    rw [evalProgram_bind]
    simp only [evalProgram]
    rw [published_patch_length]
  · simp only [evalProgram, adapterResult, outputReads62]
    rename_i hne
    cases h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss) pc dig id tape with
    | inl _ => simp
    | inr opt =>
      cases opt with
      | none => simp
      | some triple =>
        obtain ⟨i, pub, replay⟩ := triple
        exact (hne i pub replay h).elim

theorem runCleanCap_liftProg_patched_le {R : Type} (cap : Nat) (H : Bytes → State)
    (o : Origin) (p : Program Bytes State R) (k : R → CleanTrace) (s : OracleState Bytes State)
    (B : Nat) (hB : ∀ s' cap', cap' ≤ cap → (runCleanCap cap' H (k (evalProgram (effective s.patches H) p)) s').patched.length ≤ B) :
    (runCleanCap cap H (liftProgClean o p k) s).patched.length ≤ B := by
  induction p generalizing cap s with
  | done r =>
    exact hB s cap le_rfl
  | ask q next ih =>
    cases cap with
    | zero => simp [runCleanCap]
    | succ cap =>
      simp only [liftProgClean, runCleanCap]
      exact ih (effective s.patches H q) cap { s with reads := (q, o) :: s.reads }
        (fun s' cap' hle => hB s' cap' (Nat.le_succ_of_le hle))

theorem runCleanCap_extClean_patched_le {R : Type} (cap : Nat) (H : Bytes → State)
    (o : Origin) (p : Program Bytes State R) (st ss : WalletStore)
    (k : R × WalletStore × WalletStore → CleanTrace) (s : OracleState Bytes State)
    (B : Nat) (hB : ∀ r st' ss' s' cap', cap' ≤ cap → (runCleanCap cap' H (k (r, st', ss')) s').patched.length ≤ B) :
    (runCleanCap cap H (extClean o p st ss k) s).patched.length ≤ B := by
  induction p generalizing cap st ss s with
  | done r => exact hB r st ss s cap le_rfl
  | ask q next ih =>
    cases cap with
    | zero => simp [runCleanCap]
    | succ cap =>
      simp only [extClean, runCleanCap]
      exact ih (effective s.patches H q) cap _ _ { s with reads := (q, o) :: s.reads }
        (fun r st' ss' s' cap' hle => hB r st' ss' s' cap' (Nat.le_succ_of_le hle))

theorem cleanCampaign_patched_length_le (k b_calls : Nat)
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o cap : Nat) (s : OracleState Bytes State)
    (hC : CallsOK (fun m => m < b_calls) C i) :
    (runCleanCap cap d.oracle
      (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k Env d C c st ss i j o) s).patched.length ≤ 120 * (b_calls - i) := by
  induction C generalizing c st ss i j o cap s with
  | stop b => cases cap <;> simp [cleanCampaign, runCleanCap]
  | ask q next ih =>
    cases cap with
    | zero => simp [cleanCampaign, runCleanCap]
    | succ cap =>
      simp only [cleanCampaign, runCleanCap]
      exact ih (effective s.patches d.oracle q) c _ _ i j o cap _ (hC _)
  | prove x w next ih =>
    simp only [cleanCampaign]
    exact runCleanCap_extClean_patched_le cap d.oracle _ _ st ss _ s _
      (fun r st' ss' s' cap' _ => ih r c st' ss' i j (o + 1) cap' s' (hC r))
  | submit code next ih =>
    simp only [cleanCampaign]
    exact runCleanCap_extClean_patched_le cap d.oracle _ _ st ss _ s _
      (fun r1 st1 ss1 s1 cap1 _ =>
        runCleanCap_extClean_patched_le cap1 d.oracle _ _ st1 ss1 _ s1 _
          (fun r2 st2 ss2 s2 cap2 _ => ih r2 c st2 ss2 i (j + 1) o cap2 s2 (hC r2)))
  | advance proposed next ih =>
    simp only [cleanCampaign]
    exact ih (Env.contextStep c proposed) st ss i j o cap s hC
  | call r deliver next ih =>
    obtain ⟨hi, hnext⟩ := hC
    simp only [cleanCampaign]
    by_cases hik : i = k
    · simp only [hik, ite_true]
      cases deliver
      · simp only [Bool.false_eq_true, ite_false]
        cases @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
        · simp only [Bool.false_eq_true, ite_false]
          cases cap <;> simp [runCleanCap]
        · simp only [ite_true]
          cases cap with
          | zero => simp [runCleanCap]
          | succ cap =>
            simp only [runCleanCap]
            have h1 := ih none c st
              (retainReads ss [(((RPL_inst).base.publicOf d.family c r).pubBytes,
                effective s.patches d.oracle ((RPL_inst).base.publicOf d.family c r).pubBytes)])
              (k + 1) j o cap
              { s with reads := (((RPL_inst).base.publicOf d.family c r).pubBytes, .requester) :: s.reads }
              (hik ▸ hnext none)
            have h2 : 120 * (b_calls - (k + 1)) ≤ 120 * (b_calls - k) :=
              Nat.mul_le_mul_left 120 (by omega)
            exact h1.trans h2
      · cases cap <;> simp [runCleanCap]
    · simp only [hik, ite_false]
      cases @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
      · simp only [Bool.false_eq_true, ite_false]
        have h1 := ih (if deliver then some none else none) c st ss (i + 1) j o cap s
          (hnext (if deliver then some none else none))
        have h2 : 120 * (b_calls - (i + 1)) ≤ 120 * (b_calls - i) :=
          Nat.mul_le_mul_left 120 (by omega)
        exact h1.trans h2
      · simp only [ite_true]
        refine runCleanCap_liftProg_patched_le cap d.oracle _ _ _ s _ (fun s' cap' _ => ?_)
        cases cap' with
        | zero => simp [runCleanCap]
        | succ cap' =>
          simp only [runCleanCap, List.length_append, List.length_map]
          let w := evalProgram (effective s.patches d.oracle)
              ((RPL_inst).simulateP.code i c r ((RPL_inst).base.publicOf d.family c r)
                ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).publicTape) ss (d.simCodeCoins i))
          have hp_len : w.1.2.length ≤ 120 := by
            simp only [w, ManySpend.Rpl.provider, ManySpend.Rpl.provider, ManySpend.Rpl.phases, evalProgram]
            exact adapterProgram_patch_length_le pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 serialize variant ready _ ss _ _ _ _
          have hres := ih (if deliver then some w.1.1 else none) c st w.2 (i + 1) j o (cap' + 1)
            (install i w.1.2 s').1 (hnext (if deliver then some w.1.1 else none))
          have hsub : b_calls - i = (b_calls - (i + 1)) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one, Nat.add_comm (120 * (b_calls - (i + 1)))]
          exact Nat.add_le_add hp_len hres

/-! ### 4. Total read count and budget bound -/

def totalReads {Public Request Publication Q A Ctx : Type}
    (L : List (Entry Public Request Publication Q A Ctx)) : Nat :=
  (L.filter fun | .read _ _ _ => true | _ => false).length

theorem totalReads_append {Public Request Publication Q A Ctx : Type}
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    totalReads (L1 ++ L2) = totalReads L1 + totalReads L2 := by
  simp [totalReads, List.filter_append, List.length_append]

theorem totalReads_le_of_budget {Public Request Publication Q A Ctx : Type}
    (b : HonestCall.Budget) (S_reads I_reads : Nat)
    (L : List (Entry Public Request Publication Q A Ctx))
    (hnoReal : ∀ o q a, Entry.read o q a ∈ L →
      (match o with | .sampler _ | .code _ => False | _ => True))
    (hB : Budgeted b L)
    (hS : readsFrom L simSide ≤ S_reads)
    (hI : readsFrom L verOrigin ≤ I_reads) :
    totalReads L ≤ b.work + S_reads + I_reads := by
  have hpart : ∀ (L : List (Entry Public Request Publication Q A Ctx)),
      (∀ o q a, Entry.read o q a ∈ L → (match o with | .sampler _ | .code _ => False | _ => True)) →
      totalReads L ≤
        readsFrom L (fun | .requester | .ownProver _ => true | _ => false) +
        readsFrom L simSide + readsFrom L verOrigin := by
    intro L hno
    induction L with
    | nil => simp [totalReads, readsFrom]
    | cons e rest ih =>
      have hrest := ih (fun o q a hm => hno o q a (List.mem_cons_of_mem e hm))
      cases e with
      | event ev =>
        simp only [totalReads, readsFrom, List.filter_cons, Bool.false_eq_true, ite_false]
        exact hrest
      | read o q a =>
        have ho := hno o q a List.mem_cons_self
        cases o with
        | requester => simp [totalReads, readsFrom, simSide, verOrigin] at hrest ⊢; omega
        | ownProver n => simp [totalReads, readsFrom, simSide, verOrigin] at hrest ⊢; omega
        | verifier n => simp [totalReads, readsFrom, simSide, verOrigin] at hrest ⊢; omega
        | simulator n ph => simp [totalReads, readsFrom, simSide, verOrigin] at hrest ⊢; omega
        | sampler n => exact False.elim ho
        | code n => exact False.elim ho
  have h1 := hpart L hnoReal
  have h2 : readsFrom L (fun | .requester | .ownProver _ => true | _ => false) ≤ b.work := hB.1
  exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add h2 hS) hI)

/-! ### 5. `OracleRel` and Lockstep Reduction -/

def OracleRel (k : Nat) (extra : Bytes → Prop) (s1 s2 : OracleState Bytes State) : Prop :=
  ∀ q, ¬ extra q →
    findPatch s1.patches q = findPatch s2.patches q ∧
    (findReader s1.reads q = none ↔ findReader s2.reads q = none) ∧
    (∀ p, findPatch s1.patches q = some p → p.2 ≠ k)

theorem oracleRel_read {k : Nat} {extra : Bytes → Prop} {s1 s2 : OracleState Bytes State}
    (hrel : OracleRel k extra s1 s2) (o1 o2 : Origin) (q : Bytes) :
    OracleRel k extra { s1 with reads := (q, o1) :: s1.reads } { s2 with reads := (q, o2) :: s2.reads } := by
  intro q' hq'
  obtain ⟨hfp, hfr, hne⟩ := hrel q' hq'
  refine ⟨hfp, ?_, hne⟩
  simp only [findReader]
  by_cases heq : q = q'
  · simp [heq]
  · simp [heq, hfr]

theorem oracleRel_install {k owner : Nat} (hne_owner : owner ≠ k) {extra : Bytes → Prop}
    (p : Patch Bytes State) {s1 s2 : OracleState Bytes State}
    (hrel : OracleRel k extra s1 s2)
    (hmiss : ∀ e ∈ p, ¬ extra e.1) :
    OracleRel k extra (install owner p s1).1 (install owner p s2).1 := by
  induction p generalizing s1 s2 with
  | nil => exact hrel
  | cons hd rest ih =>
    simp only [install]
    have hhd : ¬ extra hd.1 := hmiss hd List.mem_cons_self
    obtain ⟨hfp0, hfr0, _⟩ := hrel hd.1 hhd
    have hinst_iff : classify s1 hd.1 = .installed ↔ classify s2 hd.1 = .installed := by
      unfold classify
      cases hr1 : findReader s1.reads hd.1 with
      | some o =>
        have hr2 : findReader s2.reads hd.1 ≠ none := fun h => by rw [← hfr0] at h; rw [hr1] at h; simp at h
        cases hr2' : findReader s2.reads hd.1 with
        | none => exact (hr2 hr2').elim
        | some o2 => simp
      | none =>
        have hr2 : findReader s2.reads hd.1 = none := hfr0.mp hr1
        rw [hr2, hfp0]
    have hstep : OracleRel k extra
        (match classify s1 hd.1 with | .installed => { s1 with patches := (hd.1, hd.2, owner) :: s1.patches } | _ => s1)
        (match classify s2 hd.1 with | .installed => { s2 with patches := (hd.1, hd.2, owner) :: s2.patches } | _ => s2) := by
      by_cases hc1 : classify s1 hd.1 = .installed
      · have hc2 : classify s2 hd.1 = .installed := hinst_iff.mp hc1
        rw [hc1, hc2]
        intro q' hq'
        obtain ⟨hfp, hfr, hne⟩ := hrel q' hq'
        refine ⟨?_, hfr, ?_⟩
        · simp only [findPatch]
          by_cases heq : hd.1 = q'
          · simp [heq]
          · simp [heq, hfp]
        · intro pt hpt
          simp only [findPatch] at hpt
          by_cases heq : hd.1 = q'
          · simp only [heq, ite_true, Option.some.injEq] at hpt
            subst hpt; exact hne_owner
          · simp only [heq, ite_false] at hpt
            exact hne pt hpt
      · have hc2 : classify s2 hd.1 ≠ .installed := fun h => hc1 (hinst_iff.mpr h)
        cases h1 : classify s1 hd.1 <;> cases h2 : classify s2 hd.1
        all_goals (try exact (hc1 h1).elim)
        all_goals (try exact (hc2 h2).elim)
        all_goals exact hrel
    exact ih hstep (fun e he => hmiss e (List.mem_cons_of_mem hd he))

theorem ptrace_bind_runFrom {Public Request Publication Q A Ctx R S : Type} [DecidableEq Q]
    (H : Q → A) (t : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A) :
    (t.bind f).runFrom H s =
    let r1 := t.runFrom H s
    let r2 := (f r1.result).runFrom H r1.final
    ⟨r2.result, r1.journal ++ r2.journal, r2.final⟩ := by
  induction t generalizing s with
  | done r => simp [PTrace.bind, PTrace.runFrom]
  | read o q next ih =>
    simp only [PTrace.bind, PTrace.runFrom]
    have h := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    dsimp only at h
    rw [h]
    simp [List.append_assoc]
  | mark e next ih =>
    simp only [PTrace.bind, PTrace.runFrom]
    have h := ih s
    dsimp only at h
    rw [h]
    simp [List.append_assoc]
  | program owner p next ih =>
    simp only [PTrace.bind, PTrace.runFrom]
    have h := ih (install owner p s).1
    dsimp only at h
    rw [h]
    simp [List.append_assoc]

/-- Collects all queries read when running `p` under oracle `H`. -/
def progQueryList {R : Type} (H : Bytes → State) : Program Bytes State R → List Bytes
  | .done _ => []
  | .ask q next => q :: progQueryList H (next (H q))

theorem plift_runFrom_result_eq {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (s : OracleState Bytes State) :
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).result =
      evalProgram (effective s.patches H) p ∧
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).final.patches = s.patches ∧
    (∀ q, findReader ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).final.reads q = none ↔
      (q ∉ progQueryList (effective s.patches H) p ∧ findReader s.reads q = none)) := by
  induction p generalizing s with
  | done r => simp [plift, lift, embed, PTrace.runFrom, evalProgram, progQueryList]
  | ask q next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q next) = PTrace.read o q (fun a => plift o (next a)) := rfl
    rw [h1]
    simp only [PTrace.runFrom, evalProgram, progQueryList]
    obtain ⟨hres, hpat, hfr⟩ := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    refine ⟨hres, hpat, fun q' => ?_⟩
    rw [hfr q']
    simp only [List.mem_cons, not_or, findReader]
    by_cases heq : q = q'
    · subst heq; simp
    · have hne : q' ≠ q := Ne.symm heq
      simp [heq, hne]

end CampaignClean
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.runCleanCap_reads_length
#print axioms ManySpend.RplHiddenW.runCleanCap_fiber_iff
#print axioms ManySpend.RplHiddenW.cleanCampaign_indep_k
#print axioms ManySpend.RplHiddenW.cleanCampaign_patched_length_le
#print axioms ManySpend.RplHiddenW.oracleRel_install
