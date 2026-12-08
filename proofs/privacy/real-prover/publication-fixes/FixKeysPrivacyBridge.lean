import FixKeysGameHop
import FixKeysArith
import SatWallet
import R2LPAllCampaign
import R2LAsm2CampaignGen

/-!
# FixKeysPrivacyBridge — Connecting `FixKeysGameHop` to the Many-Payments Privacy Model

Provides the four bridge ingredients linking `FixKeysGameHop.rom_upload_keys_game_hop` to
`privacy_many_payments_emitted_rust`:
1. **Oracle determinism & read-count envelope** for `pexecution RPq env .real () C d`:
   `pexecution_real_congr_oracle` and `quickProviderAllSlots_real_reads_le_phase`
   (`(logReads ...).length ≤ ManySpend.CampOwn.phase q k n p`).
2. **Exact nonce-replacement invariance** under `walletMu` / `walletNu` (`SatWallet`):
   overwriting the 8 nonce coordinates of `realCoins` across `n` calls with independent uniform
   256-bit keys `K : Fin n → Fin 8 → State` leaves `Own3.randLaw` (and `randCampaignLaw`)
   100% invariant (`uploadIdealLaw_eq_randLaw`).
3. **Generic `campaignLoopGen` congruence** under `CBounded C q k n p` (`campaignLoopGen_congr_callFn`),
   showing duplicate-key refusal agrees identically with the unrefused emitted loop whenever all
   `n` calls have injective 8-key tuples.
4. **Unrounded privacy bound** for `quickProviderAllSlots`
   (`privacy_many_payments_quick_real_allSlots_core_unrounded`), exposing the exact slack before
   rounding to `((q + k + n + p : Nat) : ℚ) / 2^100`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixKeys

open Classical
open scoped BigOperators
open PTOP PTOP.Quick PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.T1AssemblyPivot (indicator expect_uniform)
open PTOP.PrivacyGame (average average_const average_equiv average_prod average_comm uniform)
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.CampaignSplice
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L.Asm2
open V1Close

local notation "Pw" => ManySpend.Capacity.providerReadCap
private abbrev walletMuU := PTOP.Satisfier.walletMu
private abbrev walletNuU := PTOP.Satisfier.walletNu
private abbrev walletProdU := PTOP.Satisfier.wallet_product

/-! ## 1. Oracle Trace Determinism & Real-World Read Envelope -/

/-- Chronological list of oracle query addresses read in an `HonestCall.Log`. -/
def logReads {Public Request Publication Q A Ctx : Type} :
    List (Entry Public Request Publication Q A Ctx) → List Q
  | [] => []
  | .read _ q _ :: t => q :: logReads t
  | .event _ :: t => logReads t

theorem logReads_append {Public Request Publication Q A Ctx : Type}
    (l₁ l₂ : List (Entry Public Request Publication Q A Ctx)) :
    logReads (l₁ ++ l₂) = logReads l₁ ++ logReads l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e t ih => cases e <;> simp [logReads, ih]

/-- If two oracles `H₁` and `H₂` agree on every address in `logReads (t.run H₁).2`, then
`t.run H₁ = t.run H₂`. -/
theorem trace_run_congr_oracle {Public Request Publication Q A Ctx R : Type}
    (H₁ H₂ : Q → A) (t : Trace Public Request Publication Q A Ctx R)
    (hagree : ∀ q ∈ logReads (t.run H₁).2, H₁ q = H₂ q) :
    t.run H₁ = t.run H₂ := by
  induction t with
  | done r => rfl
  | read o q next ih =>
    have hq : H₁ q = H₂ q := hagree q (by simp [Trace.run, logReads])
    have htail : ∀ q' ∈ logReads ((next (H₁ q)).run H₁).2, H₁ q' = H₂ q' :=
      fun q' hq' => hagree q' (by simp [Trace.run, logReads, hq'])
    have hnext := ih (H₁ q) htail
    simp only [Trace.run, hq] at hnext ⊢
    rw [hnext]
  | mark e next ih =>
    have htail : ∀ q' ∈ logReads (next.run H₁).2, H₁ q' = H₂ q' :=
      fun q' hq' => hagree q' (by simp [Trace.run, logReads, hq'])
    have hnext := ih htail
    simp only [Trace.run, hnext]

/-- The real-world trace `HonestCall.game P E .real d C c st ss i j o` depends on `d` ONLY through
`d.family`, `d.samplerCoins`, `d.codeCoins`, `d.ownCoins` (NOT `d.oracle`). -/
theorem game_real_indep_oracle
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o,
      HonestCall.game P E .real { d with oracle := H } C c st ss i j o =
        HonestCall.game P E .real d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intro c st ss i j o; simp only [HonestCall.game, ih]
  | call r del next ih =>
    intro c st ss i j o
    simp only [HonestCall.game, HonestCall.checkedCall, ih]
  | prove x w next ih => intro c st ss i j o; simp only [HonestCall.game, ih]
  | submit code next ih => intro c st ss i j o; simp only [HonestCall.game, ih]
  | advance p next ih => intro c st ss i j o; simp only [HonestCall.game, ih]

/-- Real-world `pexecution` observation determinism from `logReads`. -/
theorem pexecution_real_congr_oracle
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (H₂ : Q → A)
    (hagree : ∀ q ∈ logReads (HonestCall.execution RP.base E .real c C d).2, d.oracle q = H₂ q) :
    pobservation (pexecution RP E .real c C d) =
      pobservation (pexecution RP E .real c C { d with oracle := H₂ }) := by
  have hr1 := pexecution_real RP E c C d
  have hr2 := pexecution_real RP E c C { d with oracle := H₂ }
  unfold pobservation
  rw [hr1.1, hr1.2.1, hr2.1, hr2.2.1]
  have hex : HonestCall.execution RP.base E .real c C d =
      HonestCall.execution RP.base E .real c C { d with oracle := H₂ } := by
    unfold HonestCall.execution
    rw [game_real_indep_oracle RP.base E d H₂ C]
    exact trace_run_congr_oracle d.oracle H₂ _ hagree
  rw [hex]

private theorem trace_run_bind_logReads {Public Request Publication Q A Ctx R S : Type}
    (H : Q → A) (t : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    ((t.bind f).run H).1 = ((f (t.run H).1).run H).1 ∧
    logReads ((t.bind f).run H).2 = logReads (t.run H).2 ++ logReads ((f (t.run H).1).run H).2 := by
  induction t with
  | done r => simp [Trace.bind, Trace.run, logReads]
  | read o q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    simp [Trace.bind, Trace.run, logReads, h1, h2]
  | mark e next ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [Trace.bind, Trace.run, logReads, h1, h2]

private theorem lift_run_logReads_length {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) :
    (logReads ((HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).run H).2).length =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.lift, Trace.run, logReads, List.length_cons, ManySpend.FiniteTree.queries]
    rw [ih (H q)]
    omega

private theorem external_run_logReads_length
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) :
    ∀ st ss,
      (logReads ((HonestCall.external P o p st ss).run H).2).length =
        ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => intro _ _; rfl
  | ask q next ih =>
    intro st ss
    simp only [HonestCall.external, Trace.run, logReads, List.length_cons, ManySpend.FiniteTree.queries]
    rw [ih (H q)]
    omega

/-- Real-world total oracle-query count bound for any `CBounded C q k n p` campaign. -/
theorem execution_real_reads_le
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V Pcap N : Nat)
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (E.verify pub) ≤ V)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (E.ownProve ctx pub w seed) ≤ Pcap)
    (hSam : ∀ i c r x st seed H, ManySpend.FiniteTree.queries H (P.sampler i c r x st seed) = 0)
    (hCode : ∀ i c r x w s st seed H, ManySpend.FiniteTree.queries H (P.code i c r x w s st seed) ≤ N)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ q k n p, ManySpend.CampaignBound.CBounded C q k n p →
      ∀ c st ss i j o,
        (logReads ((HonestCall.game P E .real d C c st ss i j o).run d.oracle).2).length ≤
          q + k * V + p * Pcap + n * N := by
  induction C with
  | stop b => intros; exact Nat.zero_le _
  | ask addr next ih =>
    intro q k n p hB c st ss i j o
    obtain ⟨hq1, hnext⟩ := hB
    simp only [HonestCall.game, Trace.run, logReads, List.length_cons]
    have ht := ih (d.oracle addr) (q - 1) k n p (hnext _) c
      (P.observeRead addr (d.oracle addr) st) (P.simObserveRead addr (d.oracle addr) ss) i j o
    omega
  | call r del next ih =>
    intro q k n p hB c st ss i j o
    obtain ⟨hn1, hnext⟩ := hB
    simp only [HonestCall.game]
    rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append]
    simp only [Trace.run, logReads]
    have hchk : (logReads ((HonestCall.checkedCall P .real d i c r st ss).run d.oracle).2).length ≤ N := by
      unfold HonestCall.checkedCall
      dsimp only
      simp only [Trace.run, logReads]
      split
      · simp only [HonestCall.phaseCall, HonestCall.Provider.honest, Trace.bind, Trace.run, logReads]
        rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append]
        rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append, lift_run_logReads_length, hSam]
        simp only [Nat.zero_add, Trace.run, logReads, List.length_nil, Nat.add_zero]
        rw [lift_run_logReads_length]
        exact hCode _ _ _ _ _ _ _ _ _
      · simp [Trace.run, logReads]
    have hmul : N + (q + k * V + p * Pcap + (n - 1) * N) = q + k * V + p * Pcap + n * N := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [Nat.succ_mul]; omega
    exact (Nat.add_le_add hchk (ih _ q k (n - 1) p (hnext _) c _ _ (i + 1) j o)).trans hmul.le
  | prove x w next ih =>
    intro q k n p hB c st ss i j o
    obtain ⟨hp1, hnext⟩ := hB
    simp only [HonestCall.game]
    rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append, external_run_logReads_length]
    simp only [Trace.run, logReads]
    have hown : ManySpend.FiniteTree.queries d.oracle
        (if @decide (P.relation x w) (P.relationDecidable x w)
          then E.ownProve c x w (d.ownCoins o) else .done none) ≤ Pcap := by
      split
      · exact hO _ _ _ _ _
      · exact Nat.zero_le _
    have hmul : Pcap + (q + k * V + (p - 1) * Pcap + n * N) = q + k * V + p * Pcap + n * N := by
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp [Nat.succ_mul]; omega
    exact (Nat.add_le_add hown (ih _ q k n (p - 1) (hnext _) c _ _ i j (o + 1))).trans hmul.le
  | submit code next ih =>
    intro q k n p hB c st ss i j o
    obtain ⟨hk1, prep, hprep, hcode, hnext⟩ := hB
    simp only [HonestCall.game]
    rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append, external_run_logReads_length]
    rw [(trace_run_bind_logReads d.oracle _ _).2, List.length_append, external_run_logReads_length]
    simp only [Trace.run, logReads]
    have hc := hcode d.oracle
    have hmul : prep + (V + (q - prep + (k - 1) * V + p * Pcap + n * N)) ≤
        q + k * V + p * Pcap + n * N := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.succ_mul]; omega
    exact (Nat.add_le_add hc
      (Nat.add_le_add (hV _ d.oracle) (ih _ (q - prep) (k - 1) n p (hnext _) c _ _ i (j + 1) o))).trans hmul
  | advance prop next ih =>
    intro q k n p hB c st ss i j o
    simp only [HonestCall.game, Trace.run, logReads]
    exact ih q k n p hB (E.contextStep c prop) st ss i j o

private theorem queries_bind_done {Q A R S : Type} [DecidableEq Q]
    (H : Q → A) (p : HonestCall.Program Q A R) (f : R → S) :
    ManySpend.FiniteTree.queries H (p.bind (fun r => .done (f r))) =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, ManySpend.FiniteTree.queries, ih]

private theorem queries_convert {R : Type}
    (H : Bytes → State) (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State R) :
    ManySpend.FiniteTree.queries H (ManySpend.convert p) =
      (AspisV8R19.MemoizedProgramLaw.eval H p).1.length := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [ManySpend.convert, ManySpend.FiniteTree.queries,
      AspisV8R19.MemoizedProgramLaw.eval, List.length_cons, ih (H q)]
    omega

private theorem queries_convert_record {R : Type}
    (H : Bytes → State) (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State R) :
    ManySpend.FiniteTree.queries H (ManySpend.convert (PVSim.Causal.record p)) =
      (AspisV8R19.MemoizedProgramLaw.eval H p).1.length := by
  rw [queries_convert, PVSim.Causal.record_eval]

/-- `quickProviderAllSlots` real-world execution reads at most `ManySpend.CampOwn.phase q k n p`
oracle addresses on every draw `d` and every `C` in `ManySpend.CampOwn.Class C q k n p`. -/
theorem quickProviderAllSlots_real_reads_le_phase
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : attAdapter.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) attAdapter.Wire Bytes State Unit (WireMulti.Seed rows))
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (q k n p : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request attAdapter.Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    let baseRP := providerWithAG attAdapter rows fallback entry side rel st0 simInitial A
      realModelEarlyGuard tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
    let RPq := { baseRP with
      base := { baseRP.base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint tg g4 ndCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
    (logReads (HonestCall.execution RPq.base env .real () C d).2).length ≤
      ManySpend.CampOwn.phase q k n p := by
  intro baseRP RPq
  have hSam : ∀ i c r x st seed H,
      ManySpend.FiniteTree.queries H (RPq.base.sampler i c r x st seed) = 0 := by
    intros; rfl
  have hCode : ∀ i c r x w s st seed H,
      ManySpend.FiniteTree.queries H (RPq.base.code i c r x w s st seed) ≤ Pw := by
    intro i c r x w s st seed H
    dsimp only [RPq, quickNativeCodeAllSlots]
    rw [queries_bind_done, queries_convert_record]
    exact ManySpend.Capacity.native_read_envelope H _ _
  have hle := execution_real_reads_le RPq.base env 1111 Pw Pw hV hO hSam hCode d C q k n p hclass
    () RPq.base.initial RPq.base.simInitial 0 0 0
  refine hle.trans ?_
  unfold ManySpend.CampOwn.phase ManySpend.CampaignBound.bnd
  omega

/-! ## 2. Exact `setNonces` Invariance under `walletMu` / `walletNu` -/

/-- Overwrite the 8 nonce coordinates of `pc : PC50` with `ks : Fin 8 → State`, leaving all 256
OS-RNG root and saltSeed coordinates untouched. -/
def setNonces (pc : PC50) (ks : Fin 8 → State) : PC50 := fun cn =>
  match cn.2 with
  | .nonce => ks cn.1
  | _ => pc cn

/-- Overwrite the 8 nonce coordinates of `sd.realCoins`. -/
def setSeedRealNonces {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} {P : Fin m → PublicProtocol pivot F E}
    (sd : Multi.TableSeed P) (ks : Fin 8 → State) : Multi.TableSeed P :=
  { sd with realCoins := setNonces sd.realCoins ks }

/-- Intra-call distinct-keys predicate matching `upload.rs:64`: `keys[..i].contains(&keys[i])` is
false for all `i < 8`. -/
def keysDistinct (pc : PC50) : Prop :=
  Function.Injective (fun i : Fin 8 => pc (i, .nonce))

theorem setNonces_keysDistinct (pc : PC50) (ks : Fin 8 → State) :
    keysDistinct (setNonces pc ks) ↔ Function.Injective ks := Iff.rfl

/-- Polymorphic coordinate-overwrite invariance for uniform distributions on `CoinCoord50 → B`
(abstract `B`, zero `Fintype` unfolding). -/
private theorem poly_setNonces_invariance {B : Type} [Fintype B] [Nonempty B]
    (f : (CoinCoord50 → B) → ℚ) :
    average (fun pc : CoinCoord50 → B =>
      average (fun ks : Fin 8 → B =>
        f (fun cn => match cn.2 with | .nonce => ks cn.1 | _ => pc cn))) =
    average f := by
  let NonNonce := { cn : CoinCoord50 // cn.2 ≠ .nonce }
  let e : _root_.Equiv (CoinCoord50 → B) ((Fin 8 → B) × (NonNonce → B)) :=
    { toFun := fun pc => (fun i => pc (i, .nonce), fun cn => pc cn.val)
      invFun := fun p cn =>
        match h : cn.2 with
        | .nonce => p.1 cn.1
        | .root r => p.2 ⟨cn, by simp [h]⟩
        | .saltSeed s => p.2 ⟨cn, by simp [h]⟩
      left_inv := fun pc => by
        funext ⟨a, fld⟩
        cases fld <;> rfl
      right_inv := fun ⟨ks, rest⟩ =>
        Prod.ext
          (funext fun i => rfl)
          (funext fun ⟨⟨a, fld⟩, hne⟩ => by
            cases fld
            · exact (hne rfl).elim
            · rfl
            · rfl) }
  have hpt : ∀ (old : Fin 8 → B) (rest : NonNonce → B) (ks : Fin 8 → B),
      (fun cn : CoinCoord50 =>
        match cn.2 with
        | .nonce => ks cn.1
        | _ => e.symm (old, rest) cn) = e.symm (ks, rest) := by
    intro old rest ks
    funext ⟨a, fld⟩
    cases fld <;> rfl
  rw [← average_equiv e.symm (fun pc =>
    average (fun ks : Fin 8 → B =>
      f (fun cn => match cn.2 with | .nonce => ks cn.1 | _ => pc cn)))]
  rw [average_prod]
  simp_rw [hpt]
  rw [average_const, average_comm, ← average_prod (fun p => f (e.symm p))]
  exact average_equiv e.symm f

private theorem poly_prod_uniform_eq {Cn B : Type} [Fintype Cn] [DecidableEq Cn] [Fintype B]
    (_pc : Cn → B) :
    (∏ _cn : Cn, (1 : ℚ) / (Fintype.card B : ℚ)) = (1 : ℚ) / (Fintype.card (Cn → B) : ℚ) := by
  rw [Finset.prod_const, Finset.card_univ, one_div_pow, Fintype.card_fun]
  push_cast
  rfl

theorem walletUniform_expectation_eq_average (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw walletMuU walletNuU walletProdU) f = average f := by
  have hmu : ∀ pc : PC50, walletMuU pc = uniform pc := fun pc =>
    poly_prod_uniform_eq pc
  unfold PublicCampaign.walletLaw ofWeights expectation listExpect
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
  have hsum : (∑ pc : PC50, walletMuU pc * f pc) = ∑ pc : PC50, uniform pc * f pc :=
    Finset.sum_congr rfl (fun pc _ => by rw [hmu pc])
  rw [hsum]
  exact expect_uniform f

theorem walletUniform_setNonces_invariance (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw walletMuU walletNuU walletProdU) (fun pc =>
      average (fun ks : Fin 8 → State => f (setNonces pc ks))) =
    expectation (PublicCampaign.walletLaw walletMuU walletNuU walletProdU) f := by
  rw [walletUniform_expectation_eq_average, walletUniform_expectation_eq_average]
  exact poly_setNonces_invariance f

private theorem expect_swap_avg {T A : Type} [Fintype A] [Nonempty A]
    (L : Law T) (g : T → A → ℚ) :
    expectation L (fun t => average (fun a => g t a)) =
      average (fun a => expectation L (fun t => g t a)) := by
  have h1 : expectation L (fun t => average (fun a => g t a)) =
      expectation L (fun t => expectation (uniformLaw A) (fun a => g t a)) := by
    congr 1; funext t; exact (expectation_uniform _).symm
  rw [h1, ManySpend.Own3.expectation_comm L (uniformLaw A) g, expectation_uniform]

theorem tableSeedLaw_setNonces_invariance
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (f : Multi.TableSeed P → ℚ) :
    let walletU := PublicCampaign.walletLaw walletMuU walletNuU walletProdU
    expectation (Multi.tableSeedLaw P walletU) (fun sd =>
      average (fun ks : Fin 8 → State => f (setSeedRealNonces sd ks))) =
    expectation (Multi.tableSeedLaw P walletU) f := by
  intro walletU
  simp only [Multi.tableSeedLaw, expectation_bind, expectation_push, setSeedRealNonces]
  have hswap1 : ∀ (real : PC50),
      expectation walletU (fun sim =>
        expectation (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          average (fun ks : Fin 8 → State => f ⟨setNonces real ks, sim, tapes⟩))) =
      average (fun ks : Fin 8 → State =>
        expectation walletU (fun sim =>
          expectation (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
            f ⟨setNonces real ks, sim, tapes⟩))) := by
    intro real
    have hinner : ∀ sim : PC50,
        expectation (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          average (fun ks : Fin 8 → State => f ⟨setNonces real ks, sim, tapes⟩)) =
        average (fun ks : Fin 8 → State =>
          expectation (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
            f ⟨setNonces real ks, sim, tapes⟩)) :=
      fun sim => expect_swap_avg (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) _
    simp_rw [hinner]
    exact expect_swap_avg walletU _
  simp_rw [hswap1]
  exact walletUniform_setNonces_invariance (fun real =>
    expectation walletU (fun sim =>
      expectation (piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
        f ⟨real, sim, tapes⟩)))

theorem tapeLaw_setNonces_invariance
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E) :
    ∀ (n : Nat) (f : (Fin n → Multi.TableSeed P) → ℚ),
      let walletU := PublicCampaign.walletLaw walletMuU walletNuU walletProdU
      expectation (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun seeds =>
        average (fun K : Fin n → Fin 8 → State =>
          f (fun i => setSeedRealNonces (seeds i) (K i)))) =
      expectation (tapeLaw (Multi.tableSeedLaw P walletU) n) f := by
  intro n
  induction n with
  | zero =>
    intro f walletU
    simp only [tapeLaw, expectation_point]
    have hconst : ∀ K : Fin 0 → Fin 8 → State,
        f (fun i => setSeedRealNonces (Fin.elim0 i) (K i)) = f Fin.elim0 := by
      intro K; congr 1; funext i; exact Fin.elim0 i
    simp_rw [hconst]
    exact average_const _
  | succ n ih =>
    intro f walletU
    let eFin : _root_.Equiv (Fin (n + 1) → Fin 8 → State) ((Fin 8 → State) × (Fin n → Fin 8 → State)) :=
      (Fin.consEquiv (fun _ => Fin 8 → State)).symm
    have hsplit : ∀ (hd : Multi.TableSeed P) (tl : Fin n → Multi.TableSeed P),
        average (fun K : Fin (n + 1) → Fin 8 → State =>
          f (fun i => setSeedRealNonces (Fin.cons (α := fun _ => Multi.TableSeed P) hd tl i) (K i))) =
        average (fun k0 : Fin 8 → State =>
          average (fun Kt : Fin n → Fin 8 → State =>
            f (Fin.cons (α := fun _ => Multi.TableSeed P) (setSeedRealNonces hd k0)
              (fun i => setSeedRealNonces (tl i) (Kt i))))) := by
      intro hd tl
      rw [← average_equiv eFin.symm _]
      rw [average_prod]
      congr 1; funext k0; congr 1; funext Kt
      congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp [eFin]
      · intro j; simp [eFin]
    simp only [tapeLaw, expectation_bind, expectation_push]
    simp_rw [hsplit]
    have hstep1 : ∀ hd : Multi.TableSeed P,
        expectation (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun tl =>
          average (fun k0 : Fin 8 → State =>
            average (fun Kt : Fin n → Fin 8 → State =>
              f (Fin.cons (α := fun _ => Multi.TableSeed P) (setSeedRealNonces hd k0)
                (fun i => setSeedRealNonces (tl i) (Kt i)))))) =
        average (fun k0 : Fin 8 → State =>
          expectation (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun tl =>
            f (Fin.cons (α := fun _ => Multi.TableSeed P) (setSeedRealNonces hd k0) tl))) := by
      intro hd
      rw [expect_swap_avg (tapeLaw (Multi.tableSeedLaw P walletU) n) _]
      congr 1; funext k0
      exact ih (fun tl => f (Fin.cons (α := fun _ => Multi.TableSeed P) (setSeedRealNonces hd k0) tl))
    simp_rw [hstep1]
    exact tableSeedLaw_setNonces_invariance P (fun hd =>
      expectation (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun tl =>
        f (Fin.cons (α := fun _ => Multi.TableSeed P) hd tl)))

/-- Construct a `Draw` from oracle `H`, `n` calls' 8-key tuples `K`, non-nonce seeds `seeds`,
and `rest`. -/
def drawWithUpload {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    {n : Nat} (H : Bytes → State) (K : Fin n → Fin 8 → State)
    (seeds : Fin n → Multi.TableSeed P) (rest : MultiCampaign.Rest P) :
    Draw Unit Bytes State (Multi.TableSeed P) where
  family := ()
  oracle := H
  samplerCoins := MultiCampaign.seedAt P rest.tailSeed (fun i => setSeedRealNonces (seeds i) (K i))
  codeCoins := MultiCampaign.seedAt P rest.tailSeed (fun i => setSeedRealNonces (seeds i) (K i))
  simSamplerCoins := MultiCampaign.seedAt P rest.tailSeed (fun i => setSeedRealNonces (seeds i) (K i))
  simCodeCoins := MultiCampaign.seedAt P rest.tailSeed (fun i => setSeedRealNonces (seeds i) (K i))
  ownCoins := rest.own

/-- Auxiliary law bundling `(ownCoins, seeds)` for `Own3.randLaw` under `walletMu` / `walletNu`. -/
def randAuxLaw {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (n p : Nat) (ownLaw : Law (Fin p → PC50)) :
    Law ((Fin p → PC50) × (Fin n → Multi.TableSeed P)) :=
  let walletU := PublicCampaign.walletLaw walletMuU walletNuU walletProdU
  bind ownLaw (fun ownCoins =>
    push (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun seeds => (ownCoins, seeds)))

/-- **Exact Distributional Identity**: pushing `uploadIdealLaw D outside (randAuxLaw P n p ownLaw)`
through `drawWithUpload` equals `Own3.randLaw P D n p outside tailSeed walletU ownLaw` on EVERY
event! -/
theorem uploadIdealLaw_eq_randLaw
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n p : Nat)
    (outside : Bytes → State) (tailSeed : Multi.TableSeed P)
    (ownLaw : Law (Fin p → PC50))
    (event : Draw Unit Bytes State (Multi.TableSeed P) → Prop) :
    let walletU := PublicCampaign.walletLaw walletMuU walletNuU walletProdU
    (uploadIdealLaw D outside (randAuxLaw P n p ownLaw)).mass
      (fun x => event (drawWithUpload P x.1 x.2.1 x.2.2.2 (Own3.restOf P outside tailSeed x.2.2.1))) =
    (Own3.randLaw P D n p outside tailSeed walletU ownLaw).mass event := by
  intro walletU
  rw [mass_expectation, uploadIdealLaw, expectation_bind, expectation_uniform]
  simp_rw [expectation_bind, expectation_uniform, expectation_push]
  rw [Own3.randLaw, mass_expectation, expectation_bind, expectation_uniform]
  congr 1; funext table
  simp_rw [randAuxLaw, expectation_bind, expectation_push]
  rw [← expectation_uniform, ManySpend.Own3.expectation_comm (uniformLaw (Fin n → Fin 8 → State)) ownLaw]
  rw [ManySpend.Own3.expectation_comm (tapeLaw (Multi.tableSeedLaw P walletU) n) ownLaw]
  congr 1; funext ownCoins
  rw [ManySpend.Own3.expectation_comm (uniformLaw (Fin n → Fin 8 → State))
    (tapeLaw (Multi.tableSeedLaw P walletU) n)]
  simp_rw [expectation_uniform]
  have hdraw : ∀ (seeds : Fin n → Multi.TableSeed P) (K : Fin n → Fin 8 → State),
      drawWithUpload P (extendTable D outside table) K seeds (Own3.restOf P outside tailSeed ownCoins) =
      MultiCampaign.drawOf P D n (Own3.restOf P outside tailSeed ownCoins) table
        (fun i => setSeedRealNonces (seeds i) (K i)) := fun _ _ => rfl
  simp_rw [hdraw]
  exact tapeLaw_setNonces_invariance P n (fun seeds =>
    indicator (event (MultiCampaign.drawOf P D n (Own3.restOf P outside tailSeed ownCoins) table seeds)))

/-! ## 3. Generic `campaignLoopGen` Congruence on Call Functions -/

/-- If `C` satisfies `CBounded C r s c p`, and two call functions `callFn₁, callFn₂` agree at every
call ordinal `i` with `i0 ≤ i < i0 + c`, then `campaignLoopGen` produces identical observations. -/
theorem campaignLoopGen_congr_callFn
    {Secrets Public Witness Request Publication Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn₁ callFn₂ : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Publication × PStore)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, ManySpend.CampaignBound.CBounded C r s c p →
      ∀ ctx store i0 j0 o0,
        (∀ i ctx' req' pub' store', i0 ≤ i → i < i0 + c →
          callFn₁ i ctx' req' pub' d.oracle (d.samplerCoins i) store' =
            callFn₂ i ctx' req' pub' d.oracle (d.samplerCoins i) store') →
        campaignLoopGen publicOf allowed relation callFn₁ env d C ctx store i0 j0 o0 =
          campaignLoopGen publicOf allowed relation callFn₂ env d C ctx store i0 j0 o0 := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro r s c p hB ctx store i0 j0 o0 hagree
    simp only [campaignLoopGen]
    rw [ih (d.oracle q) (r - 1) s c p (hB.2 _) ctx store i0 j0 o0 hagree]
  | call req del next ih =>
    intro r s c p hB ctx store i0 j0 o0 hagree
    obtain ⟨hc1, hnext⟩ := hB
    simp only [campaignLoopGen]
    have hcall : callFn₁ i0 ctx req (publicOf d.family ctx req) d.oracle (d.samplerCoins i0) store =
        callFn₂ i0 ctx req (publicOf d.family ctx req) d.oracle (d.samplerCoins i0) store :=
      hagree i0 ctx req _ store le_rfl (by omega)
    rw [hcall]
    set res :=
      if @decide (allowed ctx req) (Classical.propDecidable _) then
        callFn₂ i0 ctx req (publicOf d.family ctx req) d.oracle (d.samplerCoins i0) store
      else (none, store)
    have htail := ih (if del then some res.1 else none) r s (c - 1) p (hnext _) ctx res.2 (i0 + 1) j0 o0
      (fun i ctx' req' pub' store' h1 h2 => hagree i ctx' req' pub' store' (by omega) (by omega))
    rw [htail]
  | prove x w next ih =>
    intro r s c p hB ctx store i0 j0 o0 hagree
    simp only [campaignLoopGen]
    rw [ih _ r s c (p - 1) (hB.2 _) ctx store i0 j0 (o0 + 1) hagree]
  | submit code next ih =>
    intro r s c p hB ctx store i0 j0 o0 hagree
    obtain ⟨_, prep, _, _, hnext⟩ := hB
    simp only [campaignLoopGen]
    rw [ih _ (r - prep) (s - 1) c p (hnext _) ctx store i0 (j0 + 1) o0 hagree]
  | advance prop next ih =>
    intro r s c p hB ctx store i0 j0 o0 hagree
    simp only [campaignLoopGen]
    rw [ih r s c p hB (env.contextStep ctx prop) store i0 j0 o0 hagree]

/-! ## 4. Unrounded All-Slots Privacy Bound (Exposing Exact Slack) -/

/-- Exact unrounded privacy bound for `quickProviderAllSlots`, identical to
`R2LPAllCampaign.privacy_many_payments_quick_real_allSlots_core` before the final rounding step
`arithmetic_allSlots`. -/
theorem privacy_many_payments_quick_real_allSlots_core_unrounded
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (hReady : ∀ i : Fin m, (rows i).ready = fun _ t => A t)
    (hEG : ∀ i : Fin m, (rows i).protocol.earlyGuard = realModelEarlyGuard)
    (hTG : ∀ i : Fin m, (rows i).protocol.traceGuard = realModelTraceGuard)
    (hG4 : ∀ i : Fin m, (rows i).protocol.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hSuf : ∀ (i : Fin m) (w : ManySpend.Witness F) (x : AspisRR.Public)
      (hist : AspisRR.History) (ch : PublicChallenges7),
      (rows i).protocol.traceGuard ch = true →
      realModelGuard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (ManySpend.input pivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck ch = true)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : attAdapter.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) attAdapter.Wire Bytes State Unit (WireMulti.Seed rows))
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (q k n p : Nat)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed rows)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request attAdapter.Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (ownLaw : HonestCall.Law (Fin p → PC50))
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request attAdapter.Wire Bytes State Unit) → Prop) :
    let baseRP := providerWithAG attAdapter rows fallback entry side rel st0 blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed
    let RPq := { baseRP with
      base := { baseRP.base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
        (st0.nonces.length + st0.nonces.length)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) +
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
  intro RPdAG RPq L
  let RPd := MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed
  have hRPd_eq : RPdAG = RPd :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel st0 blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed hReady hEG hTG hG4
  have hsim_eq : ∀ d, pobservation (pexecution RPq env .simulated () C d) =
      pobservation (pexecution RPd env .simulated () C d) := by
    intro d
    rw [← hRPd_eq]
    exact congrArg pobservation (pexecution_simulated_congr_code RPdAG _ env () C d)
  have hB : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have hdiv_imp : ∀ d,
      pobservation (pexecution RPq env .real () C d) ≠ pobservation (pexecution RPd env .real () C d) →
      ∃ kF : Fin n, PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF d := by
    intro d hne
    rw [← hRPd_eq] at hne
    have hgame_ne :
        (HonestCall.game { RPdAG.base with code := RPq.base.code } env .real d C () st0 blankStore 0 0 0).run d.oracle ≠
        (HonestCall.game RPdAG.base env .real d C () st0 blankStore 0 0 0).run d.oracle := by
      intro heq
      apply hne
      unfold pobservation
      have hr1 := pexecution_real RPq env () C d
      have hr2 := pexecution_real RPdAG env () C d
      rw [hr1.1, hr1.2.1, hr2.1, hr2.2.1]
      have hex : HonestCall.execution RPq.base env .real () C d =
          HonestCall.execution RPdAG.base env .real () C d := heq
      rw [hex]
    obtain ⟨m0, c', r, deliver, next, st', ss', j', o', _, hselAG, hall, hcode_ne⟩ :=
      game_real_run_eq_or_first_diverge RPdAG RPq.base.code env d C () st0 blankStore 0 0 0
        OracleState.empty rfl hgame_ne
    cases c'
    have hsel : ((seek RPd env (fun _ => .real) m0 d C () st0 blankStore 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := by
      rw [← hRPd_eq]; exact hselAG
    have hsel' : ((seek RPd env (fun _ => .real) m0 d C () RPd.base.initial RPd.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := hsel
    have hmem := seek_selected_request_mem RPd env d C () () r deliver next st' ss' m0 j' o' hsel'
    have hlt : m0 < n := by
      letI : DecidableEq State := Classical.decEq State
      exact ManySpend.CampaignBound.bounded_horizon RPd env (fun _ => .real) () C d (q + p * Pw) k n p hB m0 r
        (RPd.base.publicOf d.family () r) hmem
    refine ⟨⟨m0, hlt⟩, r, deliver, next, st', ss', j', o', hsel, hall, ?_⟩
    set idx := Multi.lookup rows fallback r.publicInput
    have hdich := quickNativeCodeAllSlots_run_eq_or_pole pivot
      (rows idx).protocol.g (rows idx).protocol.base (rows idx).protocol.words
      (protocolLayout (rows idx).protocol) (rows idx).protocol.tower (rows idx).protocol.ext
      (rows idx).protocol.terminal (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
      (rows idx).protocol.traceGuard realModelGuard4 realModelNonDegenerateCheck
      (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
      m0 r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
      (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)) d.oracle
      (hSuf idx (Multi.scheduleFamily rows entry r.note) r.publicInput st'.history)
    rcases hdich with hcode_eq | hpole
    · exfalso
      apply hcode_ne
      have heq_rhs :
          (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := attAdapter.Wire) (Ctx := Unit) (.code m0)
            (RPdAG.base.code m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note)
              (d.samplerCoins m0).realCoins st' (d.codeCoins m0))).run d.oracle =
          (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := attAdapter.Wire) (Ctx := Unit) (.code m0)
            (WireMulti.nativeCode attAdapter pivot (rows idx).protocol.g (rows idx).protocol.base
              (rows idx).protocol.words (protocolLayout (rows idx).protocol) (rows idx).protocol.tower
              (rows idx).protocol.ext (rows idx).protocol.terminal (rows idx).protocol.queryPoint
              (rows idx).protocol.foldPoint realModelEarlyGuard (rows idx).protocol.traceGuard
              (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
              (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
              m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
              (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)))).run d.oracle := by
        show (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := attAdapter.Wire) (Ctx := Unit) (.code m0)
          (WireMulti.nativeCode attAdapter pivot (rows idx).protocol.g (rows idx).protocol.base
            (rows idx).protocol.words (protocolLayout (rows idx).protocol) (rows idx).protocol.tower
            (rows idx).protocol.ext (rows idx).protocol.terminal (rows idx).protocol.queryPoint
            (rows idx).protocol.foldPoint (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard
            (rows idx).protocol.guard4 (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
            m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
            (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)))).run d.oracle = _
        rw [hEG idx, hG4 idx]
      exact hcode_eq.trans heq_rhs.symm
    · dsimp only [MsFinal.Candidates.dataAt, candidateData]
      rw [hEG idx, hG4 idx]
      exact hpole
  change distributionDistance
    ((Own3.randLaw (WireMulti.protocols rows) _ n p outside tailSeed
      (PublicCampaign.walletLaw mu nu side.keys) ownLaw).mass _)
    ((Own3.randLaw (WireMulti.protocols rows) _ n p outside tailSeed
      (PublicCampaign.walletLaw mu nu side.keys) ownLaw).mass _) ≤ _
  rw [Own3.randLaw_mass, Own3.randLaw_mass]
  apply Own3.expectation_dist_le
  intro ownCoins hown
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let rest := Own3.restOf (WireMulti.protocols rows) outside tailSeed ownCoins
  let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
    env n p outside tailSeed C side rel ownLaw
  let L_own := MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet
  have hsim_m : L_own.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d))) =
      L_own.mass (fun d => test (pobservation (pexecution RPd env .simulated () C d))) :=
    congrArg L_own.mass (funext fun d => congrArg test (hsim_eq d))
  rw [hsim_m]
  have htri := distributionDistance_le_diff_add L_own
    (fun d => pobservation (pexecution RPq env .real () C d))
    (fun d => pobservation (pexecution RPd env .real () C d))
    (fun d => pobservation (pexecution RPd env .simulated () C d)) test
  have hbase := multiOwn_unrounded_on_randCarrier attAdapter rows fallback entry st0 blankStore
    cost charges serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    hV hO ownLaw hclass ownCoins hown test
  have hdiv_mass :
      L_own.mass (fun d => pobservation (pexecution RPq env .real () C d) ≠
        pobservation (pexecution RPd env .real () C d)) ≤
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
    calc L_own.mass (fun d => pobservation (pexecution RPq env .real () C d) ≠
            pobservation (pexecution RPd env .real () C d))
        ≤ L_own.mass (fun d => ∃ kF : Fin n,
            PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF d) :=
            law_mass_mono L_own _ _ hdiv_imp
      _ ≤ ∑ kF : Fin n, L_own.mass
            (PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF) :=
            law_mass_exists_fin_le L_own _
      _ ≤ ∑ _kF : Fin n, allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) :=
            Finset.sum_le_sum (fun kF _ =>
              one_call_poleAt_mass_le attAdapter rows fallback entry distinct side rel st0 blankStore
                cost charges serialize exposed env q k n p rest C hV hO hclass Dbig kF
                (randCarrier_covers_candU attAdapter rows fallback entry st0 blankStore cost charges
                  serialize exposed env n p outside tailSeed C side rel ownLaw ownCoins hown kF))
      _ = (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  linarith [htri, hbase, hdiv_mass]

#print axioms pexecution_real_congr_oracle
#print axioms quickProviderAllSlots_real_reads_le_phase
#print axioms uploadIdealLaw_eq_randLaw
#print axioms campaignLoopGen_congr_callFn
#print axioms privacy_many_payments_quick_real_allSlots_core_unrounded

end PTOP.R2L.FixKeys
end
