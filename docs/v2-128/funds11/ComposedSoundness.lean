import funds11.OrderedHistory
import compose.Inventory

/-!
# Composed V2 End-to-End Soundness on `V2-PIN-5` (D5, D6, D9, D10 Discharged)

Restates the composed V2 soundness theorems on `V2-PIN-5` (`AspisV2/Funs.lean` `323ccaad`,
`AspisV2Pool/Funs.lean` `5b6689ea`) with parity rows D5, D6, D9, and D10 discharged:

- **Physical custody for native SOL and legacy SPL (D5, D6)**: replaces the Pool-only
  `E.Runtime` (`HistoryW24`) with `PhysicalRuntime E spec` built on `PhysicalHistoryW24`
  (covering all four width-24 Pool instructions, arbitrary interleaved non-Pool roots
  governed by `AtomPoolOwnerWriteRow24` and `SPL-R4`, Agave fee preprocessing, and
  failed-transaction rollbacks, for either `.native vaultKey` or `.spl token sys incinerator sv init`).
- **Authenticated ordered note history & quantitative Option B3 Poseidon2 bounds (D6, D9)**:
  replaces the unordered `Inventory` and qualitative `PairLeafCR`/`PairLeafZeroPreimage`
  premises of `V2.Compose.Experiment.conserved` with `OrderedNoteContext`
  (`OrderedLedgerBridge` outside `E.starkFailure`, transcript charge `≤ allowance`, and
  `Poseidon2OptionB3Bound` at `epsP2Coll24Real (external + allowance)`), proving
  chronological UTXO conservation and physical vault solvency (`no unearned payout`) with
  explicit probability bound `starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)`.
- **Unaided soundness (`v2_theoremA5_pin5`) and full composed soundness (`v2_theoremB6_pin5`)**:
  cleanly separates the unaided soundness + physical custody + chronological UTXO conservation
  theorem (requiring NO `Coupling`, NO `Reduction`, NO `ProverRefinesModel5`) from the full
  multi-user composed theorem adding redirect resistance and 130.24-bit privacy.
- **Zero witness-only liveness rows**: this module imports NO non-vacuity or completeness
  liveness rows (verified separately by `funds11/Isolation.lean`, enforcing the owner's
  16 Dec rule).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Funds11

open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds5 V2.Funds5P V2.Funds10
open V2.Compose V2.Campaign V2Model V2.SimSound3 V2.ZK V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Redirect2 V2.Cost2

/-! ## 1. Strict Vault Drop Requires an Accepted `ASQ2` Proof Across `PhysicalHistoryW24` -/

private theorem outgoing_eq_logOf_paid (es : List Event) :
    (es.map outgoing).sum =
      ((logOf es).map fun q => paid q.withdrawal + paid q.fee).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [logOf, queries, outgoing] at ih ⊢ <;> omega

private theorem exists_pos_of_sum_pos {α : Type} (f : α → ℕ) (xs : List α)
    (h : 0 < (xs.map f).sum) : ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have htail : 0 < (xs.map f).sum := by omega
      obtain ⟨y, hy, hpos⟩ := ih htail
      exact ⟨y, List.mem_cons_of_mem x hy, hpos⟩

/-- Across an arbitrary `PhysicalHistoryW24` (with interleaved non-Pool roots, fee
preprocessing, and rollbacks), any strict physical drop in the native SOL or legacy SPL
vault balance requires a recorded `ASQ2` spend with positive payout and `AcceptedW24`. -/
theorem physical_payout_requires_proof_w24 {p sys cb rb cl s t es}
    {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant s)
    (run : PhysicalHistoryW24 p sys spec cb cl s t es)
    (hDrop : cash spec.toVault t < cash spec.toVault s) :
    ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee ∧ AcceptedW24 p q := by
  have hPhys := physical_custody_w24 sdk hValid hInv0 run
  have hOutPos : 0 < (es.map outgoing).sum := by
    have := hPhys.balanceLe
    omega
  rw [outgoing_eq_logOf_paid] at hOutPos
  obtain ⟨q, hq, hpos⟩ := exists_pos_of_sum_pos (fun q => paid q.withdrawal + paid q.fee)
    (logOf es) hOutPos
  exact ⟨q, hq, hpos, hPhys.authorisation q hq⟩

/-! ## 2. Physical Runtime Premise Bundle (`PhysicalRuntime`) -/

section Composed

variable {R I V : Type} {h m Q k t : ℕ}

/-- Physical runtime premise bundle for a V2 `Experiment`, replacing Pool-only `HistoryW24`
with `PhysicalHistoryW24` for either a native SOL vault (`.native vaultKey`) or a legacy
SPL Token vault (`.spl token sys incinerator sv initial`). -/
structure PhysicalRuntime (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) : Prop where
  /-- The experiment's vault matches the physical custody specification. -/
  vaultEq : E.pool.vault = spec.toVault
  /-- Static validity of the vault specification (`True` for native SOL; `SplVaultSpecValid24`
  for legacy SPL). -/
  valid : spec.valid
  /-- Initial vault custody invariant holds at every sample. -/
  inv0 : ∀ s, spec.invariant (E.run s).initial
  /-- Adopted V1 SDK + Agave runtime rows (4/10/12 Nov, 13/14 Dec, 19 Dec, 21 Dec). -/
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  /-- Cross-crate external agreement (`AspisV2Pool.*` = `AspisV2.*`). -/
  joint : JointExternalAgreement24
  /-- Verifier allocation assumptions (`VerifierAllocations`). -/
  alloc : V2.Refine.Rev.VerifierAllocations
  /-- Physical execution history (Pool roots, interleaved non-Pool roots under
  `AtomPoolOwnerWriteRow24` and `SPL-R4`, fee preprocessing, and rollbacks). -/
  history : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  /-- Physical verifier invocation matches a client offer and is logged in the hash trace. -/
  replay : ∀ s q, q ∈ E.spends s → ∀ c, Invoked q c → c.actual →
    ∃ i, E.matchesCall s c i ∧ c.logged (E.trace s)

/-- Lift any Pool-only `E.Runtime` into `PhysicalRuntime` when the vault specification is
valid, initially satisfied, and preserved by every Pool root. -/
theorem PhysicalRuntime.ofRuntime {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (rt : E.Runtime)
    (hVault : E.pool.vault = spec.toVault)
    (hValid : spec.valid)
    (hInv0 : ∀ s, spec.invariant (E.run s).initial)
    (hPres : ∀ s t e, processAtW24 E.pool.pid spec.toVault E.pool.cb E.pool.cl s t e →
      spec.invariant s → spec.invariant t) :
    PhysicalRuntime E spec :=
  { vaultEq := hVault
    valid := hValid
    inv0 := hInv0
    sdk := rt.sdk
    joint := rt.joint
    alloc := rt.alloc
    history := fun s =>
      physicalHistoryW24_of_historyW24 (by rw [← hVault]; exact rt.history s) hPres
    replay := rt.replay }

theorem PhysicalRuntime.authorised_of_spend {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (rt : PhysicalRuntime E spec) (s : Sample R h Q) (q : Query)
    (mem : q ∈ E.spends s) : ∃ i, E.authorised s q i := by
  have ok := (physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)).authorisation q mem
  obtain ⟨c, inv, actual⟩ := invoked_of_accepted ok
  obtain ⟨i, mt, logged⟩ := rt.replay s q mem c inv actual
  exact ⟨i, mem, ok, c, inv, actual, mt, Call.recorded_of_actual actual logged⟩

theorem PhysicalRuntime.extract_of_authorised {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntime E spec)
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : E.authorised s q i) (ok : ¬ E.missed s) :
    ∃ w, E.extracted s i w := by
  obtain ⟨_, _, c, _, _, ⟨caller, bytes, valid⟩, accepted⟩ := auth
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc caller (hygiene clean)).mp accepted
  rw [bytes] at model
  exact recover clean valid model

theorem PhysicalRuntime.not_starkFailure_of_not_missed {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntime E spec)
    {s : Sample R h Q} (ok : ¬ E.missed s) : ¬ E.starkFailure s := by
  rintro ⟨q, mem, fail⟩
  obtain ⟨i, auth⟩ := rt.authorised_of_spend s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_authorised vf auth ok
  exact fail ⟨i, w, auth, ext⟩

theorem PhysicalRuntime.sound {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntime E spec) :
    mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (V2.SimSound.yes_pure_decide_le E.law E.starkFailure E.missed ?_) E.missed_le
  intro s hFail
  by_contra hClean
  exact rt.not_starkFailure_of_not_missed vf hClean hFail

theorem PhysicalRuntime.redirect_serial_le {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntime E spec)
    (A : E.SerialReduction t) (C : E.GamesFor A) :
    mass E.law E.redirect ≤
      starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k) := by
  have sub : ∀ s, E.redirect s → E.missed s ∨ E.collision A.code A.salt s ∨ E.hit t A s := by
    rintro s ⟨q, i, auth, fresh, serial⟩
    by_cases miss : E.missed s
    · exact .inl miss
    obtain ⟨w, ext⟩ := rt.extract_of_authorised vf auth miss
    by_cases eq : Experiment.candidate A.code A.salt s i = V2.Redirect2.input E.schedule s.2.1 E.target
    · refine .inr (.inr ⟨i, ?_⟩)
      rw [← Experiment.candidate_key A.code A.salt s i, eq, keyPart_input]
    exact .inr (.inl ⟨i, eq, (A.serialEq s q i w auth ext fresh serial).trans serial⟩)
  have union := splitMass E.law E.redirect E.missed
    (fun s => E.collision A.code A.salt s ∨ E.hit t A s) sub
  have rest := splitMass E.law
    (fun s => E.collision A.code A.salt s ∨ E.hit t A s)
    (E.collision A.code A.salt) (E.hit t A) (fun _ h => h)
  linarith only [union, rest, E.missed_le, C.nullifier, E.hit_le A C]

theorem PhysicalRuntime.redirect_le {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntime E spec)
    (A : E.Reduction t) (C : E.CryptoAssumptionsD1 t) :
    mass E.law E.redirect ≤
      starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k) :=
  rt.redirect_serial_le vf (E.ofOpening A) ⟨C.pre, C.prf, C.nullifier A.code A.salt A.cost⟩

/-! ## 3. Ordered Note-History Context and Chronological Conservation Failure Event -/

/-- Authenticated ordered note-history and quantitative Option B3 Poseidon2-24 context
for an `Experiment E` with physical vault custody `spec`.

Discharges:
- qualitative `PairLeafCR` and `PairLeafZeroPreimage` (replaced by `Poseidon2OptionB3Bound`
  at `epsP2Coll24Real (external + allowance)`), and
- unordered `Inventory` (replaced by chronological `OrderedLedgerBridge` outside
  `E.starkFailure`). -/
structure OrderedNoteContext (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (external allowance : ℕ) : Prop where
  /-- Outside `E.starkFailure`, the physical execution events align chronologically with
  the authenticated Option B3 ledger and extracted D1 spend witnesses. -/
  bridge : ∀ s, ¬ E.starkFailure s →
    OrderedLedgerBridge ops spec.unitScale (E.run s).events (events s) (extW s)
  /-- Per-run Poseidon2 query charge of the chronological ledger transcript fits within
  `allowance`. -/
  chargeLe : ∀ s, charge24 (ledgerQueries24 ops (events s) (extW s)) ≤ allowance
  /-- Quantitative Option B3 width-24 Poseidon2 collision and zero-preimage bound at budget
  `external + allowance`. -/
  poseidon2 : Poseidon2OptionB3Bound E.law ops events extW external allowance

/-- Chronological ledger safety and physical vault solvency at sample `s`:
1. Physical vault custody invariant holds at `(E.run s).final`;
2. Every spent note was created at a strictly earlier deposit or spend;
3. Exact chronological UTXO conservation (`deposited = withdrawn + fees + unspent`);
4. No unearned ledger payout (`withdrawn + fees ≤ deposited`);
5. Physical native-SOL or legacy-SPL vault solvency
   (`cash initial + reserve ≤ cash final`, i.e., zero unearned physical payout). -/
def chronoLedgerSafe (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (s : Sample R h Q) : Prop :=
  spec.invariant (E.run s).final ∧
  spentNotes24 ops (events s) (extW s) ≤ createdNotes24 ops (events s) (extW s) ∧
  totalDeposited24 (events s) =
    totalWithdrawn24 (events s) + totalFees24 (events s) + unspentValue24 ops (events s) (extW s) ∧
  totalWithdrawn24 (events s) + totalFees24 (events s) ≤ totalDeposited24 (events s) ∧
  cash E.pool.vault (E.run s).initial + ((E.run s).events.map reserve).sum ≤
    cash E.pool.vault (E.run s).final

/-- Complement event: failure of chronological UTXO conservation or physical vault solvency. -/
def chronoFailure (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (s : Sample R h Q) : Prop :=
  ¬ chronoLedgerSafe E spec ops events extW s

/-- Quantitative upper bound on chronological UTXO conservation / vault solvency failure:
`Pr[chronoFailure] ≤ starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)`. -/
theorem chronoFailure_mass_le (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    mass E.law (chronoFailure E spec ops events extW) ≤
      starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance) := by
  have sub : ∀ s, chronoFailure E spec ops events extW s →
      E.missed s ∨ SeqPoseidon2Break24 ops (events s) (extW s) := by
    intro s hFail
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hNotMiss, hNoBreak⟩ := hNeither
    have hNotStark := rt.not_starkFailure_of_not_missed vf hNotMiss
    have hCons := ordered_utxo_and_vault_conservation rt.sdk rt.valid (rt.inv0 s)
      (rt.history s) (ctx.bridge s hNotStark) hNoBreak
    apply hFail
    unfold chronoLedgerSafe
    rw [rt.vaultEq]
    exact hCons
  have hUnion := splitMass E.law (chronoFailure E spec ops events extW)
    E.missed (fun s => SeqPoseidon2Break24 ops (events s) (extW s)) sub
  have hP2 := seqPoseidon2Break24_mass_le ctx.chargeLe ctx.poseidon2
  linarith only [hUnion, E.missed_le, hP2]

/-- Dominance by the standard 128-bit single-target level `level (external + allowance)`
for every Poseidon2 work budget `external + allowance ≤ 2^128`. -/
theorem chronoFailure_mass_le_level (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (hBudget : external + allowance ≤ 2 ^ 128) :
    mass E.law (chronoFailure E spec ops events extW) ≤
      starkTerm Q k + shaTerm Q + level (external + allowance) :=
  (chronoFailure_mass_le E vf rt ctx).trans
    (add_le_add le_rfl (epsP2Coll24Real_le_level hBudget).2)

/-! ## 4. Restated End-to-End Theorems: Unaided Theorem A5 and Composed Theorem B6 -/

/-- Physical custody and authorisation conclusion at sample `s` (matching and strengthening
`Experiment.custody` for arbitrary `PhysicalHistoryW24` with interleaved non-Pool roots). -/
def physicalCustodyAt (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) (s : Sample R h Q) : Prop :=
  spec.invariant (E.run s).final ∧
  cash E.pool.vault (E.run s).initial + ((E.run s).events.map incoming).sum ≤
    cash E.pool.vault (E.run s).final + ((E.run s).events.map outgoing).sum ∧
  (∀ q ∈ E.spends s, ∃ i, E.authorised s q i) ∧
  (cash E.pool.vault (E.run s).final < cash E.pool.vault (E.run s).initial →
    ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
      E.authorised s q i ∧ (¬ E.missed s → ∃ w, E.extracted s i w)) ∧
  ∀ q ∈ E.spends s, ∀ profile release pool domain lane seq live pay,
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
      (Aeneas.Std.Array.to_slice pay)

/-- **Unaided End-to-End V2 Soundness Result (`Theorem A5` on `V2-PIN-5`)**:
covers both native SOL and legacy SPL vaults without requiring `Coupling`, `Reduction`,
or `ProverRefinesModel5`. -/
structure TheoremA5Result (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (external allowance : ℕ) : Prop where
  /-- STARK soundness: probability of settling a spend without an extracted D1 witness. -/
  soundness : mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q
  /-- Quantitative chronological UTXO conservation and physical vault solvency (discharging
  qualitative `PairLeafCR`/`PairLeafZeroPreimage` and unordered `Inventory`). -/
  chronoConservation : mass E.law (chronoFailure E spec ops events extW) ≤
    starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)
  /-- Deterministic no-double-spend and marker retention across all Pool and non-Pool roots. -/
  noDoubleSpend : ∀ s,
    ((E.spends s).map ident).Nodup ∧
    Keeps E.pool.pid (E.run s).initial (E.run s).final ∧
    ∀ q ∈ E.spends s, ¬ Spent E.pool.pid (E.run s).initial (ident q) ∧
      Spent E.pool.pid (E.run s).final (ident q)
  /-- Deterministic physical custody (native SOL or legacy SPL invariant, balance inequality,
  strict-drop authorisation, and cross-crate `binding_24` agreement). -/
  custody : ∀ s, physicalCustodyAt E spec s

/-- **Unaided V2 Soundness, Physical Custody, and Chronological UTXO Conservation
(`v2_theoremA5_pin5`)**: closes D5, D6, and D9 for BOTH native SOL and legacy SPL pools on
`V2-PIN-5`, using `verifier_checked` (`323ccaad`), `PhysicalRuntime` (adopted V1/SPL/AS2D
runtime rows), and `OrderedNoteContext`. -/
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    TheoremA5Result E spec ops events extW external allowance := by
  refine ⟨rt.sound verifier_checked, chronoFailure_mass_le E verifier_checked rt ctx, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    refine ⟨hPhys.invariant, by rw [rt.vaultEq]; exact hPhys.balanceLe,
      rt.authorised_of_spend s, ?_, fun q _ => cross_crate_binding_24_eq rt.joint⟩
    intro hDrop
    rw [rt.vaultEq] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s) hDrop
    obtain ⟨i, auth⟩ := rt.authorised_of_spend s q hq
    exact ⟨q, i, hpos, auth, rt.extract_of_authorised verifier_checked auth⟩

/-- **Full Composed V2 End-to-End Security Result (`Theorem B6` on `V2-PIN-5`)**:
combines `TheoremA5Result` (STARK soundness, quantitative chronological UTXO conservation,
physical native-SOL or legacy-SPL vault custody, marker uniqueness, and cross-crate
`binding_24` agreement) with multi-user redirect resistance and 130.24-bit privacy. -/
structure TheoremB6Result (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (external allowance t : ℕ) : Prop where
  a5 : TheoremA5Result E spec ops events extW external allowance
  resistance : mass E.law E.redirect ≤
    starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k)
  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    V2.ZK3.Close E.observed E.simulated privacyLimit ∧
    620900 / 10 ^ 45 < privacyLimit ∧ privacyLimit < 620901 / 10 ^ 45 ∧
    privacyLimit < V2.ZK3.dy 130

/-- **Restated Composed V2 Soundness Theorem (`v2_theoremB6_pin5`, serial reduction form)**:
discharges D5 (native SOL physical custody), D6 (legacy SPL physical custody + ordered note
history), and D9 (quantitative Option B3 `PairLeafCR` / `PairLeafZeroPreimage` bounds) on
`V2-PIN-5`. Non-vacuity (D10) is proved separately in `funds11/NonVacuity.lean` using
witness-only liveness rows, strictly isolated from this theorem (verified by
`funds11/Isolation.lean`). -/
theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) (A : E.SerialReduction t) (crypto : E.GamesFor A) :
    TheoremB6Result E spec ops events extW external allowance t :=
  ⟨v2_theoremA5_pin5 E rt ctx,
   rt.redirect_serial_le verifier_checked A crypto,
   ⟨C.asks, E.privacy C⟩⟩

/-- **Restated Composed V2 Soundness Theorem (`v2_theoremB6_pin5_of_opening`, opening
reduction form)**: direct drop-in replacement for `V2.Compose.v2_composed_security_pin5`
taking `PhysicalRuntime` + `OrderedNoteContext` instead of Pool-only `E.Runtime` and
unordered qualitative `Inventory`. -/
theorem v2_theoremB6_pin5_of_opening (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t) :
    TheoremB6Result E spec ops events extW external allowance t :=
  v2_theoremB6_pin5 E rt ctx C (E.ofOpening A)
    ⟨crypto.pre, crypto.prf, crypto.nullifier A.code A.salt A.cost⟩

/-! ## 5. Concrete Numerical Evaluation at `Q = 2^96, k = 1, t_P2 = 2^96` -/

/-- At `Q = 2^96` SHA-256 queries, `k = 1` submission, and `external + allowance = 2^96`
Poseidon2-24 permutation queries, the combined STARK + SHA-256 + Option B3 Poseidon2-24
chronological-conservation failure bound sits strictly below `2^-37`. -/
theorem chrono_bound_q96_k1_lt :
    starkTerm Qpriv 1 + shaTerm Qpriv + epsP2Coll24Real (2 ^ 96) < 1 / (2 : ℝ) ^ 37 := by
  have sub : (2 : ℝ) ^ (-(267 : ℝ) / 2) < 1 / (2 : ℝ) ^ 133 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(267 : ℝ) / 2 < -133)
    norm_num [Real.rpow_neg] at h ⊢
    exact h
  have smaller : (2 : ℝ) ^ (-(668 : ℝ) / 5) < 3 / (4 * (2 : ℝ) ^ 133) := by
    have h : (2 : ℝ) ^ (-(668 : ℝ) / 5) < (2 : ℝ) ^ (-(267 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have sq : ((2 : ℝ) ^ (-(267 : ℝ) / 2)) ^ 2 = 1 / (2 : ℝ) ^ 267 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(267 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg]
    apply h.trans
    by_contra! bad
    have := pow_le_pow_left₀ (by positivity) bad 2
    rw [sq] at this
    rw [show 267 = 133 + 134 by decide, pow_add] at this
    norm_num at this
  have sha : shaTerm Qpriv < 1 / (2 : ℝ) ^ 62 := by
    unfold shaTerm Qpriv
    rw [Nat.choose_two_right]
    norm_num
  have p2 : epsP2Coll24Real (2 ^ 96) < 1 / (2 : ℝ) ^ 112 :=
    epsPairLeaf24_numerical.2.2.2.2.2.2.1
  unfold starkTerm
  simp only [Qpriv, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at *
  linarith only [smaller, sub, sha, p2]

end Composed

#print axioms physical_payout_requires_proof_w24
#print axioms chronoFailure_mass_le
#print axioms chronoFailure_mass_le_level
#print axioms v2_theoremA5_pin5
#print axioms v2_theoremB6_pin5
#print axioms v2_theoremB6_pin5_of_opening
#print axioms chrono_bound_q96_k1_lt

end V2.Funds11
