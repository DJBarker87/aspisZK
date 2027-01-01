import nkrefine.VerifierNK
import nkrefine.WalletCodeNK
import nkmodel.ChronoNK
import nkmodel.Pool8

/-!
# V2-PIN-8 Pool Refinement and Code-Level Spend Extraction (`PoolCodeNK`)

The V2-PIN-8 Pool ELF (`6e7e3627`) and Aeneas translation (`AspisV2Pool`, `25c09b9f`) are
byte-identical to V2-PIN-7 (`docs/v2-128/V2-PIN-8.md`). This module reuses the PIN-7 Pool
proofs (`AdoptedV1SdkRows24`, `As2iGenesis24`, `PhysicalHistoryW24`, `as2i_genesis_derives_all`,
`physical_custody_w24`, `V2.Funds10.cross_crate_binding_24_eq`,
`Expiry6.process_instruction_asq2_not_expired`) and connects them to the translated PIN-8
verifier (`AspisV2Pin8`, `VerifierNK`) and wallet (`WalletCodeNK`):

1. **`cross_crate_binding_24_pin8_pool_eq`**: proves `AspisV2Pin8.r1_pool_adapter_w24.binding_24`
   equals `AspisV2Pool.pair_forest_w24.binding_24` on every input.
2. **`PoolCodeRuntimeNK`**: mirrors `GenesisExecutedVisibleRuntime` from PIN-7 (`sdk`,
   `alloc : ExactReservations`, `genesis`, `history`, and the spend/submission correspondence
   row `spendVerifier` recording an accepting `AspisV2Pin8.verify_unobserved_with_slices` run
   whose SHA-256 calls lie in the visible oracle log `(G.experiment.out s).1`).
3. **Code-level extraction, STARK soundness, custody, and chronological conservation**:
   derives `codeAuthorised_of_spend`, `extract_of_codeAuthorised`, `starkFailure_code_le`,
   `markers_code`, `physicalCustody_code`, `ordered_utxo_and_vault_conservation_code`, and
   `by_stage_code` without assuming `BookNK.acceptsNK` on colliding traces.
4. **`PoolCodeRuntimeNK.toPoolRuntimeNK`**: shows explicitly how every field of
   `V2Model.NK.Chrono.PoolRuntimeNK G spec` (`sdk`, `genesis`, `history`, `authorisedOfSpend`)
   is derived from the reused PIN-7 Pool proofs and `VerifierNK.verifier_pin8_accepts_implies_acceptsNK`.
-/

noncomputable section
namespace V2.NKRefine.PoolCode

open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds11 V2.Funds12
open V2.Compose V2.Campaign V2.SimSound V2.Sound V2.Sound.IOP
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open V2.Expiry6
open V2.NKModel.Cost V2Model.B3 V2Model.NK V2Model.NK.Book V2Model.NK.Stages
open V2Model.NK.Game V2Model.NK.Chrono V2Model.NK.Redirect V2Model.NK.Pool8
open V2.NKRefine.VerifierBlocks V2.NKRefine.Pin8Wire V2.NKRefine.ObservedNK
open V2.NKRefine.Verifier V2.NKRefine.WalletCode
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## 1. Cross-crate binding parity (`AspisV2Pin8` ↔ `AspisV2Pool`) -/

/-- Exact cross-crate binding parity between the translated V2-PIN-8 verifier
(`AspisV2Pin8`, `a99cc563`) and the unchanged Pool ELF (`AspisV2Pool`, `25c09b9f`). -/
theorem cross_crate_binding_24_pin8_pool_eq
    (profile release pool domain : Array U8 32#usize)
    (lane : U8) (seq live : U64) (pay : Array U8 316#usize) :
    AspisV2Pin8.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
      (Aeneas.Std.Array.to_slice pay) :=
  cross_crate_binding_24_pin8_eq profile release pool domain lane seq live pay

/-! ## 2. Trace involution and sublist transport for `Pin8Wire.mapTrace8` -/

theorem mapTrace8_involutive (t : Exchange.Trace) : mapTrace8 (mapTrace8 t) = t := by
  unfold mapTrace8
  rw [List.map_map]
  have hfun : ((fun p : Exchange.Bytes × RO.Digest => (swapHeader8 p.1, p.2)) ∘
      (fun p : Exchange.Bytes × RO.Digest => (swapHeader8 p.1, p.2))) = id := by
    funext ⟨k, d⟩
    simp [swapHeader8_involutive]
  rw [hfun, List.map_id]

theorem traceContains_mapTrace8_of_sublist {z₁ z₂ : Exchange.Trace} {f : Exchange.Bytes → RO.Digest}
    {ks : List Exchange.Bytes}
    (hsub : z₁.Sublist z₂)
    (hc : TraceContains (mapTrace8 z₁) f ks) :
    TraceContains (mapTrace8 z₂) f ks := by
  intro k hk
  have hmap : (mapTrace8 z₁).Sublist (mapTrace8 z₂) := hsub.map _
  exact hmap.subset (hc k hk)

/-! ## 3. Code-level PIN-8 spend execution and `PoolCodeRuntimeNK` -/

/-- Code-level spend/submission correspondence for `GameNK`: the translated V2-PIN-8
verifier (`AspisV2Pin8.verify_unobserved_with_slices`) accepted a proof whose public
statement, envelope, and proof bytes match `G.experiment.offer s i` and whose SHA-256
oracle calls lie in the visible log `mapTrace8 (G.experiment.out s).1`. -/
def Pin8SpendExecuted {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k)
    (s : V2.Compose.Sample (SeedsNK n) h L)
    (_q : V2.Funds10.Query) (i : Fin k) : Prop :=
  let a := G.experiment.offer s i
  ∃ (H : Exchange.Bytes → Block)
    (pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option AspisV2.aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
    (b : Slice U8) (s0 : AspisV2.SolanaDigest),
    SHA H ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s0 = Result.ok (.Ok ()) ∧
    PublicMatch pub o (V2.Sound.RO.Exchange.Strict.Run.publicBytes a.pay a.env) ∧
    StatementMatch pub a.pay.toStatement ∧
    Payment.validate a.pay = some a.pay.toStatement ∧
    Refine.bytes b.val = a.proof ∧
    TraceContains (mapTrace8 (G.experiment.out s).1) (value ∘ H) (RequestsNK pub o b s0 H)

/-- Code-level spend authorisation: `q` is a settled spend in `G.experiment.spends s`,
accepted by the unchanged Pool ELF (`AcceptedW24 G.pool.pid q`), and backed by an
accepting PIN-8 verifier execution matching `G.experiment.offer s i` on the visible log. -/
def codeAuthorised {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k)
    (s : V2.Compose.Sample (SeedsNK n) h L)
    (q : V2.Funds10.Query) (i : Fin k) : Prop :=
  q ∈ G.experiment.spends s ∧
  AcceptedW24 G.pool.pid q ∧
  Pin8SpendExecuted G s q i

/-- Code-level STARK soundness failure event: some settled spend lacks a code-authorised
offer slot `i` with an extracted 139-link `baseNK` / `SpendNK` witness. -/
def codeStarkFailure {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k)
    (s : V2.Compose.Sample (SeedsNK n) h L) : Prop :=
  ∃ q ∈ G.experiment.spends s, ¬ ∃ i w, codeAuthorised G s q i ∧ G.experiment.extracted s i w

/-- Adopted code-level Pool runtime for `GameNK`, mirroring `GenesisExecutedVisibleRuntime`
from PIN-7 on the unchanged Pool ELF (`6e7e3627` / `AspisV2Pool` `25c09b9f`) paired with
the translated V2-PIN-8 verifier (`AspisV2Pin8` `a99cc563`). -/
structure PoolCodeRuntimeNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (spec : VaultCustodySpec G.pool.pid) : Prop where
  sdk : AdoptedV1SdkRows24 G.pool.pid G.pool.sys G.pool.cb G.pool.rb G.pool.cl
  /-- Named verifier allocation-success premise (`64#usize` and `60#usize`), never an axiom. -/
  alloc : ExactReservations
  genesis : ∀ s, ∃ sPre,
    As2iGenesis24 G.pool.pid G.pool.sys spec G.pool.vault G.pool.cb G.pool.cl
      sPre (G.experiment.run s).initial
  history : ∀ s,
    PhysicalHistoryW24 G.pool.pid G.pool.sys spec G.pool.cb G.pool.cl
      (G.experiment.run s).initial (G.experiment.run s).final (G.experiment.run s).events
  /-- Spend/submission correspondence row: every settled spend executed the translated
  PIN-8 verifier against the visible oracle log for some offered slot `i : Fin k`. -/
  spendVerifier : ∀ s q, q ∈ G.experiment.spends s → ∃ i, Pin8SpendExecuted G s q i

/-! ## 4. Deriving `codeAuthorised`, `acceptsNK`, extraction, soundness, and custody -/

/-- Every settled spend in `G.experiment.spends s` is code-authorised (combining the
reused PIN-7 Pool proof `physical_custody_w24` for `AcceptedW24` with `rt.spendVerifier`). -/
theorem PoolCodeRuntimeNK.codeAuthorised_of_spend {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec)
    (s : V2.Compose.Sample (SeedsNK n) h L) (q : V2.Funds10.Query)
    (hq : q ∈ G.experiment.spends s) :
    ∃ i, codeAuthorised G s q i := by
  obtain ⟨sPre, hGen⟩ := rt.genesis s
  have hAll := as2i_genesis_derives_all (masterKey := G.pool.pid) rt.sdk hGen
  have hCust := physical_custody_w24 rt.sdk hAll.1 hAll.2.2.1 (rt.history s)
  have hAcc : AcceptedW24 G.pool.pid q := hCust.authorisation q hq
  obtain ⟨i, hExec⟩ := rt.spendVerifier s q hq
  exact ⟨i, hq, hAcc, hExec⟩

/-- On every clean trace (`¬ G.experiment.missed s`), any code-authorised spend satisfies
`BookNK.acceptsNK` (at the canonical parsed `(claims, order, stops)`) on `G.experiment.trace s`
via `VerifierNK.verifier_pin8_accepts_implies_acceptsNK`. -/
theorem PoolCodeRuntimeNK.acceptsNK_of_codeAuthorised {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec) (W : WalletCodeNK G)
    {s : V2.Compose.Sample (SeedsNK n) h L} {q : V2.Funds10.Query} {i : Fin k}
    (hAuth : codeAuthorised G s q i)
    (hClean : ¬ G.experiment.missed s) :
    let a := G.experiment.offer s i
    ∃ claims order stops,
      V2Model.NK.Book.acceptsNK L (G.experiment.trace s) ⟨a.pay, a.env, a.proof, claims, order, stops⟩ := by
  obtain ⟨_, _, H, pub, o, b, s0, hSHA, hOk, hPub, hStmt, hVal, hProof, hVis⟩ := hAuth
  have hCov : V2Model.NK.Book.coveredNK (G.queries s.1 s.2.1) L (G.experiment.trace s) :=
    Classical.not_not.mp hClean
  obtain ⟨logL, ⟨v⟩, okBad⟩ := hCov
  have okClean : Clean (fun _ _ _ => False) logL := RO.unmarked okBad
  have hTraceSub : TraceContains (mapTrace8 (G.experiment.trace s)) (value ∘ H)
      (RequestsNK pub o b s0 H) :=
    traceContains_mapTrace8_of_sublist (W.observe_sublist s) hVis
  have hInv : mapTrace8 (mapTrace8 (G.experiment.trace s)) = G.experiment.trace s :=
    mapTrace8_involutive (G.experiment.trace s)
  have v' : Exchange.Lift V2.Cost2.v2EquivF_comp (G.queries s.1 s.2.1) L
      (mapTrace8 (mapTrace8 (G.experiment.trace s))) logL := by
    rwa [hInv]
  obtain ⟨claims, order, stops, hAcc⟩ :=
    verifier_pin8_accepts_implies_acceptsNK hSHA
      (G.experiment.offer s i).pay (G.experiment.offer s i).env hVal hPub hStmt rt.alloc
      v' okClean hTraceSub hOk
  rw [hInv, hProof] at hAcc
  exact ⟨claims, order, stops, hAcc⟩

/-- On every clean trace (`¬ G.experiment.missed s`), any code-authorised spend extracts a
valid 139-link `baseNK` witness `w : Witness M` and valid `SpendWitnessNK` (`SpendNK`)
via `VerifierNK.verifier_pin8_extracts_nk` (requiring no assumption on `offer.claims/order/counters`). -/
theorem PoolCodeRuntimeNK.extract_of_codeAuthorised {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec) (W : WalletCodeNK G)
    {s : V2.Compose.Sample (SeedsNK n) h L} {q : V2.Funds10.Query} {i : Fin k}
    (hAuth : codeAuthorised G s q i)
    (hClean : ¬ G.experiment.missed s) :
    ∃ w : Witness M, G.experiment.extracted s i w := by
  obtain ⟨_, _, H, pub, o, b, s0, hSHA, hOk, hPub, hStmt, hVal, hProof, hVis⟩ := hAuth
  have hCov : V2Model.NK.Book.coveredNK (G.queries s.1 s.2.1) L (G.experiment.trace s) :=
    Classical.not_not.mp hClean
  have hTraceSub : TraceContains (mapTrace8 (G.experiment.trace s)) (value ∘ H)
      (RequestsNK pub o b s0 H) :=
    traceContains_mapTrace8_of_sublist (W.observe_sublist s) hVis
  have hInv : mapTrace8 (mapTrace8 (G.experiment.trace s)) = G.experiment.trace s :=
    mapTrace8_involutive (G.experiment.trace s)
  have hCov' : V2Model.NK.Book.coveredNK (G.queries s.1 s.2.1) L
      (mapTrace8 (mapTrace8 (G.experiment.trace s))) := by
    rwa [hInv]
  obtain ⟨w, hw⟩ := verifier_pin8_extracts_nk hSHA
    (G.experiment.offer s i).pay (G.experiment.offer s i).env hVal hPub hStmt rt.alloc
    hCov' hTraceSub hOk
  rw [hInv, hProof] at hw
  exact ⟨w, hw⟩

/-- **Proved code-level STARK soundness bound**:
`mass G.experiment.law (codeStarkFailure G) ≤ errorNK Q k L` directly from
`PoolCodeRuntimeNK` + `WalletCodeNK` + `VerifierNK.verifier_pin8_extracts_nk` + `missed_le_nk`. -/
theorem starkFailure_code_le {I V : Type} {h m n r L k Q : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G)
    {spec : VaultCustodySpec G.pool.pid}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (rt : PoolCodeRuntimeNK G spec) :
    mass G.experiment.law (codeStarkFailure G) ≤ (errorNK Q k L : ℝ) := by
  refine le_trans
    (V2.SimSound.yes_pure_decide_le G.experiment.law (codeStarkFailure G)
      G.experiment.missed ?_)
    (missed_le_nk G fits)
  rintro s ⟨q, mem, fail⟩ clean
  obtain ⟨i, auth⟩ := rt.codeAuthorised_of_spend s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_codeAuthorised W auth (fun bad => bad clean)
  exact fail ⟨i, w, auth, ext⟩

/-- **Proved nullifier marker uniqueness, monotonic retention, and freshness**
directly from the reused PIN-7 Pool proofs (`as2i_genesis_derives_all`, `physical_custody_w24`). -/
theorem markers_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec) :
    ∀ s,
      ((G.experiment.spends s).map ident).Nodup ∧
      Keeps G.pool.pid (G.experiment.run s).initial (G.experiment.run s).final ∧
      (∀ q ∈ G.experiment.spends s,
        ¬ Spent G.pool.pid (G.experiment.run s).initial (ident q) ∧
          Spent G.pool.pid (G.experiment.run s).final (ident q)) := by
  intro s
  obtain ⟨sPre, hGen⟩ := rt.genesis s
  have hAll := as2i_genesis_derives_all (masterKey := G.pool.pid) rt.sdk hGen
  have hCust := physical_custody_w24 rt.sdk hAll.1 hAll.2.2.1 (rt.history s)
  exact ⟨hCust.unique, hCust.retained,
    fun q hq => ⟨hCust.fresh q hq, hCust.occupied q hq⟩⟩

/-- **Proved physical vault custody (native SOL and legacy SPL) with code-level PIN-8
verifier execution and witness extraction**, reusing `physical_custody_w24` and proving
cross-crate binding parity `AspisV2Pin8.binding_24 = AspisV2Pool.binding_24`. -/
theorem physicalCustody_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G) {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec) :
    ∀ s,
      spec.invariant (G.experiment.run s).final ∧
      cash G.pool.vault (G.experiment.run s).initial + ((G.experiment.run s).events.map incoming).sum ≤
        cash G.pool.vault (G.experiment.run s).final + ((G.experiment.run s).events.map outgoing).sum ∧
      (cash G.pool.vault (G.experiment.run s).final < cash G.pool.vault (G.experiment.run s).initial →
        ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
          codeAuthorised G s q i ∧
          (¬ G.experiment.missed s → ∃ w, G.experiment.extracted s i w)) ∧
      ∀ profile release pool domain lane seq live pay,
        AspisV2Pin8.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
        AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
          (Aeneas.Std.Array.to_slice pay) := by
  intro s
  obtain ⟨sPre, hGen⟩ := rt.genesis s
  have hAll := as2i_genesis_derives_all (masterKey := G.pool.pid) rt.sdk hGen
  have hCust := physical_custody_w24 rt.sdk hAll.1 hAll.2.2.1 (rt.history s)
  have hVaultEq : G.pool.vault = spec.toVault := hAll.2.1
  refine ⟨hCust.invariant, ?_, ?_, cross_crate_binding_24_pin8_pool_eq⟩
  · rw [hVaultEq]; exact hCust.balanceLe
  · intro hDrop
    rw [hVaultEq] at hDrop
    have hBal := hCust.balanceLe
    have hOutPos : 0 < ((G.experiment.run s).events.map outgoing).sum := by omega
    have hHasQ : ∃ q ∈ G.experiment.spends s, 0 < paid q.withdrawal + paid q.fee := by
      have hAux : ∀ (es : List Event), 0 < (es.map outgoing).sum →
          ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee := by
        intro es
        induction es with
        | nil => intro h; simp at h
        | cons e es ih =>
          intro h
          simp only [List.map_cons, List.sum_cons] at h
          cases e with
          | init _ =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩
          | deposit _ =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩
          | spend q =>
            by_cases hq : 0 < paid q.withdrawal + paid q.fee
            · exact ⟨q, by simp [logOf, V2.Funds10.queries], hq⟩
            · simp only [outgoing] at h
              have hTail : 0 < (es.map outgoing).sum := by omega
              obtain ⟨q', hq', hp'⟩ := ih hTail
              exact ⟨q', by simp only [logOf, List.flatMap_cons, V2.Funds10.queries, List.singleton_append]; exact List.mem_cons_of_mem _ hq', hp'⟩
          | checkpoint =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩
          | setLimits =>
            simp [outgoing] at h
            obtain ⟨q, hq, hp⟩ := ih h
            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩
      exact hAux (G.experiment.run s).events hOutPos
    obtain ⟨q, hqMem, hqPos⟩ := hHasQ
    obtain ⟨i, hAuth⟩ := rt.codeAuthorised_of_spend s q hqMem
    exact ⟨q, i, hqPos, hAuth, fun hClean => rt.extract_of_codeAuthorised W hAuth hClean⟩

/-! ## 5. Code-level chronological UTXO + vault conservation (`by_stage_code`) -/

/-- Code-level ordered ledger context mirroring `ChronoNK.GenesisOrderedNoteContextNK`,
with `terminalOfferMatch` referencing `codeAuthorised` (translated PIN-8 verifier execution)
rather than model-level `acceptsNK`. -/
structure GenesisOrderedNoteContextCodeNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k))
    (external reserveWork : ℕ) : Prop where
  incomingEq : ∀ s, ((G.experiment.run s).events.map incoming).sum =
    totalDeposited24 (events s) * spec.unitScale
  outgoingEq : ∀ s, ((G.experiment.run s).events.map outgoing).sum =
    (totalWithdrawn24 (events s) + totalFees24 (events s)) * spec.unitScale
  nullifierInjective : ∀ s, (ledgerNullifiers24 (events s)).Nodup
  authenticAnchors : ∀ s (i : Nat) (hi : i < (events s).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events s)[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      (events s)[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot opsNK.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          ((events s)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf opsNK = some leaf
  terminalOfferMatch : ∀ s (i : Nat) (hi : i < (events s).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events s)[i]'hi = .terminal laneId pub →
    ∃ (slot : Fin k) (q : V2.Funds10.Query)
      (hVal : Payment.validate (G.experiment.offer s slot).pay = some (G.experiment.offer s slot).pay.toStatement),
      offers s i = some slot ∧
      q ∈ G.experiment.spends s ∧
      codeAuthorised G s q slot ∧
      V2Model.B3.publicPaymentOfValidated (G.experiment.offer s slot).pay
        (G.experiment.offer s slot).pay.toStatement hVal = pub
  p2Bound :
    mass G.experiment.law (fun s =>
      SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) ≤
      epsP2Coll24Real (external + reserveWork)

theorem ordered_utxo_and_vault_conservation_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G) {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork : ℕ}
    (rt : PoolCodeRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextCodeNK G spec events offers external reserveWork)
    {s : V2.Compose.Sample (SeedsNK n) h L}
    (hClean : ¬ G.experiment.missed s)
    (hNoP2 : ¬ SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) :
    ChronoLedgerSafeNK G.experiment spec (events s) (offers s) s := by
  have hHyp : LedgerHypothesesNK (events s) (G.experiment.derivedExtWNK s (offers s)) := by
    refine ⟨?_, ctx.nullifierInjective s, ctx.authenticAnchors s⟩
    intro i hi laneId pub hEv
    obtain ⟨slot, q, hVal, hOff, _, hAuth, hPubEq⟩ := ctx.terminalOfferMatch s i hi laneId pub hEv
    have hEx : ∃ w, G.experiment.extracted s slot w := rt.extract_of_codeAuthorised W hAuth hClean
    obtain ⟨sw, hSw, hSp⟩ := G.experiment.derivedExtWNK_valid hOff hVal hEx
    rw [hPubEq] at hSp
    exact ⟨sw, hSw, hSp.1⟩
  have hExact := utxo_conservation_exact_nk hHyp hNoP2
  have hNoUnearned := no_unearned_payout_nk hHyp hNoP2
  have hCust := (physicalCustody_code G W rt s).2.1
  rw [ctx.incomingEq s, ctx.outgoingEq s] at hCust
  have hScaled : (totalWithdrawn24 (events s) + totalFees24 (events s)) * spec.unitScale ≤
      totalDeposited24 (events s) * spec.unitScale :=
    Nat.mul_le_mul_right spec.unitScale hNoUnearned
  have hInitLeFinal : cash G.pool.vault (G.experiment.run s).initial ≤
      cash G.pool.vault (G.experiment.run s).final := by
    have h1 : cash G.pool.vault (G.experiment.run s).initial + totalDeposited24 (events s) * spec.unitScale ≤
        cash G.pool.vault (G.experiment.run s).final + totalDeposited24 (events s) * spec.unitScale :=
      le_trans hCust (Nat.add_le_add_left hScaled _)
    exact Nat.le_of_add_le_add_right h1
  exact ⟨hExact, hNoUnearned, hCust, Nat.le_trans hInitLeFinal (Nat.le_add_right _ _)⟩

/-- **Proved code-level staged soundness and chronological conservation (`by_stage_code`)**. -/
theorem by_stage_code {I V : Type} {h m n r L k Q : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G) {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (rt : PoolCodeRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextCodeNK G spec events offers external reserveWork) :
    mass G.experiment.law (codeStarkFailure G) ≤ (errorNK Q k L : ℝ) ∧
    mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤
      (errorNK Q k L : ℝ) + epsP2Coll24Real (external + reserveWork) := by
  have hStark := starkFailure_code_le G W fits rt
  have hMissed := missed_le_nk G fits
  have hChrono : mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤
      mass G.experiment.law G.experiment.missed +
        mass G.experiment.law (fun s => SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s))) := by
    have hSub : ∀ s, chronoFailureNK G.experiment spec events offers s →
        G.experiment.missed s ∨ SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s)) := by
      intro s hFail
      by_contra hNeither
      push Not at hNeither
      exact hFail (ordered_utxo_and_vault_conservation_code G W rt ctx hNeither.1 hNeither.2)
    refine le_trans (V2.SimSound.yes_pure_decide_le G.experiment.law _ _ hSub) ?_
    have hOr := V2.SimSound.yes_map_or_le G.experiment.law G.experiment.missed
      (fun s => SeqPoseidon2BreakNK (events s) (G.experiment.derivedExtWNK s (offers s)))
    refine (le_of_eq ?_).trans hOr
    congr 2; funext s; exact decide_eq_decide.mpr Iff.rfl
  exact ⟨hStark, hChrono.trans (add_le_add hMissed ctx.p2Bound)⟩

/-! ## 6. Explicit bridge to `V2Model.NK.Chrono.PoolRuntimeNK` -/

/-- Explicit bridge showing how every field of `PoolRuntimeNK G spec` (`sdk`, `genesis`,
`history`, and `authorisedOfSpend`) comes from `PoolCodeRuntimeNK G spec` (reusing the
unchanged PIN-7 Pool proofs) and `VerifierNK.verifier_pin8_accepts_implies_acceptsNK`
whenever the harness populates each offered slot's `(claims, order, counters)` canonically
on clean traces (plus a fallback predicate on hash-collision traces `G.experiment.missed s`). -/
theorem PoolCodeRuntimeNK.toPoolRuntimeNK {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} {spec : VaultCustodySpec G.pool.pid}
    (rt : PoolCodeRuntimeNK G spec) (W : WalletCodeNK G)
    (hOfferCanon : ∀ s i claims order stops,
      let a := G.experiment.offer s i
      V2Model.NK.Book.acceptsNK L (G.experiment.trace s) ⟨a.pay, a.env, a.proof, claims, order, stops⟩ →
      V2Model.NK.Book.acceptsNK L (G.experiment.trace s) a)
    (hOnMissed : ∀ s q, G.experiment.missed s → q ∈ G.experiment.spends s →
      ∃ i, G.experiment.authorised s q i) :
    PoolRuntimeNK G spec where
  sdk := rt.sdk
  genesis := rt.genesis
  history := rt.history
  authorisedOfSpend := fun s q hq => by
    by_cases hMiss : G.experiment.missed s
    · exact hOnMissed s q hMiss hq
    · obtain ⟨i, hCode⟩ := rt.codeAuthorised_of_spend s q hq
      obtain ⟨claims, order, stops, hAcc⟩ := rt.acceptsNK_of_codeAuthorised W hCode hMiss
      exact ⟨i, hq, hCode.2.1, hOfferCanon s i claims order stops hAcc⟩

#print axioms cross_crate_binding_24_pin8_pool_eq
#print axioms PoolCodeRuntimeNK.codeAuthorised_of_spend
#print axioms PoolCodeRuntimeNK.acceptsNK_of_codeAuthorised
#print axioms PoolCodeRuntimeNK.extract_of_codeAuthorised
#print axioms starkFailure_code_le
#print axioms markers_code
#print axioms physicalCustody_code
#print axioms by_stage_code
#print axioms PoolCodeRuntimeNK.toPoolRuntimeNK

end V2.NKRefine.PoolCode
