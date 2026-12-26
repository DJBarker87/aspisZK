import model.Bridge.NonVacuity

/-!
# Independent Referee Probes for the PIN-3 Relation Bridge (`docs/v2-128/BRIDGE.md`)

Checks every obligation of the PIN-3 relation bridge removing `Pin2ToPin3RelationBridge` from
`V2Model.secure`:
1. Exact 139-link PIN-3 AIR cell-by-cell against `FAERIE-V2.md` §§2–3 and `Pin3/Layout.lean`:
   - `probe_pin3_edges_133_to_138`: exact tags, kinds, levels, producer/consumer rows, slots,
     and column ranges for links `133..138`.
   - `probe_pin3_offsets_and_sentinels`: exact `recipientSaltOffset24` placement on producer
     slots of links `135` and `136` only, zero offset elsewhere, and row-`1019` inverse
     sentinels on lanes `14` and `15`.
   - `probe_pin3_active_rows_211`: exact active row count `211`, activation of rows
     `427, 444, 492, 1019`, and inactivity of row `1023`.
   - `probe_pin2_zero_row1019_fails_pin3`: zeroing `traceCellM w 1019 1` violates
     `Pin3TraceExtra`, confirming PIN-2 acceptance does not imply PIN-3 acceptance.
2. LogUp copy argument, degree bounds, and zero-delta soundness bound:
   - `probe_logup_degrees_and_zero_delta`: confirms `enabled.card ≤ 119`, `compare ≤ 2,856`,
     `guard * numerator ≤ 516`, `Individual` sumcheck degree `≤ 27`, and unchanged byte-log
     bound `Q * (factor * readLimit) + J Q`.
3. Extraction and `V2Model.secure` without `Pin2ToPin3RelationBridge`:
   - `probe_extractEntry_both_kinds_and_derived_salts`: confirms `Bridge.extractEntry` yields
     `ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)` with exact
     `kind` (both `.privateTransfer` and `.withdrawal`), capacity-derived salts, and
     `NonEmptySentinel` on input, change, and recipient commitments.
   - `probe_bridge_derived_spends_single_accepted`: on a `V2.Campaign.Pin3.batchOK` tape with
     `S.acceptedSpends x v = [i]`, `Bridge.derivedSpendsOfTape` appends the extracted PIN-3
     `SpendEntry` from `extractedWitnessOfTape`.
   - `probe_secure_no_bridge_marginal_privacy`: calls `V2Model.secure` without any
     `Pin2ToPin3RelationBridge` argument and confirms marginalising wallet keys preserves
     `Close` at `Joint.campaignBound n Q 0 0`.
   - `probe_secure_conditional_retained`: confirms `V2Model.secure_conditional` retains the
     earlier conditional `Pin2ToPin3RelationBridge` signature alongside `V2Model.secure`.
4. Non-vacuity scope:
   - `probe_fixture_partial_trace_only`: confirms `Bridge.fixtureRows` satisfies
     `Pin3TraceExtra` on `demoSpend0`'s actual salts and sentinels while leaving row `0`
     col `14` at `0 ≠ 0x41530001` (partial cell fixture, not a full 1,024-row Poseidon2 trace).
   - `probe_bridge_nonvacuous_zero_params`: checks the zero-parameter types of
     `V2Model.Bridge.nonvacuous_secure` and `V2Model.Bridge.failurePossible`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.BridgeReferee

open V2Model V2Model.Bridge V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK V2.ZK.P15 V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ProverRefine2 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Exact 139-Link PIN-3 AIR Check -/

theorem probe_pin3_edges_133_to_138 :
    Pin3.edges.length = 139 ∧
    Pin3.edge ⟨133, by decide⟩ = ⟨0, 0, ⟨427, 0, 14, 4⟩, ⟨492, 0, 10, 4⟩⟩ ∧
    Pin3.edge ⟨134, by decide⟩ = ⟨0, 0, ⟨427, 1, 18, 6⟩, ⟨508, 0, 0, 6⟩⟩ ∧
    Pin3.edge ⟨135, by decide⟩ = ⟨1, 0, ⟨492, 0, 10, 4⟩, ⟨444, 0, 10, 4⟩⟩ ∧
    Pin3.edge ⟨136, by decide⟩ = ⟨1, 0, ⟨508, 1, 0, 6⟩, ⟨460, 0, 0, 6⟩⟩ ∧
    Pin3.edge ⟨137, by decide⟩ = ⟨0, 0, ⟨43, 1, 9, 1⟩, ⟨1019, 0, 0, 1⟩⟩ ∧
    Pin3.edge ⟨138, by decide⟩ = ⟨0, 0, ⟨540, 0, 9, 1⟩, ⟨1019, 1, 2, 1⟩⟩ :=
  ⟨Pin3.length_edges, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem probe_pin3_offsets_and_sentinels (s : Statement) (z y x : State) :
    (∀ k : Fin 4,
      Pin3.offset ⟨135, by decide⟩ (Pin3.edge ⟨135, by decide⟩).src k.val =
        algebraMap M F (recipientSaltOffset24 ⟨k.val, by omega⟩) ∧
      Pin3.offset ⟨135, by decide⟩ (Pin3.edge ⟨135, by decide⟩).dst k.val = 0) ∧
    (∀ k : Fin 6,
      Pin3.offset ⟨136, by decide⟩ (Pin3.edge ⟨136, by decide⟩).src k.val =
        algebraMap M F (recipientSaltOffset24 ⟨4 + k.val, by omega⟩) ∧
      Pin3.offset ⟨136, by decide⟩ (Pin3.edge ⟨136, by decide⟩).dst k.val = 0) ∧
    (∀ k : ℕ,
      Pin3.offset ⟨133, by decide⟩ (Pin3.edge ⟨133, by decide⟩).src k = 0 ∧
      Pin3.offset ⟨134, by decide⟩ (Pin3.edge ⟨134, by decide⟩).src k = 0 ∧
      Pin3.offset ⟨137, by decide⟩ (Pin3.edge ⟨137, by decide⟩).src k = 0 ∧
      Pin3.offset ⟨138, by decide⟩ (Pin3.edge ⟨138, by decide⟩).src k = 0) ∧
    Pin3.payment s 1019 z y x 14 = z 0 * z 1 - 1 ∧
    Pin3.payment s 1019 z y x 15 = z 2 * z 3 - 1 ∧
    (∀ k : ℕ, k ≠ 14 → k ≠ 15 → Pin3.payment s 1019 z y x k = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h135 : Pin3.edge ⟨135, by decide⟩ = ⟨1, 0, ⟨492, 0, 10, 4⟩, ⟨444, 0, 10, 4⟩⟩ := rfl
    intro k
    rw [h135]
    fin_cases k <;> simp [Pin3.offset]
  · have h136 : Pin3.edge ⟨136, by decide⟩ = ⟨1, 0, ⟨508, 1, 0, 6⟩, ⟨460, 0, 0, 6⟩⟩ := rfl
    intro k
    rw [h136]
    fin_cases k <;> simp [Pin3.offset]
  · intro k
    simp [Pin3.offset]
  · simp [Pin3.payment, Pin3.sentinel]
  · simp [Pin3.payment, Pin3.sentinel]
  · intro k h14 h15
    simp [Pin3.payment, Pin3.sentinel, h14, h15]

theorem probe_pin3_active_rows_211 :
    ((List.range 1024).filter fun r => !Pin3.inactive (V2.ZK.Concrete.row r)).length = 211 ∧
    Pin3.inactive (V2.ZK.Concrete.row 427) = false ∧
    Pin3.inactive (V2.ZK.Concrete.row 444) = false ∧
    Pin3.inactive (V2.ZK.Concrete.row 492) = false ∧
    Pin3.inactive (V2.ZK.Concrete.row 1019) = false ∧
    Pin3.inactive (V2.ZK.Concrete.row 1023) = true := by
  decide

theorem probe_pin2_zero_row1019_fails_pin3 (s : Statement) (w : Witness M)
    (h0 : traceCellM w 1019 1 = 0) : ¬ Pin3TraceExtra s w := by
  intro hex
  have h1 := hex.row1019_inputSentinelInv
  rw [h0, mul_zero] at h1
  exact (by decide : (0 : M) ≠ 1) h1

/-! ## 2. LogUp Copy Argument, Degree Bounds, and Zero-Delta Soundness Bound -/

theorem probe_logup_degrees_and_zero_delta (s : Statement) (a : BaseTrace)
    (i : Link3) (x : F) (t : Trace F) (z : Challenges F) (θ : F) (y : Point) (μ η : F)
    (u : Exchange.User) (Q : ℕ) :
    (Pin3.links s a).enabled.card ≤ 119 ∧
    ((Pin3.links s a).compare i).natDegree ≤ 2856 ∧
    ((Pin3.links s a).guard x * (Pin3.links s a).numerator x).natDegree ≤ 516 ∧
    Individual (Pin3.summand s t z θ y μ η) ∧
    prob (event fun r => ¬ V2.Campaign.Pin3.covered u Q (byteRun u Q [] r)) ≤
      Q * (factor * readLimit) + J Q :=
  ⟨Pin3.enabledCount s a,
   Pin3.compareBound s a i,
   Pin3.numeratorBound (Pin3.links s a) x (Pin3.enabledCount s a),
   Pin3.individual s t z θ y μ η,
   V2.Campaign.Pin3.missing_le u Q⟩

/-! ## 3. Extraction and `V2Model.secure` Without `Pin2ToPin3RelationBridge` -/

theorem probe_extractEntry_both_kinds_and_derived_salts (a : Offer) (y : Witness M)
    (hv : validate a.pay = some a.pay.toStatement)
    (ha : Pin3AirRelation a.pay.toStatement v2Geometry y) :
    let e := Bridge.extractEntry a y
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) e.pub e.wit ∧
    e.pub.kind = (if a.pay.transfer then .privateTransfer else .withdrawal) ∧
    e.wit.changeSalt = v2FaerieSaltSpec.changeSalt e.wit.sk e.wit.salt ∧
    (a.pay.transfer = true → e.wit.recipientSalt = v2FaerieSaltSpec.recipientSalt e.wit.sk e.wit.salt) ∧
    NonEmptySentinel (inputCommitment24 modelPoseidon24Ops e.pub e.wit) ∧
    NonEmptySentinel (changeCommitment24 modelPoseidon24Ops e.pub e.wit) ∧
    (a.pay.transfer = true →
      NonEmptySentinel (recipientCommitment24 modelPoseidon24Ops e.pub e.wit)) := by
  intro e
  have hvalid := (Bridge.entry_valid hv ha).1
  have hkind : e.pub.kind = (if a.pay.transfer then .privateTransfer else .withdrawal) := by
    simp only [e, Bridge.extractEntry, dite_eq_left (And.intro hv ha),
      Bridge.publicPaymentOfValidated]
  have htr : a.pay.transfer = true → e.pub.kind = .privateTransfer := fun ht => by
    rw [hkind, ht]; rfl
  exact ⟨hvalid, hkind, hvalid.2.1, fun ht => hvalid.2.2.1 (htr ht),
    hvalid.2.2.2.1, hvalid.2.2.2.2.1, fun ht => hvalid.2.2.2.2.2 (htr ht)⟩

theorem probe_bridge_derived_spends_single_accepted {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Bridge.Setting schedule build) (x : Keys h) (sw : Tape n Q) (i : Fin k)
    (hok : V2.Campaign.Pin3.batchOK (build (publish schedule x)).family
      (build (publish schedule x)).client k sw)
    (hacc : S.acceptedSpends x (seen (build (publish schedule x)).family
      (build (publish schedule x)).client sw) = [i]) :
    let b := build (publish schedule x)
    let v := seen b.family b.client sw
    ∃ y,
      extractedWitnessOfTape schedule build S.honestData x sw i = some y ∧
      Pin3AirRelation (b.submit v i).pay.toStatement v2Geometry y ∧
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        (Bridge.extractEntry (b.submit v i) y).pub
        (Bridge.extractEntry (b.submit v i) y).wit ∧
      Bridge.derivedSpendsOfTape S x sw =
        S.priorSpends x v ++ [Bridge.extractEntry (b.submit v i) y] := by
  intro b v
  have hmem : i ∈ S.acceptedSpends x v := by rw [hacc]; exact List.mem_cons_self
  obtain ⟨y, hy, hair, hprof⟩ := Bridge.extracted_pin3_valid S x sw i hok
    (S.acceptedSpendsValid x v i hmem)
  refine ⟨y, hy, hair, hprof, ?_⟩
  unfold Bridge.derivedSpendsOfTape
  dsimp only
  rw [hacc]
  simp only [List.filterMap_cons, List.filterMap_nil, hy]
  rfl

theorem probe_secure_no_bridge_marginal_privacy {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Bridge.Setting schedule build)
    (W : WorkAccounting schedule build (Bridge.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    Close
      ((runningCampaign keyLaw schedule build S.honestData M.seedLaw).map Prod.snd)
      ((simCampaign keyLaw schedule build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) := by
  have hcl := (V2Model.secure S W keyLaw M C).2.2.1.1
  rw [privacyBoundOfFree_pin2_eq] at hcl
  exact Close.map hcl Prod.snd

theorem probe_secure_conditional_retained {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {spec : FaerieSaltSpec}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : V2Model.Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (W : WorkAccounting schedule build (V2Model.derivedLedgerOfTape S B) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    Close
      ((runningCampaign keyLaw schedule build S.honestData M.seedLaw).map Prod.snd)
      ((simCampaign keyLaw schedule build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) := by
  have hcl := (V2Model.secure_conditional S B W keyLaw M C).2.2.1.1
  rw [privacyBoundOfFree_pin2_eq] at hcl
  exact Close.map hcl Prod.snd

/-! ## 4. Non-Vacuity Scope Check -/

/-- `Bridge.fixtureRows` satisfies `Pin3TraceExtra` on `demoSpend0`'s actual salts and nonzero
sentinels, while leaving non-`Pin3TraceExtra` cells (such as row `0` col `14`, where the
owner-key Poseidon2 initial domain `0x41530001` sits in a full trace) at `0`. -/
theorem probe_fixture_partial_trace_only (s : Statement) :
    Pin3TraceExtra {s with transfer := true} Bridge.fixtureRows ∧
    traceCellM Bridge.fixtureRows 0 14 = 0 ∧
    traceCellM Bridge.fixtureRows 0 14 ≠ (0x41530001 : M) := by
  refine ⟨(Bridge.fixture_valid s).2, ?_, ?_⟩
  · simp [traceCellM, Bridge.fixtureRows, Bridge.extraRows]
  · simp only [traceCellM, Bridge.fixtureRows, Bridge.extraRows]
    decide

theorem probe_bridge_nonvacuous_zero_params :
    (∃ p : Keys 1 × CampaignOut Empty Bool, Bridge.badDupNoteEvent Bridge.history p) ∧
    (∀ x sw, Bridge.derivedLedgerOfTape Bridge.history x sw = demoPin3Ledger) ∧
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) demoPin3Ledger :=
  ⟨Bridge.failurePossible, Bridge.nonvacuous_secure.1, Bridge.nonvacuous_secure.2.1⟩

#print axioms probe_pin3_edges_133_to_138
#print axioms probe_pin3_offsets_and_sentinels
#print axioms probe_pin3_active_rows_211
#print axioms probe_pin2_zero_row1019_fails_pin3
#print axioms probe_logup_degrees_and_zero_delta
#print axioms probe_extractEntry_both_kinds_and_derived_salts
#print axioms probe_bridge_derived_spends_single_accepted
#print axioms probe_secure_no_bridge_marginal_privacy
#print axioms probe_secure_conditional_retained
#print axioms probe_fixture_partial_trace_only
#print axioms probe_bridge_nonvacuous_zero_params
end V2Model.BridgeReferee
