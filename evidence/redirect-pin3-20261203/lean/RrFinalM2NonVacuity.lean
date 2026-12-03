import RrFinalM2AllPay
import AspisPublicationLiteralParser
import R1SemanticPublicWireRoundTrip
import R1SelectedTranscriptParams

/-! Statement (4): No open premise: non-vacuity witness for the multi-payment table redirect-resistance
theorem (`RrFinalM2NonVacuity`):
- TWO DIFFERENT compiled relayer payments `p₀`, `p₁` (`hdiff : x₀ ≠ x₁`), with parsed semantic
  statements `s₀`, `s₁` under `realSourceParser`;
- a concrete adaptive campaign `twoPayNonReplayCampaign` in `InClass (mkBudget 1 1 2)` that:
  (a) performs 1 hash query (`.ask addr`),
  (b) observes BOTH honest payments `x₀` and `x₁` (notes `0` and `1`), and
  (c) submits a publication `redirectPub s₀ s₁ proofBytes usedKey` (with arbitrary `proofBytes`
      and `usedKey`) whose statement `redirectStmt s₀ s₁`:
      - has `tag = 2` (`redirectStmt_tag`),
      - is accepted by `realSourceParser` (`redirectStmt_parses`),
      - shares the nullifier `s₀.nullifier` with observed payment `p₀` (`redirectStmt_shares_nullifier`),
      - differs from BOTH `s₀` and `s₁` in `assetId`, hence is NOT in the honest book `{s₀, s₁}`
        (`redirectStmt_not_in_honestBook`),
  so that the redirect event `RedirectContract` is NOT excluded by form and fails only if the
  verifier rejects the submission;
- instantiated with `parse := ManySpend2.AspisPublication.fullParser` (the literal full parser)
  and empty initial wallet store (`nonces.length = 0`);
- showing that the hypotheses of `redirect_resistance_table_compiled` are inhabited and the
  redirect event is not excluded by form, yielding `≤ 4 / 2^101 + witness_term` (both `_of_dom`
  and canonical-carrier forms exported). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.RrFinalM2

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealDelivered AspisRR.RealDeliveredB
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealAssemble AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Concrete budget: 1 hash query, 1 submission, 2 observed honest payments. -/
def twoPayBudget : HonestCall.Budget :=
  ManySpend.RplBound.mkBudget 1 1 2

/-- Pick an `M31` asset id strictly distinct from both `a₀` and `a₁`. -/
def freshAssetId (a₀ a₁ : AspisR1.SemanticPublicWire.M31) : AspisR1.SemanticPublicWire.M31 :=
  if (0 : AspisR1.SemanticPublicWire.M31) ≠ a₀ ∧ (0 : AspisR1.SemanticPublicWire.M31) ≠ a₁ then 0
  else if (1 : AspisR1.SemanticPublicWire.M31) ≠ a₀ ∧ (1 : AspisR1.SemanticPublicWire.M31) ≠ a₁ then 1
  else 2

theorem freshAssetId_ne_left (a₀ a₁ : AspisR1.SemanticPublicWire.M31) :
    freshAssetId a₀ a₁ ≠ a₀ := by
  unfold freshAssetId
  split_ifs with h0 h1
  · exact h0.1
  · exact h1.1
  · intro h2
    have h01 : (0 : AspisR1.SemanticPublicWire.M31) ≠ 1 := by decide
    have h02 : (0 : AspisR1.SemanticPublicWire.M31) ≠ 2 := by decide
    have h12 : (1 : AspisR1.SemanticPublicWire.M31) ≠ 2 := by decide
    subst h2
    have ha1_0 : a₁ = 0 := by
      by_contra hne
      exact h0 ⟨h02, Ne.symm hne⟩
    subst ha1_0
    exact h1 ⟨h12, Ne.symm h01⟩

theorem freshAssetId_ne_right (a₀ a₁ : AspisR1.SemanticPublicWire.M31) :
    freshAssetId a₀ a₁ ≠ a₁ := by
  unfold freshAssetId
  split_ifs with h0 h1
  · exact h0.2
  · exact h1.2
  · intro h2
    have h01 : (0 : AspisR1.SemanticPublicWire.M31) ≠ 1 := by decide
    have h02 : (0 : AspisR1.SemanticPublicWire.M31) ≠ 2 := by decide
    have h12 : (1 : AspisR1.SemanticPublicWire.M31) ≠ 2 := by decide
    subst h2
    have ha0_0 : a₀ = 0 := by
      by_contra hne
      exact h0 ⟨Ne.symm hne, h02⟩
    subst ha0_0
    exact h1 ⟨Ne.symm h01, h12⟩

private def zeroDigest : AspisR1.SemanticPublicWire.Digest := fun _ => 0
private def zeroFrontier : AspisR1.SemanticPublicWire.Frontier := fun _ => zeroDigest
private def zeroBytes32 : AspisR1.SemanticPublicWire.Bytes32 := ⟨List.replicate 32 0, by decide⟩

/-- Canonical transfer wire sharing `s₀.nullifier` while differing from both `s₀` and `s₁`
in `assetId`. -/
def redirectWire (s₀ s₁ : AspisRREnv.RealStatementTy) : AspisR1.SemanticPublicWire.Wire :=
  .transfer
    ⟨zeroDigest, s₀.nullifier, freshAssetId s₀.assetId s₁.assetId, zeroDigest,
     ⟨0, by decide⟩, zeroFrontier, zeroDigest, zeroFrontier,
     zeroBytes32, zeroBytes32, none,
     ⟨0, by decide⟩, fun _ => 0, fun _ => 0, ⟨0, by decide⟩⟩
    zeroDigest

theorem redirectWire_canonical (s₀ s₁ : AspisRREnv.RealStatementTy) :
    AspisR1.PublicOptionShape.canonical
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) :=
  ⟨rfl, rfl, rfl,
   ⟨rfl, rfl, fun _ h => nomatch h⟩,
   ⟨by change 0 < 2^30; decide, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩⟩

/-- Concrete tag-2 public statement accepted by `realSourceParser` that shares `s₀.nullifier`
with observed payment `p₀` while differing from both `s₀` and `s₁` in `assetId`. -/
def redirectStmt (s₀ s₁ : AspisRREnv.RealStatementTy) : AspisRR.Public :=
  AspisR1.SelectedTranscriptParams.publicStatement
    (AspisR1.SemanticPublicWire.encode (redirectWire s₀ s₁))
    (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁))
    (AspisR1.SemanticPublicWireRoundTrip.parsePublic_encode
      (redirectWire s₀ s₁) (redirectWire_canonical s₀ s₁))

theorem redirectStmt_tag (s₀ s₁ : AspisRREnv.RealStatementTy) :
    (redirectStmt s₀ s₁).tag = 2 := rfl

theorem redirectStmt_parses (s₀ s₁ : AspisRREnv.RealStatementTy) :
    realSourceParser.parse (redirectStmt s₀ s₁) =
      some (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) :=
  (AspisRREnv.realSourceParser_parses_source_public _ _ _).2.1

theorem redirectStmt_shares_nullifier (s₀ s₁ : AspisRREnv.RealStatementTy) :
    AspisRR.RealStatement.shares realSourceParser
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) s₀ :=
  ⟨s₀.nullifier, List.mem_singleton_self _, List.mem_singleton_self _⟩

theorem redirectStmt_not_in_honestBook (s₀ s₁ : AspisRREnv.RealStatementTy) :
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₁ := by
  refine ⟨fun h => freshAssetId_ne_left s₀.assetId s₁.assetId ?_,
          fun h => freshAssetId_ne_right s₀.assetId s₁.assetId ?_⟩
  · exact congrArg (fun y => y.assetId) h
  · exact congrArg (fun y => y.assetId) h

/-- Concrete non-replay tag-2 submission publication targeting `redirectStmt s₀ s₁` with
arbitrary `proofBytes` and `usedKey`. -/
def nonReplayPub (s₀ s₁ : AspisRREnv.RealStatementTy) (proofBytes : Bytes) (usedKey : State) : RplWire :=
  ⟨redirectStmt s₀ s₁, proofBytes, usedKey⟩

theorem nonReplayPub_redirect_form (s₀ s₁ : AspisRREnv.RealStatementTy)
    (proofBytes : Bytes) (usedKey : State) :
    (nonReplayPub s₀ s₁ proofBytes usedKey).statement.tag = 2 ∧
    realSourceParser.parse (nonReplayPub s₀ s₁ proofBytes usedKey).statement =
      some (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) ∧
    AspisRR.RealStatement.shares realSourceParser
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₁ :=
  ⟨redirectStmt_tag s₀ s₁, redirectStmt_parses s₀ s₁, redirectStmt_shares_nullifier s₀ s₁,
   (redirectStmt_not_in_honestBook s₀ s₁).1, (redirectStmt_not_in_honestBook s₀ s₁).2⟩

/-- Concrete adaptive campaign observing BOTH payments `x₀` and `x₁` (notes `0` and `1`)
and submitting `nonReplayPub s₀ s₁ proofBytes usedKey` (tag 2, parses under `realSourceParser`,
shares `s₀.nullifier`, and is distinct from both `s₀` and `s₁`). -/
def twoPayNonReplayCampaign (addr : Bytes) (x₀ x₁ : AspisRR.Public)
    (s₀ s₁ : AspisRREnv.RealStatementTy) (proofBytes : Bytes) (usedKey : State) :
    Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit :=
  .ask addr (fun _ =>
    .call ⟨0, x₀⟩ true (fun _ =>
      .call ⟨1, x₁⟩ true (fun _ =>
        .submit (.done (nonReplayPub s₀ s₁ proofBytes usedKey)) (fun verdict => .stop verdict))))

theorem twoPayNonReplayCampaign_inClass (addr : Bytes) (x₀ x₁ : AspisRR.Public)
    (s₀ s₁ : AspisRREnv.RealStatementTy) (proofBytes : Bytes) (usedKey : State) :
    InClass twoPayBudget (twoPayNonReplayCampaign addr x₀ x₁ s₀ s₁ proofBytes usedKey) := by
  intro _ _ _
  exact ⟨0, 0, Nat.zero_le _, trivial, fun _ => trivial⟩

/-- Two-row schedule `[p₀, p₁]` has pairwise distinct public inputs whenever `x₀ ≠ x₁`. -/
theorem twoSchedule_distinct (p₀ p₁ : CompiledPayment)
    (hdiff : (compiledRow p₀).publicInput ≠ (compiledRow p₁).publicInput) :
    Function.Injective (fun i : Fin ([p₀, p₁].length) => (compiledRows [p₀, p₁] i).publicInput) := by
  intro i j hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hiv2 : iv = 0 ∨ iv = 1 := by simp at hiv; omega
  have hjv2 : jv = 0 ∨ jv = 1 := by simp at hjv; omega
  rcases hiv2 with rfl | rfl <;> rcases hjv2 with rfl | rfl
  · rfl
  · exact False.elim (hdiff hij)
  · exact False.elim (hdiff hij.symm)
  · rfl

/-- Note-to-row entry map sending note `0` to row `0` and all other notes (including `1`) to row `1`. -/
def twoEntry : Nat → Fin 2
  | 0 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

/-- Empty wallet store (`nonces.length = 0`) with given history. -/
def emptyWallet (hist : AspisRR.History) : WalletStore := ⟨[], hist⟩

theorem emptyWallet_len_le (hist : AspisRR.History) :
    (emptyWallet hist).nonces.length + (emptyWallet hist).nonces.length ≤ 2^32 := by
  change 0 + 0 ≤ 2^32
  omega

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Statement (4) at any finite carrier `dom ⊇ rrTableCarrier ...`:
non-vacuity witness at TWO DIFFERENT compiled relayer payments `[p₀, p₁]`,
observing both and submitting a tag-2 parsed statement that shares `s₀.nullifier` while
differing from both `s₀` and `s₁` in `assetId`, with `parse := ManySpend2.AspisPublication.fullParser`.
Shows the hypotheses are inhabited and `RedirectContract` is not excluded by form. -/
theorem redirect_resistance_table_nonvacuity_of_dom
    (p₀ p₁ : CompiledPayment)
    (s₀ s₁ : AspisRREnv.RealStatementTy)
    (_hparse₀ : realSourceParser.parse (compiledRow p₀).publicInput = some s₀)
    (_hparse₁ : realSourceParser.parse (compiledRow p₁).publicInput = some s₁)
    (hdiff : (compiledRow p₀).publicInput ≠ (compiledRow p₁).publicInput)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (ret₀ : I3.CompileReturn32 p₀.payment p₀.compiled)
    (ret₁ : I3.CompileReturn32 p₁.payment p₁.compiled)
    (wt₀ : ∀ material key, p₀.effects.allocateWeights material key = true)
    (wt₁ : ∀ material key, p₁.effects.allocateWeights material key = true)
    (et₀ : ∀ query, p₀.effects.allocateEvaluation query = true)
    (et₁ : ∀ query, p₁.effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu₀ : p₀.effects.mu = mu) (hmu₁ : p₁.effects.mu = mu)
    (hnu₀ : p₀.effects.nu = nu) (hnu₁ : p₁.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (hist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (pad : Input) (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows [p₀, p₁])))
    (addr : Bytes) (proofBytes : Bytes) (usedKey : State)
    (dom : Finset Bytes)
    (hdom : rrTableCarrier (compiledRows [p₀, p₁]) ⟨0, Nat.zero_lt_two⟩ twoEntry
      (finite_compiled_schedule_side [p₀, p₁] ⟨0, Nat.zero_lt_two⟩ twoEntry
        (twoSchedule_distinct p₀ p₁ hdiff)
        platform range reserve mapRow optionEq andT andW trailing
        (fin2_cases ret₀ ret₁) (fin2_cases wt₀ wt₁) (fin2_cases et₀ et₁)
        mu nu (fin2_cases hmu₀ hmu₁) (fin2_cases hnu₀ hnu₁)
        walletKeys 0 (le_refl 0))
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
      D ManySpend2.AspisPublication.fullParser pad rest twoPayBudget
      (twoPayNonReplayCampaign addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
        s₀ s₁ proofBytes usedKey) ⊆ dom) :
    let schedule : List CompiledPayment := [p₀, p₁]
    let rows := compiledRows schedule
    let C := twoPayNonReplayCampaign addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
      s₀ s₁ proofBytes usedKey
    let side := finite_compiled_schedule_side schedule ⟨0, Nat.zero_lt_two⟩ twoEntry
      (twoSchedule_distinct p₀ p₁ hdiff)
      platform range reserve mapRow optionEq andT andW trailing
      (fin2_cases ret₀ ret₁) (fin2_cases wt₀ wt₁) (fin2_cases et₀ et₁)
      mu nu (fin2_cases hmu₀ hmu₁) (fin2_cases hnu₀ hnu₁)
      walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
    let RPL := MultiRpl.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D ManySpend2.AspisPublication.fullParser
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      (4 : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C
            (extPub (ManySpend.RplPrem.toInput ManySpend2.AspisPublication.fullParser) D c))) := by
  have h := redirect_resistance_table_compiled_of_dom [p₀, p₁] ⟨0, Nat.zero_lt_two⟩ twoEntry
    (twoSchedule_distinct p₀ p₁ hdiff)
    platform range reserve mapRow optionEq andT andW trailing
    (fin2_cases ret₀ ret₁) (fin2_cases wt₀ wt₁) (fin2_cases et₀ et₁)
    mu nu (fin2_cases hmu₀ hmu₁) (fin2_cases hnu₀ hnu₁)
    walletKeys (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
    D ManySpend2.AspisPublication.fullParser pad x0 rest twoPayBudget dom
    (twoPayNonReplayCampaign addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
      s₀ s₁ proofBytes usedKey)
    (by decide) (by decide) (by decide) (by decide) (by change 2 ≤ 2^20; decide)
    (emptyWallet_len_le hist)
    (twoPayNonReplayCampaign_inClass addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
      s₀ s₁ proofBytes usedKey)
    hdom
  have h4 : ((twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls : Nat) : ℚ) = (4 : ℚ) := by
    norm_num [twoPayBudget, ManySpend.RplBound.mkBudget]
  simpa only [h4] using h

/-- Statement (4) at the canonical union carrier `dom := rrTableCarrier ...`. -/
theorem redirect_resistance_table_nonvacuity
    (p₀ p₁ : CompiledPayment)
    (s₀ s₁ : AspisRREnv.RealStatementTy)
    (hparse₀ : realSourceParser.parse (compiledRow p₀).publicInput = some s₀)
    (hparse₁ : realSourceParser.parse (compiledRow p₁).publicInput = some s₁)
    (hdiff : (compiledRow p₀).publicInput ≠ (compiledRow p₁).publicInput)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (ret₀ : I3.CompileReturn32 p₀.payment p₀.compiled)
    (ret₁ : I3.CompileReturn32 p₁.payment p₁.compiled)
    (wt₀ : ∀ material key, p₀.effects.allocateWeights material key = true)
    (wt₁ : ∀ material key, p₁.effects.allocateWeights material key = true)
    (et₀ : ∀ query, p₀.effects.allocateEvaluation query = true)
    (et₁ : ∀ query, p₁.effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu₀ : p₀.effects.mu = mu) (hmu₁ : p₁.effects.mu = mu)
    (hnu₀ : p₀.effects.nu = nu) (hnu₁ : p₁.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (hist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (pad : Input) (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows [p₀, p₁])))
    (addr : Bytes) (proofBytes : Bytes) (usedKey : State) :
    let schedule : List CompiledPayment := [p₀, p₁]
    let rows := compiledRows schedule
    let C := twoPayNonReplayCampaign addr (compiledRow p₀).publicInput (compiledRow p₁).publicInput
      s₀ s₁ proofBytes usedKey
    let side := finite_compiled_schedule_side schedule ⟨0, Nat.zero_lt_two⟩ twoEntry
      (twoSchedule_distinct p₀ p₁ hdiff)
      platform range reserve mapRow optionEq andT andW trailing
      (fin2_cases ret₀ ret₁) (fin2_cases wt₀ wt₁) (fin2_cases et₀ et₁)
      mu nu (fin2_cases hmu₀ hmu₁) (fin2_cases hnu₀ hnu₁)
      walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
    let RPL := MultiRpl.provider rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D ManySpend2.AspisPublication.fullParser
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let dom := rrTableCarrier rows ⟨0, Nat.zero_lt_two⟩ twoEntry side
      (emptyWallet hist) (emptyWallet hist) cost charges serialize exposed
      D ManySpend2.AspisPublication.fullParser pad rest twoPayBudget C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      (4 : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C
            (extPub (ManySpend.RplPrem.toInput ManySpend2.AspisPublication.fullParser) D c))) :=
  redirect_resistance_table_nonvacuity_of_dom p₀ p₁ s₀ s₁ hparse₀ hparse₁ hdiff
    platform range reserve mapRow optionEq andT andW trailing
    ret₀ ret₁ wt₀ wt₁ et₀ et₁ mu nu hmu₀ hmu₁ hnu₀ hnu₁ walletKeys
    hist cost charges serialize exposed D pad x0 rest addr proofBytes usedKey _ Finset.Subset.rfl

end ManySpend.RrFinalM2
end

#print axioms ManySpend.RrFinalM2.nonReplayPub_redirect_form
#print axioms ManySpend.RrFinalM2.twoPayNonReplayCampaign_inClass
#print axioms ManySpend.RrFinalM2.redirect_resistance_table_nonvacuity_of_dom
#print axioms ManySpend.RrFinalM2.redirect_resistance_table_nonvacuity
