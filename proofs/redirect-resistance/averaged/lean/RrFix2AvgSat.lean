import RrFixAvgPublic
import RrFinalM2NonVacuity
import MfFixTwoRows
import SatCall

/-! Concrete two-payment satisfier for the repaired averaged redirect-resistance corollary
`ManySpend.RrFix.redirect_resistance_table_compiled_averaged_public` at the frozen pin (`pin3`).

Instantiates `redirect_resistance_table_compiled_averaged_public` at:
- two concrete compiled relayer payments with fee 1 from `ManySpend.MfFix` (`MfFixTwoRows.lean`):
  a withdrawal (`concreteWithdrawal`) and a private transfer (`concreteTransfer`), built on
  `concreteBaseEffects` (`SatCall` + `SatAllocation` + `SatWallet` + `concreteEarlyGuard`,
  `concreteTraceGuard`, `concreteGuard4`);
- a uniform 2-point law `twoTableLaw : HonestCall.Law Bool` drawing between TWO DIFFERENT tables:
  `false ↦ [withdrawal]` and `true ↦ [withdrawal, transfer]`, with proved distinct public data
  (`twoTableSched_publicSchedule_ne`, `twoTableSched_pd_ne`) and proved distinct payment public inputs
  (`concreteWithdrawal_pub_ne_transfer`);
- a concrete adaptive campaign `avgNonReplayCampaign` depending ONLY on `xs : List TypedPublic`
  (and fixed pre-draw `addr`, `proofBytes`, `usedKey`) that observes the schedule's payments and
  submits a tag-2 statement (`ManySpend.RrFinalM2.nonReplayPub`) that parses under `realSourceParser`,
  shares the nullifier of the observed payment's parsed statement, and differs from every honest
  statement (`avgNonReplayCampaign_redirect_form_false`, `avgNonReplayCampaign_redirect_form_true`);
- `parse := ManySpend2.AspisPublication.fullParser`, empty initial wallet stores
  (`emptyWallet PTOP.Satisfier.Payment.initialHistory`), and `walletKeys := PTOP.Satisfier.wallet_product`.

Every hypothesis is discharged except the five named Rust-stdlib/fee library rows
(`std : StdRows3`, `andT : I1.StdFeeAndThenTransfer22`, `andW : I1.StdFeeAndThenWithdrawal22`,
`reserve : I2.StdVecReserveContents`, `trailing : I3.StdU16TrailingZerosAdopted16Nov`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.RrFix2

open PTOP.R2L PTOP.R2L.Inhab3 PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.MsFinal2 ManySpend.MfFix
open ManySpend.RrFinalM2 ManySpend.RrFix
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealAssemble AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.TableEnv AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Concrete `Compile.SourceEffects` assembled from `SatCall`, `SatAllocation`, `SatWallet`,
and the concrete public guards of `MfFixTwoRows`. -/
def concreteBaseEffects : Compile.SourceEffects where
  allocateWeights := PTOP.Satisfier.allocateWeights
  allocateEvaluation := PTOP.Satisfier.allocateEvaluation
  data := PTOP.Satisfier.Payment.data
  history := PTOP.Satisfier.Payment.initialHistory
  earlyGuard := concreteEarlyGuard
  traceGuard := concreteTraceGuard
  guard4 := concreteGuard4
  store := PTOP.Satisfier.Payment.initialStore
  mu := PTOP.Satisfier.walletMu
  nu := PTOP.Satisfier.walletNu

/-- Concrete compiled relayer withdrawal with fee 1 (`exhibitedWithdrawalG` at `concreteBaseEffects`). -/
def concreteWithdrawal (std : StdRows3) (andW : I1.StdFeeAndThenWithdrawal22) : CompiledPayment :=
  exhibitedWithdrawalG std andW concreteBaseEffects

/-- Concrete compiled relayer private transfer with fee 1 (`exhibitedTransferG` at `concreteBaseEffects`). -/
def concreteTransfer (std : StdRows3) (andT : I1.StdFeeAndThenTransfer22) : CompiledPayment :=
  exhibitedTransferG std andT concreteBaseEffects

theorem concreteWithdrawal_pub_ne_transfer (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    (compiledRow (concreteWithdrawal std andW)).publicInput ≠
      (compiledRow (concreteTransfer std andT)).publicInput :=
  exhibitedWithdrawalG_pub_ne_transferG std andT andW concreteBaseEffects concreteBaseEffects

/-- Two-element index type (no custom `DecidableEq` instance, matching `RrFixAvgPublic`'s
abstract `{I : Type}` classical decidability). -/
inductive TwoTableIdx : Type
  | onePay
  | twoPay

/-- Uniform 2-point law on `TwoTableIdx` (`1/2` on `onePay`, `1/2` on `twoPay`). -/
def twoTableLaw : HonestCall.Law TwoTableIdx where
  weights := [(TwoTableIdx.onePay, (1 : ℚ) / 2), (TwoTableIdx.twoPay, (1 : ℚ) / 2)]
  nonnegative := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · norm_num
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · norm_num
      · cases hp''
  normalized := by norm_num

/-- Two DIFFERENT compiled-payment schedules made of the two concrete fee-1 payments:
`onePay ↦ [withdrawal]` (1 row) and `twoPay ↦ [withdrawal, transfer]` (2 rows). -/
def twoTableSched (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    TwoTableIdx → List CompiledPayment
  | .onePay => [concreteWithdrawal std andW]
  | .twoPay => [concreteWithdrawal std andW, concreteTransfer std andT]

theorem twoTableSched_nonempty (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ b : TwoTableIdx, 0 < (twoTableSched std andT andW b).length
  | .onePay => by simp [twoTableSched]
  | .twoPay => by simp [twoTableSched]

/-- The public schedules (`List TypedPublic`) of the two drawn tables are proved DIFFERENT. -/
theorem twoTableSched_publicSchedule_ne (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    publicSchedule (twoTableSched std andT andW .onePay) ≠
      publicSchedule (twoTableSched std andT andW .twoPay) := by
  intro h
  have hlen := congrArg List.length h
  simp [publicSchedule, twoTableSched] at hlen

/-- The `NonemptyPublicSchedule` public data of the two drawn tables are proved DIFFERENT. -/
theorem twoTableSched_pd_ne (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) .onePay ≠
      pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) .twoPay := by
  intro h
  exact twoTableSched_publicSchedule_ne std andT andW (congrArg Subtype.val h)

private def zeroDigest : AspisR1.SemanticPublicWire.Digest := fun _ => 0
private def zeroFrontier : AspisR1.SemanticPublicWire.Frontier := fun _ => zeroDigest
private def zeroBytes32 : AspisR1.SemanticPublicWire.Bytes32 := ⟨List.replicate 32 0, by decide⟩

private def defaultStmt : AspisRREnv.RealStatementTy :=
  AspisR1.SemanticPublicWire.toPublic
    (.transfer
      ⟨zeroDigest, zeroDigest, 0, zeroDigest,
       ⟨0, by decide⟩, zeroFrontier, zeroDigest, zeroFrontier,
       zeroBytes32, zeroBytes32, none,
       ⟨0, by decide⟩, fun _ => 0, fun _ => 0, ⟨0, by decide⟩⟩
      zeroDigest)

/-- Publicly computable parsed statement of a `TypedPublic` under `realSourceParser`
(returning the exact parsed `RealStatementTy` whenever `realSourceParser.parse` succeeds). -/
def stmtOfPub (pub : TypedPublic) : AspisRREnv.RealStatementTy :=
  (realSourceParser.parse (Compile.sourcePublic pub)).getD defaultStmt

theorem stmtOfPub_eq_of_parse (pub : TypedPublic) (s : AspisRREnv.RealStatementTy)
    (h : realSourceParser.parse (Compile.sourcePublic pub) = some s) :
    stmtOfPub pub = s := by
  simp [stmtOfPub, h]

/-- Concrete adaptive campaign depending ONLY on `xs : List TypedPublic` (plus fixed pre-draw
`addr`, `proofBytes`, `usedKey`):
- on `[pub₀]`: performs 1 hash query, observes payment `0` (`Compile.sourcePublic pub₀`), and
  submits `nonReplayPub (stmtOfPub pub₀) (stmtOfPub pub₀) proofBytes usedKey`;
- on `[pub₀, pub₁]`: performs 1 hash query, observes payments `0` and `1`, and submits
  `nonReplayPub (stmtOfPub pub₀) (stmtOfPub pub₁) proofBytes usedKey`;
- on any other schedule: stops. -/
def avgNonReplayCampaign (addr : Bytes) (proofBytes : Bytes) (usedKey : State) :
    List TypedPublic →
      Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit
  | [pub₀] =>
      .ask addr (fun _ =>
        .call ⟨0, Compile.sourcePublic pub₀⟩ true (fun _ =>
          .submit (.done (nonReplayPub (stmtOfPub pub₀) (stmtOfPub pub₀) proofBytes usedKey))
            (fun verdict => .stop verdict)))
  | [pub₀, pub₁] =>
      twoPayNonReplayCampaign addr (Compile.sourcePublic pub₀) (Compile.sourcePublic pub₁)
        (stmtOfPub pub₀) (stmtOfPub pub₁) proofBytes usedKey
  | _ => .stop false

theorem avgNonReplayCampaign_inClass (addr : Bytes) (proofBytes : Bytes) (usedKey : State)
    (xs : List TypedPublic) :
    InClass twoPayBudget (avgNonReplayCampaign addr proofBytes usedKey xs) := by
  cases xs with
  | nil => trivial
  | cons pub₀ rest =>
    cases rest with
    | nil =>
      intro _ _
      exact ⟨0, 0, Nat.zero_le _, trivial, fun _ => trivial⟩
    | cons pub₁ rest' =>
      cases rest' with
      | nil =>
        exact twoPayNonReplayCampaign_inClass addr (Compile.sourcePublic pub₀)
          (Compile.sourcePublic pub₁) (stmtOfPub pub₀) (stmtOfPub pub₁) proofBytes usedKey
      | cons _ _ => trivial

/-- On the 1-row table `[withdrawal]`, the submitted publication has `tag = 2`, parses under
`realSourceParser`, shares the nullifier of `stmtOfPub pubW`, and differs from `stmtOfPub pubW`. -/
theorem avgNonReplayCampaign_redirect_form_false (std : StdRows3)
    (andW : I1.StdFeeAndThenWithdrawal22) (proofBytes : Bytes) (usedKey : State) :
    let pubW := I3.publicOf32 (concreteWithdrawal std andW).payment (concreteWithdrawal std andW).compiled
    let s₀ := stmtOfPub pubW
    let pub := nonReplayPub s₀ s₀ proofBytes usedKey
    pub.statement.tag = 2 ∧
    realSourceParser.parse pub.statement =
      some (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₀)) ∧
    AspisRR.RealStatement.shares realSourceParser
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₀)) s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₀) ≠ s₀ := by
  intro pubW s₀ pub
  have h := nonReplayPub_redirect_form s₀ s₀ proofBytes usedKey
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- On the 2-row table `[withdrawal, transfer]`, the submitted publication has `tag = 2`, parses
under `realSourceParser`, shares the nullifier of `stmtOfPub pubW`, and differs from BOTH
`stmtOfPub pubW` and `stmtOfPub pubT`. -/
theorem avgNonReplayCampaign_redirect_form_true (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (proofBytes : Bytes) (usedKey : State) :
    let pubW := I3.publicOf32 (concreteWithdrawal std andW).payment (concreteWithdrawal std andW).compiled
    let pubT := I3.publicOf32 (concreteTransfer std andT).payment (concreteTransfer std andT).compiled
    let s₀ := stmtOfPub pubW
    let s₁ := stmtOfPub pubT
    let pub := nonReplayPub s₀ s₁ proofBytes usedKey
    pub.statement.tag = 2 ∧
    realSourceParser.parse pub.statement =
      some (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) ∧
    AspisRR.RealStatement.shares realSourceParser
      (AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁)) s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₀ ∧
    AspisR1.SemanticPublicWire.toPublic (redirectWire s₀ s₁) ≠ s₁ :=
  nonReplayPub_redirect_form _ _ proofBytes usedKey

private theorem twoTableSched_hm (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, (twoTableSched std andT andW i).length ≤ 2^20 := by
  intro i _
  cases i <;> simp [twoTableSched]

private theorem twoTableSched_distinct (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (twoTableSched std andT andW i) j).publicInput) := by
  intro i _
  cases i with
  | onePay =>
      intro a b _
      rcases a with ⟨av, hav⟩
      rcases b with ⟨bv, hbv⟩
      change av < 1 at hav
      change bv < 1 at hbv
      exact Fin.ext ((Nat.lt_one_iff.mp hav).trans (Nat.lt_one_iff.mp hbv).symm)
  | twoPay =>
      exact twoSchedule_distinct (concreteWithdrawal std andW) (concreteTransfer std andT)
        (concreteWithdrawal_pub_ne_transfer std andT andW)

private theorem twoTableSched_returned (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ j : Fin (twoTableSched std andT andW i).length,
      I3.CompileReturn32 (twoTableSched std andT andW i)[j].payment
        (twoTableSched std andT andW i)[j].compiled := by
  intro i _ j
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      exact exhibitedWithdrawalG_returned std andW concreteBaseEffects
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl
      · exact exhibitedWithdrawalG_returned std andW concreteBaseEffects
      · exact exhibitedTransferG_returned std andT concreteBaseEffects

private theorem twoTableSched_wt (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ (j : Fin (twoTableSched std andT andW i).length) material key,
      (twoTableSched std andT andW i)[j].effects.allocateWeights material key = true := by
  intro i _ j material key
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      exact PTOP.Satisfier.weights_total material key
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl
      · exact PTOP.Satisfier.weights_total material key
      · exact PTOP.Satisfier.weights_total material key

private theorem twoTableSched_et (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ (j : Fin (twoTableSched std andT andW i).length) query,
      (twoTableSched std andT andW i)[j].effects.allocateEvaluation query = true := by
  intro i _ j query
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      exact PTOP.Satisfier.evaluation_total query
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl
      · exact PTOP.Satisfier.evaluation_total query
      · exact PTOP.Satisfier.evaluation_total query

private theorem twoTableSched_mu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ j : Fin (twoTableSched std andT andW i).length,
      (twoTableSched std andT andW i)[j].effects.mu = PTOP.Satisfier.walletMu := by
  intro i _ j
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      rfl
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl <;> rfl

private theorem twoTableSched_nu (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ j : Fin (twoTableSched std andT andW i).length,
      (twoTableSched std andT andW i)[j].effects.nu = PTOP.Satisfier.walletNu := by
  intro i _ j
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      rfl
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl <;> rfl

private theorem twoTableSched_guards (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ j : Fin (twoTableSched std andT andW i).length,
      (twoTableSched std andT andW i)[j].effects.earlyGuard = concreteEarlyGuard ∧
      (twoTableSched std andT andW i)[j].effects.traceGuard = concreteTraceGuard ∧
      (twoTableSched std andT andW i)[j].effects.guard4 = concreteGuard4 := by
  intro i _ j
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      exact ⟨rfl, rfl, rfl⟩
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem twoTableSched_ready (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) :
    ∀ i ∈ twoTableLaw.weights.map Prod.fst, ∀ (j : Fin (twoTableSched std andT andW i).length) (t : Nat),
      ((twoTableSched std andT andW i)[j].effects.data t).available = (fun _ _ => true) t := by
  intro i _ j t
  cases i with
  | onePay =>
      rcases j with ⟨jv, hjv⟩
      have h0 : jv = 0 := by simp [twoTableSched] at hjv; omega
      subst h0
      rfl
  | twoPay =>
      rcases j with ⟨jv, hjv⟩
      have h2 : jv = 0 ∨ jv = 1 := by simp [twoTableSched] at hjv; omega
      rcases h2 with rfl | rfl <;> rfl

theorem twoPayBudget_num :
    ((twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls : Nat) : ℚ) = (4 : ℚ) := by
  norm_num [twoPayBudget, ManySpend.RplBound.mkBudget]

private theorem twoPayBudget_pos :
    1 ≤ twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls := by decide
private theorem twoPayBudget_w : twoPayBudget.work ≤ 2^100 := by decide
private theorem twoPayBudget_s : twoPayBudget.submissions ≤ 2^100 := by decide
private theorem twoPayBudget_c : twoPayBudget.calls ≤ 2^20 := by decide

attribute [local irreducible] concreteWithdrawal concreteTransfer twoTableSched

/-- Concrete two-payment satisfier of `redirect_resistance_table_compiled_averaged_public_of_dom`
at the frozen pin (`pin3`) for any finite carrier `dom` containing the union carrier. -/
theorem redirect_resistance_averaged_public_concrete_two_payments_of_dom
    (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (reserve : I2.StdVecReserveContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (pad : Input) (x0 : AspisRR.Public)
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 xs))
    (addr : Bytes) (proofBytes : Bytes) (usedKey : State)
    (dom : Finset Bytes)
    (hdom : tableUnionCarrier (twoTableLaw.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ twoTableLaw.weights.map Prod.fst then
        let pd := pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i'
        let side' := compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
          (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
          std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
          andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          PTOP.Satisfier.wallet_product i'
          (twoTableSched_distinct std andT andW i' hi') (twoTableSched_returned std andT andW i' hi')
          (twoTableSched_wt std andT andW i' hi') (twoTableSched_et std andT andW i' hi')
          (twoTableSched_mu std andT andW i' hi') (twoTableSched_nu std andT andW i' hi')
          (twoTableSched_guards std andT andW i' hi') (twoTableSched_ready std andT andW i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed D ManySpend2.AspisPublication.fullParser pad
          (rest (pd i').1) twoPayBudget (avgNonReplayCampaign addr proofBytes usedKey (pd i').1)
      else ∅) ⊆ dom) :
    let A : ∀ (p : NonemptyPublicSchedule) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)) :=
      fun p c =>
        if h : ∃ j : TwoTableIdx, j ∈ twoTableLaw.weights.map Prod.fst ∧
            pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j = p then
          let j := h.choose
          let hj : j ∈ twoTableLaw.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => (fun _ _ => true))
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
                (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
                (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) j)
              (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1.length
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).2)
              (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1.length
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).2)
              (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
                (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
                std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
                andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
                PTOP.Satisfier.wallet_product j
                (twoTableSched_distinct std andT andW j hj) (twoTableSched_returned std andT andW j hj)
                (twoTableSched_wt std andT andW j hj) (twoTableSched_et std andT andW j hj)
                (twoTableSched_mu std andT andW j hj) (twoTableSched_nu std andT andW j hj)
                (twoTableSched_guards std andT andW j hj) (twoTableSched_ready std andT andW j hj))
              (emptyWallet PTOP.Satisfier.Payment.initialHistory)
              (emptyWallet PTOP.Satisfier.Payment.initialHistory)
              cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1))
              D ManySpend2.AspisPublication.fullParser)
            realSourceParser () x0
            (avgNonReplayCampaign addr proofBytes usedKey
              (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1)
            (extPub (ManySpend.RplPrem.toInput ManySpend2.AspisPublication.fullParser) D c)
        else fun _ => .done []
    tableLawExp twoTableLaw (fun i =>
      if hi : i ∈ twoTableLaw.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D ManySpend2.AspisPublication.fullParser
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi))
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls
          (rest (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (realLog RP Env () (avgNonReplayCampaign addr proofBytes usedKey
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) d))
      else 0) ≤
    ((twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp twoTableLaw (fun i =>
      if hi : i ∈ twoTableLaw.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i
        let RPL := MultiRpl.provider rows
          (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi))
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls
          (rest (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i) c))
      else 0) := by
  have h := redirect_resistance_table_compiled_averaged_public_of_dom
    twoTableLaw (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
    concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
    std.platformW std.range reserve (stdRows3_mapRow std) std.optEq andT andW trailing
    PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu PTOP.Satisfier.wallet_product
    (emptyWallet PTOP.Satisfier.Payment.initialHistory)
    (emptyWallet PTOP.Satisfier.Payment.initialHistory)
    cost charges serialize exposed D ManySpend2.AspisPublication.fullParser pad x0 rest
    twoPayBudget dom (avgNonReplayCampaign addr proofBytes usedKey)
    twoPayBudget_pos twoPayBudget_w twoPayBudget_s twoPayBudget_c
    (emptyWallet_len_le PTOP.Satisfier.Payment.initialHistory)
    (twoTableSched_hm std andT andW)
    (twoTableSched_distinct std andT andW)
    (twoTableSched_returned std andT andW)
    (twoTableSched_wt std andT andW)
    (twoTableSched_et std andT andW)
    (twoTableSched_mu std andT andW)
    (twoTableSched_nu std andT andW)
    (twoTableSched_guards std andT andW)
    (twoTableSched_ready std andT andW)
    (fun i _ => avgNonReplayCampaign_inClass addr proofBytes usedKey _)
    hdom
  exact h

/-- Concrete two-payment satisfier of `redirect_resistance_table_compiled_averaged_public`
at the canonical union carrier at the frozen pin (`pin3`). Draws uniformly between `[withdrawal]`
and `[withdrawal, transfer]` (both concrete fee-1 relayer payments with proved distinct public
data and distinct public inputs). Discharges every hypothesis including `walletKeys`
(`PTOP.Satisfier.wallet_product`), leaving only the five named Rust-stdlib/fee library rows. -/
theorem redirect_resistance_averaged_public_concrete_two_payments
    (std : StdRows3)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (reserve : I2.StdVecReserveContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (pad : Input) (x0 : AspisRR.Public)
    (rest : ∀ xs : List TypedPublic,
      MultiCampaign.Rest (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 xs))
    (addr : Bytes) (proofBytes : Bytes) (usedKey : State) :
    let dom := tableUnionCarrier (twoTableLaw.weights.map Prod.fst) (fun i' =>
      if hi' : i' ∈ twoTableLaw.weights.map Prod.fst then
        let pd := pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          pd (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i'
        let side' := compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
          (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
          std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
          andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          PTOP.Satisfier.wallet_product i'
          (twoTableSched_distinct std andT andW i' hi') (twoTableSched_returned std andT andW i' hi')
          (twoTableSched_wt std andT andW i' hi') (twoTableSched_et std andT andW i' hi')
          (twoTableSched_mu std andT andW i' hi') (twoTableSched_nu std andT andW i' hi')
          (twoTableSched_guards std andT andW i' hi') (twoTableSched_ready std andT andW i' hi')
        rrTableCarrier rows
          (fixedFallback (pd i').1.length (pd i').2)
          (fixedEntry (pd i').1.length (pd i').2)
          side' (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed D ManySpend2.AspisPublication.fullParser pad
          (rest (pd i').1) twoPayBudget (avgNonReplayCampaign addr proofBytes usedKey (pd i').1)
      else ∅)
    let A : ∀ (p : NonemptyPublicSchedule) (_c : AspisRR.RealKSBridge.Coins),
        WAdversary Unit ManySpend.Request AspisRR.Public _ Bytes State
          (Multi.TableSeed (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)) :=
      fun p c =>
        if h : ∃ j : TwoTableIdx, j ∈ twoTableLaw.weights.map Prod.fst ∧
            pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j = p then
          let j := h.choose
          let hj : j ∈ twoTableLaw.weights.map Prod.fst := h.choose_spec.1
          let hpd : pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j = p := h.choose_spec.2
          hpd ▸ witnessAdversaryC
            (MultiRpl.provider
              (avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
                (fun p => p.1.length)
                (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
                (fun p => pubInOfSchedule p.1)
                (fun _ _ _ => (fun _ _ => true))
                (fun _ _ => true) (fun _ => true)
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
                (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
                (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) j)
              (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1.length
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).2)
              (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1.length
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).2)
              (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
                (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
                std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
                andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
                PTOP.Satisfier.wallet_product j
                (twoTableSched_distinct std andT andW j hj) (twoTableSched_returned std andT andW j hj)
                (twoTableSched_wt std andT andW j hj) (twoTableSched_et std andT andW j hj)
                (twoTableSched_mu std andT andW j hj) (twoTableSched_nu std andT andW j hj)
                (twoTableSched_guards std andT andW j hj) (twoTableSched_ready std andT andW j hj))
              (emptyWallet PTOP.Satisfier.Payment.initialHistory)
              (emptyWallet PTOP.Satisfier.Payment.initialHistory)
              cost charges serialize exposed)
            (modelEnvT (F := F)
              (Multi.TableSeed (protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4
                (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1))
              D ManySpend2.AspisPublication.fullParser)
            realSourceParser () x0
            (avgNonReplayCampaign addr proofBytes usedKey
              (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) j).1)
            (extPub (ManySpend.RplPrem.toInput ManySpend2.AspisPublication.fullParser) D c)
        else fun _ => .done []
    tableLawExp twoTableLaw (fun i =>
      if hi : i ∈ twoTableLaw.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D ManySpend2.AspisPublication.fullParser
        let RP := MultiTable.provider rows
          (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi))
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls
          (rest (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) wallet
        lawB.mass (fun d => RedirectContract RP.base realSourceParser
          (realLog RP Env () (avgNonReplayCampaign addr proofBytes usedKey
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) d))
      else 0) ≤
    ((twoPayBudget.work + twoPayBudget.submissions + twoPayBudget.calls : Nat) : ℚ) / (2 : ℚ)^101 +
    tableLawExp twoTableLaw (fun i =>
      if hi : i ∈ twoTableLaw.weights.map Prod.fst then
        let rows := avgRows (fun _ : NonemptyPublicSchedule => Compile.maskPivot)
          (fun p => p.1.length)
          (fun p => protOfSchedule concreteEarlyGuard concreteTraceGuard concreteGuard4 p.1)
          (fun p => pubInOfSchedule p.1)
          (fun _ _ _ => (fun _ _ => true))
          (fun _ _ => true) (fun _ => true)
          (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (witOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW))
          (walOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)) i
        let RPL := MultiRpl.provider rows
          (fixedFallback (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (fixedEntry (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1.length
            (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).2)
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi))
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          (emptyWallet PTOP.Satisfier.Payment.initialHistory)
          cost charges serialize exposed
        let wallet := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (compiledAvgRows_side concreteEarlyGuard concreteTraceGuard concreteGuard4 (fun _ _ => true)
            (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW)
            std.platformW std.range reserve (stdRows3_mapRow std) std.optEq
            andT andW trailing PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
            PTOP.Satisfier.wallet_product i
            (twoTableSched_distinct std andT andW i hi) (twoTableSched_returned std andT andW i hi)
            (twoTableSched_wt std andT andW i hi) (twoTableSched_et std andT andW i hi)
            (twoTableSched_mu std andT andW i hi) (twoTableSched_nu std andT andW i hi)
            (twoTableSched_guards std andT andW i hi) (twoTableSched_ready std andT andW i hi)).keys
        let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom twoPayBudget.calls
          (rest (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i).1) wallet
        AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
          witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
            (A (pdOfCompiled (twoTableSched std andT andW) (twoTableSched_nonempty std andT andW) i) c))
      else 0) :=
  redirect_resistance_averaged_public_concrete_two_payments_of_dom
    std andT andW reserve trailing cost charges serialize exposed D pad x0 rest
    addr proofBytes usedKey _ Finset.Subset.rfl

end ManySpend.RrFix2
end

#print axioms ManySpend.RrFix2.twoTableSched_publicSchedule_ne
#print axioms ManySpend.RrFix2.twoTableSched_pd_ne
#print axioms ManySpend.RrFix2.concreteWithdrawal_pub_ne_transfer
#print axioms ManySpend.RrFix2.avgNonReplayCampaign_redirect_form_false
#print axioms ManySpend.RrFix2.avgNonReplayCampaign_redirect_form_true
#print axioms ManySpend.RrFix2.redirect_resistance_averaged_public_concrete_two_payments_of_dom
#print axioms ManySpend.RrFix2.redirect_resistance_averaged_public_concrete_two_payments
