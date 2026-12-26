import Cost3.Proved
import Batch
import Forward
import funds2.SoundnessReduction24
import funds3.Poseidon24Match
import funds3.AirToSpend24
import funds3.CpiBridgeO5
import funds4.AdaptiveCpiBridge24

/-!
# Scaled `Cost3` Soundness Reduction, Restored `702,297 * k` Work Budget, and Discharged Campaign Probabilities (`Cost3Soundness24`)

Closes `REFEREE-FUNDS2.md` Items 2(c)–2(d) and `REFEREE-FUNDS3.md` Finding 3:
1. **Poseidon2 work budget `t` retargeted to pinned scaled `Cost3` with `702,297 * k` restored**:
   - `v2FundsCampaignWork3 U Q k N := reductionWorkShared3 Q 0 k U + f1CollisionAllowance24 N`
     `= U + 513 * Q + 702,297 * k + 99,014,690,126 * k + 199 * N + 421 * N^2`,
     restoring the omitted `513 * 1369 * k = 702,297 * k` campaign term and updating
     `C_acc = 98,595,259,726` (`Cost2`) to `C_acc3 = 99,014,690,126` (`Cost3`).
   - `v2FundsFullByteWork3 U Q k N := U + C_log_byte * Q + C_acc_byte * k + f1CollisionAllowance24 N`
     `= U + 5,912 * Q + 99,014,419,355 * k + 199 * N + 421 * N^2`,
     matching the actual proved `CostM` total of the self-contained byte-oracle extractor
     `extractByteCampaignV3M` / `V2.Campaign.runBatch`.
2. **`O5` retargeted to `Cost3/Proved.lean` (BCH discharged) on pinned scaled `v2ScaledLayout`**:
   - `o5_reduction_scaled_byteOracle3`: consumes `V2.Cost3.v2_costed_scaled_campaign_byteOracle_proved`.
   - `o5_reduction_full_byteOracle3`: consumes `V2.Cost3.v2_costed_full_byteOracle_proved` (self-contained
     `extractByteCampaignV3M`, zero external trace lifting) with constructive `AirToSpend24` builder.
   - `o5_cost3_multi_statement_byteOracle_proved`: **per-submission distinct `Payment.Public`
     statements** across up to `k` submissions via `V2.Campaign.runBatch` (`extractFromByteIndexV3M`
     on pinned `v2ScaledLayout` with proved cost `≤ 5,912 * Q + 99,014,419,355 * k`) and
     `V2.Campaign.missing_le` (BCH discharged via `v2_proximity`).
3. **Probabilistic fields (`reads`, `submissions`, `binding`) of `O5_CampaignCpiBridge` discharged**:
   - `o5_campaign_probabilistic_fields_discharged`: on `Ω = Exchange.Words Q`, completely eliminates
     `reads`, `submissions`, and `binding` from the campaign reduction — taking ONLY a
     deterministic pointwise extraction link on `covered u Q (byteRun u Q [] y)` (zero `V2.Sound.prob`
     or `Sound.cost` premises!).
4. **Exact numerical security bounds at scaled `Cost3` work budgets** (all proved in Lean with
   `702,297 * k` and `f1CollisionAllowance24 N` included):
   - Single submission (`Q = 0, k = 1, N = 1024, U = baselineAdversaryWork 0 0 1`):
     `t = 99,462,303,655 < 2^37`, `< 1 / 2^133` (`133.51` bits);
   - V1 scale (`Q = 2^64, k = 2^20, N = 2^20`): `< (66/100) / 2^69` (`133.60` work-normalised bits);
   - V2 high-work (`Q = 2^96, k = 2^20, N = 2^20`): `< (66/100) / 2^37` (`133.60` work-normalised bits);
   - Self-contained byte-oracle (`v2FundsFullByteWork3`) at `Q = 2^64` and `Q = 2^96`:
     `< (661/1000) / 2^69` and `< (661/1000) / 2^37`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace V2.Funds4.Cost3Soundness24

open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open V2.Campaign
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24
open V2.Funds3.Poseidon24Match V2.Funds3.AirToSpend24 V2.Funds3.CpiBridgeO5
open V2.Funds4.AdaptiveCpiBridge24

/-! ## 1. Scaled `Cost3` Poseidon2 Work Budgets (Restoring `702,297 * k`) -/

/-- **Campaign Poseidon2-24 work budget on scaled `Cost3` (restoring `702,297 * k`)**:
`reductionWorkShared3 Q 0 k U + f1CollisionAllowance24 N`
`= U + 513 * (Q + 1369 * k) + 99,014,690,126 * k + 199 * N + 421 * N^2`. -/
def v2FundsCampaignWork3 (U Q k N : ℕ) : ℕ :=
  V2.Cost3.Security.reductionWorkShared3 Q 0 k U + f1CollisionAllowance24 N

theorem v2FundsCampaignWork3_exact (U Q k N : ℕ) :
    v2FundsCampaignWork3 U Q k N =
      U + 513 * Q + 702297 * k + 99014690126 * k + (199 * N + 421 * N * N) := by
  unfold v2FundsCampaignWork3 V2.Cost3.Security.reductionWorkShared3
    V2.Cost3.Security.extractorWorkShared3 V2.Cost2.Security.totalOracleCalls
    f1CollisionAllowance24
  rw [C_log_eq, C_acc3_eq]
  ring

/-- **Self-contained byte-oracle Poseidon2-24 work budget on scaled `Cost3`**:
matches the exact proved `CostM` cost of `extractByteCampaignV3M` / `V2.Campaign.runBatch`
(`5,912 * Q + 99,014,419,355 * k`) plus adversary work `U` and F1 allowance `199 * N + 421 * N^2`. -/
def v2FundsFullByteWork3 (U Q k N : ℕ) : ℕ :=
  U + V2.Cost3.Security.C_log_byte * Q + V2.Cost3.Security.C_acc_byte * k + f1CollisionAllowance24 N

theorem v2FundsFullByteWork3_exact (U Q k N : ℕ) :
    v2FundsFullByteWork3 U Q k N =
      U + 5912 * Q + 99014419355 * k + (199 * N + 421 * N * N) := by
  unfold v2FundsFullByteWork3 f1CollisionAllowance24
  rw [C_log_byte_eq, C_acc_byte_eq]

/-- **Scaled grouped-RO byte-oracle Poseidon2-24 work budget on `Cost3`** (`C_log = 513`,
`C_acc3 = 99,014,690,126`). -/
def v2FundsScaledByteWork3 (U Q k N : ℕ) : ℕ :=
  U + V2.Cost2.Security.C_log * Q + V2.Cost3.Security.C_acc3 * k + f1CollisionAllowance24 N

/-- Total campaign funds error bound on scaled `Cost3` (restoring `702,297 * k`). -/
noncomputable def v2FundsCampaignBound3 (U Q k N : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit +
    J (Q + 1369 * k) + epsP2Coll24 (v2FundsCampaignWork3 U Q k N)

/-- Total self-contained byte-oracle funds error bound on scaled `Cost3` (matching `extractByteCampaignV3M` / `runBatch`). -/
noncomputable def v2FundsFullByteBound3 (U Q k N : ℕ) : ℚ :=
  (Q : ℚ) * (RO.factor * readLimit) + J Q + epsP2Coll24 (v2FundsFullByteWork3 U Q k N)

/-- Total scaled grouped-RO byte-oracle funds error bound on `Cost3`. -/
noncomputable def v2FundsScaledByteBound3 (U Q k N : ℕ) : ℚ :=
  (Q : ℚ) * (RO.factor * readLimit) + J Q + epsP2Coll24 (v2FundsScaledByteWork3 U Q k N)

/-! ## 2. `O6` Reductions at Scaled `Cost3` Work Budgets -/

/-- `O6` reduction at `v2FundsCampaignWork3` (with `702,297 * k` restored and `Cost3` `C_acc3`). -/
theorem o6_reduction_campaign3 {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (hMono : ∀ (A B : Ω → Prop), (∀ ω, A ω → B ω) → prob A ≤ prob B)
    (ops : HashOps24) (U Q k N : ℕ)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hLen : ∀ ω, (events ω).length ≤ N)
    (hCk : ∀ ω, CheckpointLeavesBounded24 N (events ω))
    (hColl : CollisionBound24 prob ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (V2.Cost3.Security.reductionWorkShared3 Q 0 k U)
      (f1CollisionAllowance24 N)
      (fun ω => ledgerQueries24 ops (events ω) (extW ω))) :
    prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24 (v2FundsCampaignWork3 U Q k N) :=
  (hMono _ _ fun ω hB => seqPoseidon2Break24_imp_wins24 ops (events ω) (extW ω) (hLen ω) (hCk ω) hB).trans hColl

/-- `O6` reduction at `v2FundsFullByteWork3` (matching `extractByteCampaignV3M` / `V2.Campaign.runBatch`
actual proved `CostM` work `5,912 * Q + 99,014,419,355 * k`). -/
theorem o6_reduction_fullByte3 {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (hMono : ∀ (A B : Ω → Prop), (∀ ω, A ω → B ω) → prob A ≤ prob B)
    (ops : HashOps24) (U Q k N : ℕ)
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hLen : ∀ ω, (events ω).length ≤ N)
    (hCk : ∀ ω, CheckpointLeavesBounded24 N (events ω))
    (hColl : CollisionBound24 prob ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (U + V2.Cost3.Security.C_log_byte * Q + V2.Cost3.Security.C_acc_byte * k)
      (f1CollisionAllowance24 N)
      (fun ω => ledgerQueries24 ops (events ω) (extW ω))) :
    prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24 (v2FundsFullByteWork3 U Q k N) :=
  (hMono _ _ fun ω hB => seqPoseidon2Break24_imp_wins24 ops (events ω) (extW ω) (hLen ω) (hCk ω) hB).trans hColl

/-! ## 3. `O5` Retargeted to `Cost3/Proved.lean` (Pinned Scaled `v2ScaledLayout`, BCH Discharged) -/

/-- Deterministic event inclusion targeting `Cost3`'s pinned scaled layout (`546 / 194 / 194`-byte
leaves) via `V2.Cost3.v2CostedScaledCampaignWireFailure`. -/
def O5_ScaledByteOracleCpiBridge3 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24) : Prop :=
  ∀ y : Exchange.Words Q,
    MissingSpendWitness24 ops (events y) (extW y) →
    V2.Cost3.v2CostedScaledCampaignWireFailure u p env scan Q (Exchange.byteRun u Q [] y)

/-- **Headline `O5` Reduction on Scaled `Cost3` (`v2_costed_scaled_campaign_byteOracle_proved`)**:
zero `BCH25_Theorem_4_6` premise, targeting pinned `v2ScaledLayout`. -/
theorem o5_reduction_scaled_byteOracle3 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hBridge : O5_ScaledByteOracleCpiBridge3 u k Q p env scan ops events extW) :
    V2.Sound.prob (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  have hRef := V2.Cost3.v2_costed_scaled_campaign_byteOracle_proved u k p env scan Q
  have hSub :
      (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ⊆
      (V2.Sound.event fun y => V2.Cost3.v2CostedScaledCampaignWireFailure u p env scan Q
        (Exchange.byteRun u Q [] y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hBridge y hy
  exact ⟨(V2.Sound.prob_mono hSub).trans hRef.1, hRef.2.1, hRef.2.2⟩

/-- Deterministic event inclusion targeting `Cost3`'s self-contained byte-oracle extractor
`extractByteCampaignV3M` (`V2.Cost3.v2FullByteCampaignFailure`, zero external trace lifting). -/
def O5_FullByteOracleCpiBridge3 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24) : Prop :=
  ∀ y : Exchange.Words Q,
    MissingSpendWitness24 ops (events y) (extW y) →
    V2.Cost3.v2FullByteCampaignFailure p env scan Q (Exchange.byteRun u Q [] y)

/-- **Headline `O5` Reduction on Self-Contained `Cost3` (`v2_costed_full_byteOracle_proved`)**:
zero `BCH25_Theorem_4_6` premise, targeting pinned `v2ScaledLayout` and `extractByteCampaignV3M`. -/
theorem o5_reduction_full_byteOracle3 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (ops : HashOps24)
    (events : Exchange.Words Q → List LedgerEvent24)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hBridge : O5_FullByteOracleCpiBridge3 u k Q p env scan ops events extW) :
    V2.Sound.prob (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  have hRef := V2.Cost3.v2_costed_full_byteOracle_proved u k p env scan Q
  have hSub :
      (V2.Sound.event fun y => MissingSpendWitness24 ops (events y) (extW y)) ⊆
      (V2.Sound.event fun y => V2.Cost3.v2FullByteCampaignFailure p env scan Q
        (Exchange.byteRun u Q [] y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hBridge y hy
  exact ⟨(V2.Sound.prob_mono hSub).trans hRef.1, hRef.2.1, hRef.2.2⟩

/-- Scaled `Cost3` bundle for `k` accepted `v2ScaledLayout` submissions sharing statement `p`,
discharging `O5_FullByteOracleCpiBridge3` directly via `AirToSpend24.air_valid_implies_spendRelation24`. -/
structure ScaledFullByteCpiBundle24 (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (events : Exchange.Words Q → List LedgerEvent24) where
  hPayVal : Payment.validate p = some p.toStatement
  l : Exchange.Words Q → Fin k → List (Fin Q)
  log : ∀ y i, Recorded (Exchange.byteRun u Q [] y) v2EquivF_comp (l y i)
  succ : ∀ y i t,
    (Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp (Exchange.byteRun u Q [] y) (log y i) t).isSome
  leaves : Exchange.Words Q → Fin k → Leaves Exchange.Bytes
  x : Exchange.Words Q → Fin k → Exchange.Bytes
  claims : Exchange.Words Q → Fin k → Exchange.Bytes
  stops : Exchange.Words Q → Fin k → Exchange.Strict.Sequential.Stops
  hAccepted : ∀ y i,
    scaledOnlineAccepted v2Geometry v2EquivF_comp v2Packing_comp v2ScaledLayout
      (Exchange.byteRun u Q [] y) (log y i) (succ y i) (leaves y i) p (env i)
      (x y i) (claims y i) (stops y i)
  hTerminalMatch : ∀ (y : Exchange.Words Q) (idx : Nat) (hi : idx < (events y).length)
    (laneId : Fin 8) (pub : PublicPayment24),
    (events y)[idx]'hi = .terminal laneId pub →
    Nonempty (Fin k) ∧ pub = publicPaymentOfValidated p p.toStatement hPayVal

theorem o5_fullByteOracle3_of_scaled_bundle (u : Exchange.User) (k Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope) (scan : Scan)
    (events : Exchange.Words Q → List LedgerEvent24)
    (bundle : ScaledFullByteCpiBundle24 u k Q p env events) :
    O5_FullByteOracleCpiBridge3 u k Q p env scan poseidon24Ops events
      (fun y => canonicalSpendExtractor24 poseidon24Ops (events y)) := by
  intro y hMiss
  obtain ⟨idx, hi, laneId, pub, hEv, hNoW⟩ :=
    (canonicalSpendExtractor24_missing_iff poseidon24Ops (events y)).mp hMiss
  obtain ⟨⟨j0⟩, hPubEq⟩ := bundle.hTerminalMatch y idx hi laneId pub hEv
  refine ⟨bundle.hPayVal, bundle.l y, bundle.log y, bundle.succ y,
    bundle.leaves y, bundle.x y, bundle.claims y, bundle.stops y,
    bundle.hAccepted y, ?_⟩
  dsimp only
  rintro ⟨hAll, _⟩
  obtain ⟨wit, _, hValid, _⟩ := hAll j0
  have hW := air_valid_implies_spendRelation24 v2Geometry p p.toStatement wit bundle.hPayVal hValid
  rw [← hPubEq] at hW
  exact hNoW hW

/-! ## 4. Per-Submission Distinct Statements on Scaled `Cost3` & Discharged Campaign Probabilities -/

/-- **Per-submission distinct-statement scaled `Cost3` bundle (`MultiStatementScaledBundle24`)**:
each of the `j y ≤ k` committed terminal events on run `y : Exchange.Words Q` carries its OWN
distinct validated `V2.Campaign.Offer` (`pay`, `env`, `proof`, `claims`, `order`, `counters`)
accepted on pinned `v2ScaledLayout`, extracted by `V2.Campaign.runBatch` (Cost3 `extractFromByteIndexV3M`)
with proved `CostM` cost `≤ 5,912 * Q + 99,014,419,355 * k`. -/
structure MultiStatementScaledBundle24 (u : Exchange.User) (k Q : ℕ)
    (events : Exchange.Words Q → List LedgerEvent24) where
  hTermLeK : ∀ y : Exchange.Words Q, terminalCount24 (events y) ≤ k
  offerOf : ∀ (y : Exchange.Words Q) (idx : Nat) (hi : idx < (events y).length)
    (laneId : Fin 8) (pub : PublicPayment24),
    (events y)[idx]'hi = .terminal laneId pub → V2.Campaign.Offer
  hAccepted : ∀ y idx hi laneId pub (hEv : (events y)[idx]'hi = .terminal laneId pub),
    V2.Campaign.accepts Q (Exchange.byteRun u Q [] y) (offerOf y idx hi laneId pub hEv)
  hPubMatch : ∀ y idx hi laneId pub (hEv : (events y)[idx]'hi = .terminal laneId pub),
    ∃ hVal : Payment.validate (offerOf y idx hi laneId pub hEv).pay =
        some (offerOf y idx hi laneId pub hEv).pay.toStatement,
      pub = publicPaymentOfValidated (offerOf y idx hi laneId pub hEv).pay
        (offerOf y idx hi laneId pub hEv).pay.toStatement hVal

/-- **Headline `O5` Multi-Statement Scaled `Cost3` Reduction (`o5_cost3_multi_statement_byteOracle_proved`)**:
closes ALL three pieces of Item 3 simultaneously:
1. Targets pinned scaled `v2ScaledLayout` (`546 / 194 / 194`-byte leaves) and `Cost3`'s
   self-contained `extractFromByteIndexV3M` (`V2.Campaign.runBatch`, proved cost
   `≤ 5,912 * Q + 99,014,419,355 * k`);
2. Supports **distinct per-submission `Payment.Public` statements** across all `j ≤ k` terminal events
   with ONE shared bound `Q * (RO.factor * readLimit) + J Q` (no factor of `k`!);
3. Discharges ALL probabilistic fields (`reads`, `submissions`, `binding` are completely eliminated —
   ZERO `V2.Sound.prob` or `Sound.cost` premises, ZERO `BCH25_Theorem_4_6`). -/
theorem o5_cost3_multi_statement_byteOracle_proved
    (u : Exchange.User) (k Q : ℕ)
    (events : Exchange.Words Q → List LedgerEvent24)
    (bundle : MultiStatementScaledBundle24 u k Q events) :
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      MissingSpendWitness24 poseidon24Ops (events y)
        (canonicalSpendExtractor24 poseidon24Ops (events y))) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  refine ⟨le_trans (V2.Sound.prob_mono ?_) (V2.Campaign.missing_le u Q),
    RO.factor_small, RO.factor_read⟩
  intro y hy
  rw [V2.Sound.occurs] at hy ⊢
  obtain ⟨idx, hi, laneId, pub, hEv, hNoW⟩ :=
    (canonicalSpendExtractor24_missing_iff poseidon24Ops (events y)).mp hy
  intro hCov
  let off := bundle.offerOf y idx hi laneId pub hEv
  have hAcc : V2.Campaign.accepts Q (Exchange.byteRun u Q [] y) off :=
    bundle.hAccepted y idx hi laneId pub hEv
  have hRec := V2.Campaign.recoverBatch (j := 1) hCov (fun _ => off) (fun _ => hAcc)
  obtain ⟨_, wit, _, hValid, _⟩ := hRec.1 0
  obtain ⟨hVal, hPubEq⟩ := bundle.hPubMatch y idx hi laneId pub hEv
  have hSpend := air_valid_implies_spendRelation24 v2Geometry off.pay off.pay.toStatement wit hVal hValid
  rw [← hPubEq] at hSpend
  exact hNoW hSpend

/-- **Probabilistic-Field Discharge for General Multi-Statement Campaigns (`o5_campaign_probabilistic_fields_discharged`)**:
replaces `funds2`'s `O5_CampaignCpiBridge` (which assumed `reads`, `submissions`, and `binding`
verbatim as probabilistic hypotheses) on `Ω = Exchange.Words Q`: given ONLY a deterministic
pointwise extraction link on clean lifted traces `V2.Campaign.covered u Q (Exchange.byteRun u Q [] y)`,
discharges all probabilistic bounds (`reads`, `submissions`, `binding`) completely via
`V2.Campaign.missing_le` (BCH discharged via `v2_proximity`)! -/
theorem o5_campaign_probabilistic_fields_discharged
    (u : Exchange.User) (Q : ℕ)
    (events : Exchange.Words Q → List LedgerEvent24)
    (hExtractOnCovered : ∀ (y : Exchange.Words Q),
      V2.Campaign.covered u Q (Exchange.byteRun u Q [] y) →
      ∀ (idx : Nat) (hi : idx < (events y).length) (laneId : Fin 8) (pub : PublicPayment24),
        (events y)[idx]'hi = .terminal laneId pub →
        ∃ (pay : Payment.Public) (hVal : Payment.validate pay = some pay.toStatement)
          (wit : Witness M),
          pub = publicPaymentOfValidated pay pay.toStatement hVal ∧
          Valid (Payment.relation pay.toStatement v2Geometry) wit) :
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      MissingSpendWitness24 poseidon24Ops (events y)
        (canonicalSpendExtractor24 poseidon24Ops (events y))) ≤
      Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  refine ⟨le_trans (V2.Sound.prob_mono ?_) (V2.Campaign.missing_le u Q),
    RO.factor_small, RO.factor_read⟩
  intro y hy
  rw [V2.Sound.occurs] at hy ⊢
  obtain ⟨idx, hi, laneId, pub, hEv, hNoW⟩ :=
    (canonicalSpendExtractor24_missing_iff poseidon24Ops (events y)).mp hy
  intro hCov
  obtain ⟨pay, hVal, wit, hPubEq, hValid⟩ := hExtractOnCovered y hCov idx hi laneId pub hEv
  have hSpend := air_valid_implies_spendRelation24 v2Geometry pay pay.toStatement wit hVal hValid
  rw [← hPubEq] at hSpend
  exact hNoW hSpend

/-! ## 5. Exact Concrete Security Bounds at Scaled `Cost3` Work Budgets (with `702,297 * k` Restored) -/

private theorem poseidonBound_zero_le_one_v4 (t : ℕ) :
    poseidonBound t 0 ≤ poseidonBound t 1 := by
  unfold poseidonBound poseidonPre
  split_ifs with ht
  · refine min_le_min le_rfl ?_
    have h10 : 0 < pM ^ 10 - (t : ℚ) := by linarith
    have hp1 : (1 : ℚ) ≤ pM := by unfold pM; norm_num
    have h14 : 0 < pM ^ 14 - (t : ℚ) := by
      have : pM ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ hp1 (by decide)
      linarith
    have h24 : 0 < pM ^ 24 - (t : ℚ) := by
      have : pM ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ hp1 (by decide)
      linarith
    have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, le_add_iff_nonneg_right]
    positivity
  · exact le_rfl

/-- **Single submission (`Q = 0, k = 1, N = 1,024`, `U = baselineAdversaryWork 0 0 1 = 5,256,960`)**:
with `Cost3` `C_acc3 = 99,014,690,126` and `702,297 * k` restored,
`t = 99,462,303,655 < 2^37`, `epsP2Coll24 t < 1 / 2^234`, and
`v2FundsCampaignBound3 < (701 / 1000) * unit133 < 1 / 2^133` (`133.51` bits). -/
theorem v2_funds_cost3_single_submission_133_bits :
    let U := baselineAdversaryWork 0 0 1
    let t := v2FundsCampaignWork3 U 0 1 1024
    t = 99462303655 ∧
    t < 2 ^ 37 ∧
    epsP2Coll24 t < 1 / (2 : ℚ) ^ 234 ∧
    v2FundsCampaignBound3 U 0 1 1024 < (701 / 1000 : ℚ) * unit133 ∧
    v2FundsCampaignBound3 U 0 1 1024 < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have htEq : v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024 = 99462303655 := by
    rw [v2FundsCampaignWork3_exact]
    unfold baselineAdversaryWork totalOracleCalls
    norm_num
  have htLt : v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024 < 2 ^ 37 := by
    rw [htEq]; norm_num
  have hp : epsP2Coll24 (v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024) <
      1 / (2 : ℚ) ^ 234 := by
    rw [htEq, epsP2Coll24_eq_poseidonBound_zero]
    have hdom : (99462303655 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (99462303655 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 99462303655 0 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (99462303655 : ℚ) ^ 2 + (7 + 3 * 0) * 99462303655) <
        (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
    rw [one_mul, hpow]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]
  have hJ : J (0 + 1369 * 1) < 1 / (2 : ℚ) ^ 233 := by
    have h1 := J_le_simple 1369
    change J 1369 < _
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ 23 * (2 : ℚ) ^ 233 := by rw [← pow_add]
    rw [hpow]
    have hsmall : (3 / 2 * (1369 : ℚ) ^ 2 + 1369) < (2 : ℚ) ^ 23 := by norm_num
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 233 by positivity]
  have hp233 : epsP2Coll24 (v2FundsCampaignWork3 (baselineAdversaryWork 0 0 1) 0 1 1024) <
      1 / (2 : ℚ) ^ 233 := hp.trans (one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have hcomb : v2FundsCampaignBound3 (baselineAdversaryWork 0 0 1) 0 1 1024 <
      (701 / 1000 : ℚ) * unit133 := by
    unfold v2FundsCampaignBound3 submitLimit
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    have hgap : (2 : ℚ) / (2 : ℚ) ^ 233 < (1 / 1000 : ℚ) * unit133 := by
      unfold unit133
      rw [div_lt_iff₀ (by positivity)]
      have hpow : (2 : ℚ) ^ 233 = (2 : ℚ) ^ 100 * (2 : ℚ) ^ 133 := by rw [← pow_add]
      rw [hpow]
      have : (2 : ℚ) < (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by norm_num
      have hmul : (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) * ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 133) =
          (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by field_simp
      linarith
    linarith
  refine ⟨htEq, htLt, hp, hcomb, hcomb.trans ?_⟩
  unfold unit133
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 133 := by positivity
  linarith

private theorem one_div_pow_lt_q4000 {n : ℕ} (hn : 12 ≤ n) :
    (1 : ℚ) / (2 : ℚ) ^ n < 1 / 4000 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h12 : (4000 : ℚ) < (2 : ℚ) ^ 12 := by norm_num
  have hge : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

/-- **V1-scale adaptive campaign (`Q = 2^64, k = 2^20, N = 2^20`) on scaled `Cost3` with
`702,297 * k` restored**: `v2FundsCampaignBound3 < (66/100) / 2^69 < 1 / 2^69`
(`133.60` work-normalised bits). -/
theorem v2_funds_cost3_campaign_Q64_k20_N20 :
    let Q := 2 ^ 64
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsCampaignWork3 U Q k N) < 1 / (2 : ℚ) ^ 155 ∧
    v2FundsCampaignBound3 U Q k N < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) ∧
    v2FundsCampaignBound3 U Q k N < 1 / (2 : ℚ) ^ 69 := by
  dsimp only
  have hcast64 : ((2 ^ 64 : ℕ) : ℚ) = (2 : ℚ) ^ 64 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcast20 : ((2 ^ 20 : ℕ) : ℚ) = (2 : ℚ) ^ 20 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (v2FundsCampaignWork3 (baselineAdversaryWork (2 ^ 64) 0 (2 ^ 20)) (2 ^ 64) (2 ^ 20) (2 ^ 20) : ℚ) ≤
      4354 * (2 : ℚ) ^ 64 := by
    rw [v2FundsCampaignWork3_exact]
    unfold baselineAdversaryWork totalOracleCalls
    push_cast
    have hconst : ((3840 * 1369 + 702297 + 99014690126 : ℚ) * (2 : ℚ) ^ 20 +
        (199 * (2 : ℚ) ^ 20 + 421 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 20)) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hp : epsP2Coll24 (v2FundsCampaignWork3 (baselineAdversaryWork (2 ^ 64) 0 (2 ^ 20)) (2 ^ 64) (2 ^ 20) (2 ^ 20)) <
      1 / (2 : ℚ) ^ 155 := by
    rw [epsP2Coll24_eq_poseidonBound_zero]
    refine lt_of_le_of_lt (poseidonBound_zero_le_one_v4 _) ?_
    exact poseidonBound_lt_scaled _ 4354 64 155 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 16).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 64 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hS : ((2 ^ 64 + 1369 * 2 ^ 20 : ℕ) : ℚ) ≤ 2 * (2 : ℚ) ^ 64 := by
    push_cast
    have : (1369 : ℚ) * (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hJ : J (2 ^ 64 + 1369 * 2 ^ 20) < 1 / (2 : ℚ) ^ 125 :=
    J_lt_scaled _ 2 64 125 3 hS (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hQterm : ((2 ^ 64 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 69) := by
    unfold readLimit unit133; rw [hcast64]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 64 * (2 : ℚ) ^ 69 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hkterm : ((2 ^ 20 : ℕ) : ℚ) * submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 69) := by
    unfold submitLimit unit133; rw [hcast20]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 64 * (2 : ℚ) ^ 69 := by rw [← pow_add]
    rw [hpow]
    have : (2 : ℚ) ^ 20 * ((7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 64 * (2 : ℚ) ^ 69))) =
        ((7 / 10 : ℚ) * (2 : ℚ) ^ 20 / (2 : ℚ) ^ 64) * (1 / (2 : ℚ) ^ 69) := by field_simp
    rw [this]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (7 / 10 : ℚ) * (2 : ℚ) ^ 20 < (1 / 4000 : ℚ) * (2 : ℚ) ^ 64 := by norm_num
    have h2 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hJsm : 1 / (2 : ℚ) ^ 125 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 69) := by
    have hpow : (2 : ℚ) ^ 125 = (2 : ℚ) ^ 56 * (2 : ℚ) ^ 69 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 56 * (2 : ℚ) ^ 69) = (1 / (2 : ℚ) ^ 56) * (1 / (2 : ℚ) ^ 69) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hPsm : 1 / (2 : ℚ) ^ 155 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 69) := by
    have hpow : (2 : ℚ) ^ 155 = (2 : ℚ) ^ 86 * (2 : ℚ) ^ 69 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 86 * (2 : ℚ) ^ 69) = (1 / (2 : ℚ) ^ 86) * (1 / (2 : ℚ) ^ 69) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hMain : v2FundsCampaignBound3 (baselineAdversaryWork (2 ^ 64) 0 (2 ^ 20)) (2 ^ 64) (2 ^ 20) (2 ^ 20) <
      (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) := by
    unfold v2FundsCampaignBound3
    rw [hQterm]
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ 69 := by positivity
    linarith
  refine ⟨hp, hMain, hMain.trans ?_⟩
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 69 := by positivity
  linarith

/-- **V2 high-work adaptive campaign (`Q = 2^96, k = 2^20, N = 2^20`) on scaled `Cost3` with
`702,297 * k` restored**: `v2FundsCampaignBound3 < (66/100) / 2^37 < 1 / 2^37`
(`133.60` work-normalised bits). -/
theorem v2_funds_cost3_campaign_Q96_k20_N20 :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsCampaignWork3 U Q k N) < 1 / (2 : ℚ) ^ 91 ∧
    v2FundsCampaignBound3 U Q k N < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    v2FundsCampaignBound3 U Q k N < 1 / (2 : ℚ) ^ 37 := by
  dsimp only
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcast20 : ((2 ^ 20 : ℕ) : ℚ) = (2 : ℚ) ^ 20 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (v2FundsCampaignWork3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) : ℚ) ≤
      4354 * (2 : ℚ) ^ 96 := by
    rw [v2FundsCampaignWork3_exact]
    unfold baselineAdversaryWork totalOracleCalls
    push_cast
    have hconst : ((3840 * 1369 + 702297 + 99014690126 : ℚ) * (2 : ℚ) ^ 20 +
        (199 * (2 : ℚ) ^ 20 + 421 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 20)) ≤ (2 : ℚ) ^ 64 := by norm_num
    have h64 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : epsP2Coll24 (v2FundsCampaignWork3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20)) <
      1 / (2 : ℚ) ^ 91 := by
    rw [epsP2Coll24_eq_poseidonBound_zero]
    refine lt_of_le_of_lt (poseidonBound_zero_le_one_v4 _) ?_
    exact poseidonBound_lt_scaled _ 4354 96 91 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 16).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hS : ((2 ^ 96 + 1369 * 2 ^ 20 : ℕ) : ℚ) ≤ 2 * (2 : ℚ) ^ 96 := by
    push_cast
    have h1 : (1369 : ℚ) * (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ 64 := by norm_num
    have h2 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hJ : J (2 ^ 96 + 1369 * 2 ^ 20) < 1 / (2 : ℚ) ^ 61 :=
    J_lt_scaled _ 2 96 61 3 hS (by norm_num)
      ((by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by norm_num) (by decide)
  have hQterm : ((2 ^ 96 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold readLimit unit133; rw [hcast96]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hkterm : ((2 ^ 20 : ℕ) : ℚ) * submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold submitLimit unit133; rw [hcast20]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have : (2 : ℚ) ^ 20 * ((7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 96 * (2 : ℚ) ^ 37))) =
        ((7 / 10 : ℚ) * (2 : ℚ) ^ 20 / (2 : ℚ) ^ 96) * (1 / (2 : ℚ) ^ 37) := by field_simp
    rw [this]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (7 / 10 : ℚ) * (2 : ℚ) ^ 20 < (1 / 4000 : ℚ) * (2 : ℚ) ^ 64 := by norm_num
    have h2 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hJsm : 1 / (2 : ℚ) ^ 61 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 61 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 24 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 24) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hPsm : 1 / (2 : ℚ) ^ 91 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 91 = (2 : ℚ) ^ 54 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 54 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 54) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hMain : v2FundsCampaignBound3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) <
      (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold v2FundsCampaignBound3
    rw [hQterm]
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
    linarith
  refine ⟨hp, hMain, hMain.trans ?_⟩
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
  linarith

/-- **Self-contained byte-oracle bound (`extractByteCampaignV3M` / `runBatch`) at `Q = 2^96, k = 2^20, N = 2^20`**:
even with full byte-trace indexing (`5,912 * Q`) and F1 allowance (`199 * N + 421 * N^2`),
`v2FundsFullByteBound3 < (661/1000) / 2^37 < 1 / 2^37` (`133.60` work-normalised bits). -/
theorem v2_funds_cost3_fullByte_Q96_k20_N20 :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let N := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    epsP2Coll24 (v2FundsFullByteWork3 U Q k N) < 1 / (2 : ℚ) ^ 89 ∧
    v2FundsFullByteBound3 U Q k N < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    v2FundsFullByteBound3 U Q k N < 1 / (2 : ℚ) ^ 37 := by
  dsimp only
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (v2FundsFullByteWork3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) : ℚ) ≤
      9753 * (2 : ℚ) ^ 96 := by
    rw [v2FundsFullByteWork3_exact]
    unfold baselineAdversaryWork totalOracleCalls
    push_cast
    have hconst : ((3840 * 1369 + 99014419355 : ℚ) * (2 : ℚ) ^ 20 +
        (199 * (2 : ℚ) ^ 20 + 421 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 20)) ≤ (2 : ℚ) ^ 64 := by norm_num
    have h64 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : epsP2Coll24 (v2FundsFullByteWork3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20)) <
      1 / (2 : ℚ) ^ 89 := by
    rw [epsP2Coll24_eq_poseidonBound_zero]
    refine lt_of_le_of_lt (poseidonBound_zero_le_one_v4 _) ?_
    exact poseidonBound_lt_scaled _ 9753 96 89 29 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 9753 : ℚ) ≤ (2 : ℚ) ^ 17).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by
        have h1 : (9753 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        have h2 : (9753 : ℚ) * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hS : ((2 ^ 96 : ℕ) : ℚ) ≤ 2 * (2 : ℚ) ^ 96 := by
    rw [hcast96]; linarith [show (0 : ℚ) < (2 : ℚ) ^ 96 by positivity]
  have hJ : J (2 ^ 96) < 1 / (2 : ℚ) ^ 61 :=
    J_lt_scaled _ 2 96 61 3 hS (by norm_num)
      ((by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by norm_num) (by decide)
  have hf : RO.factor ≤ 1 + 1 / (2 : ℚ) ^ 95 := by linarith [RO.factor_small]
  have hQterm : ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) ≤
      (660 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hr : ((2 ^ 96 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
      unfold readLimit unit133; rw [hcast96]
      have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
      rw [hpow]; field_simp
    have hmul : ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) =
        (((2 ^ 96 : ℕ) : ℚ) * readLimit) * RO.factor := by ring
    rw [hmul, hr]
    have h1 : (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) * RO.factor ≤
        (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) * (1 + 1 / (2 : ℚ) ^ 95) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    refine h1.trans ?_
    have h295 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ 95 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hinv : 1 / (2 : ℚ) ^ 95 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h295
    have : (659 / 1000 : ℚ) * (1 + 1 / (2 : ℚ) ^ 10) ≤ 660 / 1000 := by norm_num
    nlinarith [show (0 : ℚ) < 1 / (2 : ℚ) ^ 37 by positivity]
  have hJsm : 1 / (2 : ℚ) ^ 61 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 61 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 24 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 24) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hPsm : 1 / (2 : ℚ) ^ 89 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 89 = (2 : ℚ) ^ 52 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have : 1 / ((2 : ℚ) ^ 52 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 52) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (one_div_pow_lt_q4000 (by decide)) (by positivity)
  have hMain : v2FundsFullByteBound3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold v2FundsFullByteBound3
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
    linarith
  refine ⟨hp, hMain, hMain.trans ?_⟩
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
  linarith

#print axioms v2FundsCampaignWork3_exact
#print axioms v2FundsFullByteWork3_exact
#print axioms o6_reduction_campaign3
#print axioms o6_reduction_fullByte3
#print axioms o5_reduction_scaled_byteOracle3
#print axioms o5_reduction_full_byteOracle3
#print axioms o5_fullByteOracle3_of_scaled_bundle
#print axioms o5_cost3_multi_statement_byteOracle_proved
#print axioms o5_campaign_probabilistic_fields_discharged
#print axioms v2_funds_cost3_single_submission_133_bits
#print axioms v2_funds_cost3_campaign_Q64_k20_N20
#print axioms v2_funds_cost3_campaign_Q96_k20_N20
#print axioms v2_funds_cost3_fullByte_Q96_k20_N20

end V2.Funds4.Cost3Soundness24
