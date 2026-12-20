import E2ETheoremAStatement
import E2EHarvestLaw
import E2EVerifierSoundness
import E2ECostKBound

/-!
# E2ETheoremAShaAccounting — Shared SHA-256 Query Counter (Adversary + Pool + Verifier)

Discharges census E2E-ASSEMBLY finding 4 (Pool-side SHA-256 accounting, C9 / T10) for Theorem A
using the proved Pool SHA-256 cost lemmas (`E2EPortHNightMarkerSha`, `E2EPortHNightDeliverySha`,
`E2EPortHNightShaWrappers`, `E2EPortHNightPrepareSha`, `E2EPortHNightCanonicalCampaign`,
`E2EPortHNightCanonicalBudget`) and connects the shared counter directly to the released Rust
verifier soundness theorem (`AspisBlitzRustClean.rust_campaign_soundness_final`) and its
absorbed-kappa form (`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`).

Results proved here:
1. `campaign_sha_exact_breakdown`: for every oracle `H`, the canonical interactive campaign's
   total SHA-256 query count `(eval H driver).1.length` equals the exact sum
   `ownShaQueries + poolShaQueries + verifierShaQueries`, where
   - `poolShaQueries ≤ 2 * kP` (Pool's `markerSeed` and `requireDelivery` SHA-256 calls on
     adversary-chosen inputs, at most 2 per Pool call),
   - `verifierShaQueries ≤ 1585 * kV` (at most 1,585 per reached verifier invocation), and
   - `(eval H driver).1.length ≤ ownShaQueries + 2 * kP + 1585 * kV`.
2. `replay_adversary_budget_of_shared_counter` and `replay_adversary_budget_of_decomposed_counts`:
   translate either the single shared budget `(eval H driver).1.length ≤ Q` or the decomposed
   budgets `(Q_own, kP, kV)` into `ownReads V id adv H k [] [] ≤ Q` for `replayAdversary`.
3. `badExtract_bound_final_of_shared_sha` and `badExtract_bound_d4_of_shared_sha`:
   apply `AspisBlitzRustClean.rust_campaign_soundness_final` and
   `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` on `campaignMass (domV D d adv k) g`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G3
open AspisE2E.DriverReplay (project driver_budget)

attribute [local instance] Classical.propDecidable

/-! ## 1. Exact additive decomposition of the shared SHA-256 counter -/

private theorem canonical_frames_exact_split {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (frames : List (ShaFrame R))
    (exactReads : ∀ f ∈ frames, f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    let ownQ := (frames.map (fun f => f.own.length)).sum
    let poolQ := (frames.map (fun f => (f.call.poolHistory H).length)).sum
    let verQ := (frames.map (fun f => (f.verifierHistory H).length)).sum
    let kP := (frames.map (fun f => f.call.isPool.toNat)).sum
    (frames.flatMap (fun f => f.own ++ f.syscalls)).length = ownQ + poolQ + verQ ∧
      poolQ ≤ 2 * kP := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have tail := ih (fun g hg => exactReads g (List.mem_cons_of_mem f hg))
    obtain ⟨v, cut, p, _⟩ := (ShaCall.canonicalProgram_spec dc lc H f.call).2
    have split : f.syscalls = f.call.poolHistory H ++ v :=
      (exactReads f (List.mem_cons_self ..)).trans cut
    have suffix : f.verifierHistory H = v := by
      rw [ShaFrame.verifierHistory, split, List.drop_left]
    dsimp only at tail ⊢
    simp only [List.flatMap_cons, List.length_append, split, suffix,
      List.map_cons, List.sum_cons, Nat.mul_add]
    exact ⟨by omega, Nat.add_le_add p tail.2⟩

private theorem verifier_reads_le_invocations {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (frames : List (ShaFrame R))
    (exactReads : ∀ f ∈ frames, f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    (frames.map (fun f => (f.verifierHistory H).length)).sum ≤
      1585 * (frames.map (ShaFrame.verifierInvocations dc lc H)).sum := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have tail := ih (fun g hg => exactReads g (List.mem_cons_of_mem f hg))
    obtain ⟨v, cut, _, bound⟩ := (ShaCall.canonicalProgram_spec dc lc H f.call).2
    have split : f.syscalls = f.call.poolHistory H ++ v :=
      (exactReads f (List.mem_cons_self ..)).trans cut
    have suffix : f.verifierHistory H = v := by
      rw [ShaFrame.verifierHistory, split, List.drop_left]
    have hHead : (f.verifierHistory H).length ≤ 1585 * f.verifierInvocations dc lc H := by
      by_cases hReach : f.call.reachesVerifier dc lc H
      · rw [ShaFrame.verifierInvocations, ite_eq_left hReach, Nat.mul_one, suffix]
        exact bound
      · have hEmpty : f.verifierHistory H = [] := by
          rw [ShaFrame.verifierHistory, exactReads f (List.mem_cons_self ..)]
          exact canonical_no_reached_reads dc lc H f.call hReach
        rw [hEmpty]; simp
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add hHead tail

/-- **Exact Shared SHA-256 Query Breakdown (`campaign_sha_exact_breakdown`)**:
For every oracle `H` and every adaptive interactive campaign
`driver := canonicalShaCampaign dc lc select step n state []`:
1. `(eval H driver).1.length = ownShaQueries + poolShaQueries + verifierShaQueries` (one shared
   counter covering the adversary's own SHA-256 queries, the Pool's SHA-256 queries on
   adversary-chosen inputs, and the verifier's SHA-256 queries).
2. `poolShaQueries ≤ 2 * kP` (Pool's `markerSeed` + `requireDelivery` SHA-256 calls).
3. `verifierShaQueries ≤ 1585 * kV` (verifier SHA-256 calls per reached invocation).
4. `(eval H driver).1.length ≤ ownShaQueries + 2 * kP + 1585 * kV`. -/
theorem campaign_sha_exact_breakdown {R S : Type}
    (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) :
    let run := eval H (canonicalShaCampaign dc lc select step n state [])
    let ownQ := (run.2.map (fun f => f.own.length)).sum
    let poolQ := (run.2.map (fun f => (f.call.poolHistory H).length)).sum
    let verQ := (run.2.map (fun f => (f.verifierHistory H).length)).sum
    let kP := (run.2.map (fun f => f.call.isPool.toNat)).sum
    let kV := (run.2.map (ShaFrame.verifierInvocations dc lc H)).sum
    run.1.length = ownQ + poolQ + verQ ∧
    poolQ ≤ 2 * kP ∧
    verQ ≤ 1585 * kV ∧
    run.1.length ≤ ownQ + 2 * kP + 1585 * kV := by
  intro run ownQ poolQ verQ kP kV
  obtain ⟨_, hChron, hRows⟩ := canonicalShaCampaign_trace dc lc select step H n state []
  have hExact : ∀ f ∈ run.2, f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1 :=
    fun f hf => (hRows f hf).2
  obtain ⟨hSum, hPool⟩ := canonical_frames_exact_split dc lc H run.2 hExact
  have hVer := verifier_reads_le_invocations dc lc H run.2 hExact
  have hLen : run.1.length = ownQ + poolQ + verQ := by
    rw [hChron]; exact hSum
  exact ⟨hLen, hPool, hVer, by omega⟩

/-! ## 2. Budget transport to `replayAdversary` and Rust verifier soundness -/

/-- A single shared SHA-256 query bound `(eval H driver).1.length ≤ Q` (covering adversary own
queries, Pool SHA-256 queries, and verifier SHA-256 queries) implies `ownReads V id adv H k [] [] ≤ Q`
for `replayAdversary`. -/
theorem replay_adversary_budget_of_shared_counter {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (hSha : ∀ H, (eval H (canonicalShaCampaign dc lc select step n state [])).1.length ≤ Q) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q := by
  intro driver contexts adv H V
  exact driver_budget driver contexts padding k Q H (hSha H) V

/-- Decomposed SHA-256 budget: adversary own queries `≤ Q_own`, Pool calls `≤ kP` (each charged
2 Pool SHA-256 queries), and reached verifier invocations `≤ kV` (each charged 1,585 SHA-256
queries) yield the single shared counter bound `≤ Q_own + 2 * kP + 1585 * kV`. -/
theorem shared_sha_budget_of_decomposed {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (Q_own kP kV : Nat)
    (hCaps : ∀ H,
      let fs := (eval H (canonicalShaCampaign dc lc select step n state [])).2
      (fs.map (fun f => f.own.length)).sum ≤ Q_own ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV) :
    ∀ H, (eval H (canonicalShaCampaign dc lc select step n state [])).1.length ≤
      Q_own + 2 * kP + 1585 * kV := by
  intro H
  obtain ⟨hOwn, hPool, hVer⟩ := hCaps H
  have hCost := (campaign_sha_exact_breakdown dc lc select step H n state).2.2.2
  omega

/-- Released Rust verifier soundness (`AspisBlitzRustClean.rust_campaign_soundness_final`)
transferred to `campaignMass (domV D d adv k) g (BadExtractV D d adv k)` under the single shared
SHA-256 counter `Q`. -/
theorem badExtract_bound_final_of_shared_sha {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat) (hk : 1 ≤ k)
    (hSha : ∀ H, (eval H (canonicalShaCampaign dc lc select step n state [])).1.length ≤ Q)
    (g : Bytes → State) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    campaignMass (domV D d adv k) g (BadExtractV D d adv k) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  intro driver contexts adv
  rw [campaignMass_eq_rustCampaignMass D d adv k g]
  exact AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve
    adv k Q hk (replay_adversary_budget_of_shared_counter dc lc select step n state padding Q k hSha) g

/-- Absorbed-kappa Rust verifier soundness (`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`)
transferred to `campaignMass (domV D d adv k) g (BadExtractV D d adv k)` under the single shared
SHA-256 counter `Q`. -/
theorem badExtract_bound_d4_of_shared_sha {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat) (hk : 1 ≤ k)
    (hSha : ∀ H, (eval H (canonicalShaCampaign dc lc select step n state [])).1.length ≤ Q)
    (g : Bytes → State) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    campaignMass (domV D d adv k) g (BadExtractV D d adv k) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  intro driver contexts adv
  rw [campaignMass_eq_rustCampaignMass D d adv k g]
  exact AspisE2E.Verifier.rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve
    adv k Q hk (replay_adversary_budget_of_shared_counter dc lc select step n state padding Q k hSha) g

#print axioms campaign_sha_exact_breakdown
#print axioms replay_adversary_budget_of_shared_counter
#print axioms shared_sha_budget_of_decomposed
#print axioms badExtract_bound_final_of_shared_sha
#print axioms badExtract_bound_d4_of_shared_sha

end AspisE2E.TheoremA
