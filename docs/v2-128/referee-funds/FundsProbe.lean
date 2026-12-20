import funds.DoubleSpend
import funds.BoundedCollision
import funds.MerkleForest24
import funds.UtxoConservation24
import funds.TheoremA5V2
import funds.NonVacuityV2

/-!
# Independent Referee Probes for Aspis V2 Funds (`docs/v2-128/funds/*`)

Machine-checked probes accompanying `docs/v2-128/REFEREE-FUNDS.md`:
1. `probe_testOps24_collides`: exhibits an explicit `NotePreimage24` collision on `testOps24`,
   refuting the "collision-free `HashOps24`" description in `NonVacuityV2.lean:26`.
2. `probe_o3_is_modus_ponens`: confirms that Conclusion 2 of `theoremA5_V2` (`NativeVaultCustody24`
   at `afterState`) follows in one step from `o3_nativeVaultCustody` and `o3_initialVaults` alone.
3. `probe_t_unconstrained_at_campaign_budget`: confirms that `theoremA5_V2` accepts `t = 0`
   (making `epsP2Coll24 0 = 0`) even at `Q = 2^96, k = 2^20`, because `t` is not constrained by
   `Q, A, k`, or `events`.
4. `probe_nontrivial_with_rejected_double_spend`: constructs a nontrivial 4-tx scenario on real V2
   `SOL-withdrawal-fee37` parameters including a deposit, checkpoint, committed withdrawal payout,
   AND a 4th rejected double-spend transaction (`txCommitted = false`) reusing `v2Nullifier`, with
   injective `markerKey := id` and non-vacuous `o1_s3_uncommitted`.
5. `probe_epsP2Coll24_le_one` and `probe_bounds_*`: machine-checks exact rational upper bounds on
   `epsP2Coll24` and `v2FundsSoundBound` at single-submission, `Q = 2^64`, and V2 campaign
   (`Q = 2^96, k = 2^20`) budgets.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace V2.Funds.RefereeProbe

open V2.Sound
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds.TheoremA5V2
open V2.Funds.NonVacuityV2

/-! ## Probe 1: `testOps24` is not collision-free -/

theorem probe_testOps24_collides :
    ∃ p1 p2 : NotePreimage24, p1 ≠ p2 ∧ p1.commit testOps24 = p2.commit testOps24 := by
  let o1 : Digest24 := fun _ => 0
  let o2 : Digest24 := fun i => if i.val = 0 then 1 else 0
  let p1 : NotePreimage24 := ⟨o1, ⟨1, by decide⟩, 1, zeroDigest24⟩
  let p2 : NotePreimage24 := ⟨o2, ⟨1, by decide⟩, 1, zeroDigest24⟩
  refine ⟨p1, p2, ?_, ?_⟩
  · intro hEq
    have hO : o1 ⟨0, by decide⟩ = o2 ⟨0, by decide⟩ :=
      congrFun (congrArg NotePreimage24.owner hEq) ⟨0, by decide⟩
    have h01 : (0 : M24) = (1 : M24) := by simpa [o1, o2] using hO
    exact absurd h01 (by decide)
  · funext i
    fin_cases i <;> rfl

/-! ## Probe 2: Conclusion 2 (`NativeVaultCustody24`) is direct modus ponens from O3 -/

theorem probe_o3_is_modus_ponens
    {Ω State Key : Type}
    (initialState afterState : Ω → State)
    (vaultPoolOwned : State → Key → Prop)
    (vaultLamports : State → Key → Nat)
    (natives : List (NativeVaultSpec24 Key))
    (hPreserve : ∀ ω,
      NativeVaultCustody24 vaultPoolOwned vaultLamports natives (initialState ω) →
      NativeVaultCustody24 vaultPoolOwned vaultLamports natives (afterState ω))
    (hInit : ∀ ω, NativeVaultCustody24 vaultPoolOwned vaultLamports natives (initialState ω)) :
    ∀ ω, NativeVaultCustody24 vaultPoolOwned vaultLamports natives (afterState ω) :=
  fun ω => hPreserve ω (hInit ω)

/-! ## Probe 3: `t` in `theoremA5_V2` is unconstrained by `Q, A, k` -/

theorem probe_t_unconstrained_at_campaign_budget :
    ∃ (ops : HashOps24),
      unitProb.prob (TheoremA5V2Bad ops (fun _ => []) (fun _ _ => none)) ≤
        v2FundsSoundBound (2 ^ 96) 0 (2 ^ 20) 0 ∧
      epsP2Coll24 0 = 0 := by
  have hNoBreak : ¬ SeqPoseidon2Break24 testOps24 [] (fun _ => none) := by
    rintro (⟨p, hp, _⟩ | ⟨p, hp, _⟩ | ⟨s, hs, _⟩ | ⟨p, hp, _⟩)
    · simp [seqCompressInputs24, eventLeafPairs24] at hp
    · simp [seqNotePreimages24] at hp
    · simp [seqSpendSks24] at hs
    · simp [seqCompressInputs24, eventLeafPairs24] at hp
  have hObs : V2FundsOpenObligations unitProb testOps24 (2 ^ 96) 0 (2 ^ 20) 0
      (fun _ => ([] : List MockTx))
      (fun _ => ⟨false, v2VaultInitial⟩) (fun _ => ⟨false, v2VaultInitial⟩)
      MockTx.pre MockTx.post MockTx.pre MockTx.post
      (fun _ => true) (fun tx => [tx]) MockTx.pre MockTx.post MockTx.nf
      (fun s _ => s.nfOccupied = true) (fun _ => ())
      (fun _ _ => True) (fun s _ => s.vaultLamports) [v2NativeVault]
      (fun _ => []) (fun _ _ => none) :=
    { o1_txThread := fun _ => rfl
      o1_commAfter := fun _ _ h => nomatch h
      o1_commPreprocess := fun _ _ h => nomatch h
      o1_commThread := fun _ _ h => nomatch h
      o1_rootS1_pre := fun _ _ h => nomatch h
      o1_rootS1_post := fun _ _ h => nomatch h
      o1_rootS2 := fun _ _ h => nomatch h
      o1_s3_uncommitted := fun _ _ h => nomatch h
      o2_ledgerNullifiers_sub := fun _ _ => List.nodup_nil
      o3_nativeVaultCustody := fun _ h => h
      o3_initialVaults := fun _ nv hnv => by
        simp only [List.mem_singleton] at hnv; subst hnv
        exact ⟨trivial, by decide⟩
      o4_authenticAnchors := fun _ _ hi => by cases hi
      o5_extractionSound := by
        have hNoExt : ¬ ExtractionFailure24 testOps24 (fun _ => []) (fun _ _ => none) () := by
          rintro ⟨_, hi, _⟩; cases hi
        change (if ExtractionFailure24 testOps24 (fun _ => []) (fun _ _ => none) () then (1 : ℚ) else 0) ≤ _
        simp only [hNoExt, ↓reduceIte]
        unfold V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
        positivity
      o6_poseidon2Bound := by
        change (if SeqPoseidon2Break24 testOps24 [] (fun _ => none) then (1 : ℚ) else 0) ≤ _
        simp only [hNoBreak, ↓reduceIte]
        exact epsP2Coll24_nonneg 0 }
  have hMain := theoremA5_V2 unitProb testOps24 (2 ^ 96) 0 (2 ^ 20) 0
    (fun _ => ([] : List MockTx))
    (fun _ => ⟨false, v2VaultInitial⟩) (fun _ => ⟨false, v2VaultInitial⟩)
    MockTx.pre MockTx.post MockTx.pre MockTx.post
    (fun _ => true) (fun tx => [tx]) MockTx.pre MockTx.post MockTx.nf
    (fun s _ => s.nfOccupied = true) (fun _ => ())
    (fun _ _ => True) (fun s _ => s.vaultLamports) [v2NativeVault]
    (fun _ => []) (fun _ _ => none) hObs
  exact ⟨testOps24, hMain.2.2.2.1, epsP2Coll24_zero⟩

/-! ## Probe 4: Nontrivial 4-tx scenario WITH a rejected double spend and injective `markerKey` -/

structure RefState where
  spentSet : List Digest24
  vaultLamports : Nat

structure RefTx where
  pre : RefState
  post : RefState
  committed : Bool
  nf : Option Digest24

def refTxs (ops : HashOps24) : List RefTx :=
  let s0 : RefState := ⟨[], v2VaultInitial⟩
  let s1 : RefState := ⟨[v2Nullifier ops], v2VaultAfter⟩
  [ -- tx 0: deposit 1,000,000
    ⟨s0, s0, true, none⟩,
    -- tx 1: checkpoint
    ⟨s0, s0, true, none⟩,
    -- tx 2: committed ASQ2 withdrawal (250,000 + 37 fee, vault 1,003,890,897 -> 1,003,640,860)
    ⟨s0, s1, true, some (v2Nullifier ops)⟩,
    -- tx 3: REJECTED double-spend attempting to reuse `v2Nullifier ops` (rolled back: s1 -> s1)
    ⟨s1, s1, false, some (v2Nullifier ops)⟩ ]

def refNativeVault : NativeVaultSpec24 Digest24 where
  vaultKey := zeroDigest24
  rentMin := v2RentMin
  rentPos := by decide

theorem probe_nontrivial_with_rejected_double_spend
    (hNoBreak : ¬ SeqPoseidon2Break24 realPoseidon24Ops
      (v2Events realPoseidon24Ops) (v2ExtW realPoseidon24Ops)) :
    let ops := realPoseidon24Ops
    let ts := refTxs ops
    -- Transaction 3 is uncommitted (rejected double spend) with the same nullifier as tx 2
    ts.length = 4 ∧
    (ts[3]'(by decide)).committed = false ∧
    (ts[3]'(by decide)).nf = some (v2Nullifier ops) ∧
    -- Committed nullifiers contain only the single committed spend and are Nodup
    committedNullifiersMulti RefTx.committed (fun tx => [tx]) RefTx.nf ts = [v2Nullifier ops] ∧
    (committedNullifiersMulti RefTx.committed (fun tx => [tx]) RefTx.nf ts).Nodup ∧
    -- Exact UTXO conservation on the real V2 SOL-withdrawal-fee37 figures
    totalDeposited24 (v2Events ops) = 1000000 ∧
    totalWithdrawn24 (v2Events ops) = 250000 ∧
    totalFees24 (v2Events ops) = 37 ∧
    totalDeposited24 (v2Events ops) =
      totalWithdrawn24 (v2Events ops) + totalFees24 (v2Events ops) +
        unspentValue24 ops (v2Events ops) (v2ExtW ops) ∧
    -- Theorem A5-V2 probabilistic bound holds
    unitProb.prob (TheoremA5V2Bad ops (fun _ => v2Events ops) (fun _ => v2ExtW ops)) ≤
      v2FundsSoundBound 0 0 1 (2 ^ 38) := by
  let ops := realPoseidon24Ops
  let s0 : RefState := ⟨[], v2VaultInitial⟩
  let s1 : RefState := ⟨[v2Nullifier ops], v2VaultAfter⟩
  have hObs : V2FundsOpenObligations
      unitProb ops 0 0 1 (2 ^ 38)
      (fun _ => refTxs ops)
      (fun _ => s0)
      (fun _ => s1)
      RefTx.pre RefTx.post RefTx.pre RefTx.post
      RefTx.committed (fun tx => [tx]) RefTx.pre RefTx.post RefTx.nf
      (fun s k => k ∈ s.spentSet)
      id
      (fun _ _ => True)
      (fun s _ => s.vaultLamports)
      [refNativeVault]
      (fun _ => v2Events ops)
      (fun _ => v2ExtW ops) := by
    refine
      { o1_txThread := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
        o1_commAfter := fun _ _ _ _ => rfl
        o1_commPreprocess := fun _ _ _ _ _ h => h
        o1_commThread := fun _ _ _ _ => ⟨rfl, rfl⟩
        o1_rootS1_pre := by
          intro _ tx hMem hComm r hr n hn
          simp only [List.mem_singleton] at hr; subst hr
          simp only [refTxs, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;> simp at hComm hn ⊢
        o1_rootS1_post := by
          intro _ tx hMem hComm r hr n hn
          simp only [List.mem_singleton] at hr; subst hr
          simp only [refTxs, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl
          · simp at hn
          · simp at hn
          · simp at hn; subst hn; simp
          · simp at hComm
        o1_rootS2 := by
          intro _ tx hMem hComm r hr k hOcc
          simp only [List.mem_singleton] at hr; subst hr
          simp only [refTxs, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;> simp at hComm hOcc ⊢
        o1_s3_uncommitted := by
          intro _ tx hMem hUncomm k hOcc
          simp only [refTxs, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl
          · simp at hUncomm
          · simp at hUncomm
          · simp at hUncomm
          · exact hOcc
        o2_ledgerNullifiers_sub := by
          intro _ hNd
          have hEq : ledgerNullifiers24 (v2Events ops) =
              committedNullifiersMulti RefTx.committed (fun tx => [tx]) RefTx.nf (refTxs ops) := rfl
          rw [hEq]
          exact hNd
        o3_nativeVaultCustody := fun _ _ nv hnv => by
          simp only [List.mem_singleton] at hnv; subst hnv
          exact ⟨trivial, by decide⟩
        o3_initialVaults := fun _ nv hnv => by
          simp only [List.mem_singleton] at hnv; subst hnv
          exact ⟨trivial, by decide⟩
        o4_authenticAnchors := by
          intro _ i hi laneId pub hEv
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · simp [v2Events] at hEv
          · simp [v2Events] at hEv
          · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
            cases hEv
            refine ⟨1, by decide, v2LaneLeaves ops, rfl, rfl, ?_⟩
            intro lane leaf hLeaf
            by_cases hl : lane = 0
            · subst hl
              simp only [v2LaneLeaves, ↓reduceIte, List.mem_singleton] at hLeaf
              exact ⟨0, by decide, by simp [v2Events, LedgerEvent24.pairLeaf, v2DepositLeaf, v2InputComm, hLeaf]⟩
            · simp [v2LaneLeaves, hl] at hLeaf
        o5_extractionSound := by
          have hNoExt : ¬ ExtractionFailure24 ops (fun _ => v2Events ops) (fun _ => v2ExtW ops) () := by
            rintro ⟨i, hi, laneId, pub, hEv, hMiss⟩
            have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
              simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
            rcases hi3 with rfl | rfl | rfl
            · simp [v2Events] at hEv
            · simp [v2Events] at hEv
            · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
              cases hEv
              exact hMiss ⟨v2Witness ops, rfl, v2Witness_valid ops⟩
          change (if ExtractionFailure24 ops (fun _ => v2Events ops) (fun _ => v2ExtW ops) () then (1 : ℚ) else 0) ≤ _
          simp only [hNoExt, ↓reduceIte]
          unfold V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
          positivity
        o6_poseidon2Bound := by
          change (if SeqPoseidon2Break24 ops (v2Events ops) (v2ExtW ops) then (1 : ℚ) else 0) ≤ _
          have hNB : ¬ SeqPoseidon2Break24 ops (v2Events ops) (v2ExtW ops) := hNoBreak
          simp only [hNB, ↓reduceIte]
          exact epsP2Coll24_nonneg (2 ^ 38) }
  have hMain := theoremA5_V2 unitProb ops 0 0 1 (2 ^ 38)
    (fun _ => refTxs ops) (fun _ => s0) (fun _ => s1)
    RefTx.pre RefTx.post RefTx.pre RefTx.post
    RefTx.committed (fun tx => [tx]) RefTx.pre RefTx.post RefTx.nf
    (fun s k => k ∈ s.spentSet) id
    (fun _ _ => True) (fun s _ => s.vaultLamports) [refNativeVault]
    (fun _ => v2Events ops) (fun _ => v2ExtW ops) hObs
  have hNoExt : ¬ ExtractionFailure24 ops (fun _ => v2Events ops) (fun _ => v2ExtW ops) () := by
    rintro ⟨i, hi, laneId, pub, hEv, hMiss⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · simp [v2Events] at hEv
    · simp [v2Events] at hEv
    · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
      cases hEv
      exact hMiss ⟨v2Witness ops, rfl, v2Witness_valid ops⟩
  exact ⟨rfl, rfl, rfl, rfl, (hMain.1 ()).1, rfl, rfl, rfl,
    (hMain.2.2.1 () hNoExt hNoBreak).2.1, hMain.2.2.2.1⟩

/-! ## Probe 5: `epsP2Coll24` and `v2FundsSoundBound` exact rational bounds -/

theorem probe_epsP2Coll24_le_one (t : Nat) : epsP2Coll24 t ≤ 1 := by
  unfold epsP2Coll24
  split_ifs
  · exact min_le_left _ _
  · exact le_refl 1

theorem probe_epsP2Coll24_bounds :
    epsP2Coll24 (2 ^ 38) < (1 : ℚ) / 2 ^ 231 ∧
    epsP2Coll24 (2 ^ 64) < (1 : ℚ) / 2 ^ 179 ∧
    epsP2Coll24 (2 ^ 96) < (1 : ℚ) / 2 ^ 115 ∧
    epsP2Coll24 (2 ^ 108) < (1 : ℚ) / 2 ^ 91 := by
  unfold epsP2Coll24 P24
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rw [ite_eq_left (by norm_num)]
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [Nat.choose_two_right]
    norm_num)

theorem probe_v2FundsSoundBound_budgets :
    v2FundsSoundBound 0 0 1 (2 ^ 38) < (700001 / 1000000 : ℚ) * V2.Sound.unit133 ∧
    v2FundsSoundBound (2 ^ 64) 0 (2 ^ 20) (2 ^ 64) < (1 : ℚ) / 2 ^ 69 ∧
    v2FundsSoundBound (2 ^ 96) 0 (2 ^ 20) (2 ^ 96) < (1 : ℚ) / 2 ^ 37 := by
  have hP := probe_epsP2Coll24_bounds
  refine ⟨?_, ?_, ?_⟩
  · unfold v2FundsSoundBound V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
    rw [Nat.choose_two_right]
    have h1 := hP.1
    norm_num at h1 ⊢
    linarith
  · unfold v2FundsSoundBound V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
    rw [Nat.choose_two_right]
    have h2 := hP.2.1
    norm_num at h2 ⊢
    linarith
  · unfold v2FundsSoundBound V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
    rw [Nat.choose_two_right]
    have h3 := hP.2.2.1
    norm_num at h3 ⊢
    linarith

#print axioms probe_testOps24_collides
#print axioms probe_o3_is_modus_ponens
#print axioms probe_t_unconstrained_at_campaign_budget
#print axioms probe_nontrivial_with_rejected_double_spend
#print axioms probe_epsP2Coll24_le_one
#print axioms probe_epsP2Coll24_bounds
#print axioms probe_v2FundsSoundBound_budgets

-- Re-verify headline funds axioms independently
#print axioms V2.Funds.TheoremA5V2.v2FundsSoundBound_single_lt
#print axioms V2.Funds.TheoremA5V2.theoremA5_V2
#print axioms V2.Funds.NonVacuityV2.nonvacuity_theoremA5_V2_realPoseidon24
#print axioms V2.Funds.NonVacuityV2.nonvacuity_theoremA5_V2_unconditional

end V2.Funds.RefereeProbe
end
