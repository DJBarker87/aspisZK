import Receipt8
import Plugin8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.ProverRefine5.End
open f5w24_prover aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def columnMatches (dom : Slice U8) (xs : List ℕ) := ∀ j : Fin 1024, j ≠ 0 → j ≠ 1023 →
  let r : U32 := UScalar.ofNatCore j.val (by change j.val < 2^32; omega)
  Matches xs (j.val-1) (sha256Real (fRowKey0 (columnSeed dom) r))

/-- Only equality of the interior SHA-256 replies to recorded bytes.
All first and last replies are checked independently. -/
structure Interior : Prop where
  legacy : ∀ j : U64, 0 < j.val → j.val < 2668 →
    Matches Record.legacy (j.val-1) (blockAt j)
  noise : ∀ k : ℕ, 0 < k → k < 8245 →
    Matches Record.noise (k-1) (sha256Real (traceNoiseKey (salt 126#u8) k))
  d : columnMatches maskDDomain Record.d
  h1 : columnMatches h1PadDom Record.h1
  h2 : columnMatches h2PadDom Record.h2

private theorem accepted_word {d : ℕ} {b : Block} (eq : bytes b.val = unpack d)
    {j : Fin 8} (ok : wordOK d j) : (blockLowWords b j).val < p := by
  change RO.Exchange.Payload.word (bytes b.val) (4*j.val) % 2^31 < p
  rw [eq]
  exact ok

theorem legacy_reads (h : Interior) :
    ∃ s, SeedExpander.new alg () (blockOfBytes maskSeedBytes) = .ok s ∧
      Reads 21345 s ⟨(),blockOfBytes maskSeedBytes,2669#u64,blockOfBytes expandEndBytes,1#usize⟩ := by
  apply expansion
  intro j lo hi
  obtain ⟨d,eq,ok⟩ := match_test Record.legacy_ok (h.legacy j lo hi)
  intro i
  exact accepted_word eq (ok i)

theorem noise_draws (h : Interior) :
    ∃ ms, rustRunningSeq sha256Real (salt 126#u8) 8246 0 = some (ms,8246) := by
  apply running
  intro k lo hi
  obtain ⟨d,eq,ok⟩ := match_test Record.noise_ok (h.noise k lo hi)
  exact accepted_word (j := 0) eq ok

theorem from_column {xs : List ℕ} {dom : Slice U8} (valid : Valid fieldOK xs 1022)
    (edges : accepts (columnSeed dom) 0 ∧ accepts (columnSeed dom) 1023)
    (h : columnMatches dom xs) : drawn dom := by
  apply column_ok _ edges
  intro j lo hi
  obtain ⟨d,eq,ok⟩ := match_test valid (h j lo hi)
  unfold accepts value
  dsimp only
  rw [eq]
  exact ok

theorem column_draws (h : Interior) : drawn maskDDomain ∧ drawn h1PadDom ∧ drawn h2PadDom :=
  ⟨from_column Record.d_ok d_edges h.d,from_column Record.h1_ok h1_edges h.h1,
   from_column Record.h2_ok h2_edges h.h2⟩

/-- The recorded draw reply equations replace four sampler premises. -/
theorem recorded_attempt (contracts : Pinned) (h : Interior)
    (hterm : TerminalF5W24Spec stmt (terminal statement))
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy
      { statement_digest := digest0, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr))
    (a : SumIn) (reached : sumCall contracts.toContracts = .ok (.Ok a))
    (permD : ∀ j : Fin 1024, a.dc.val[j.val]'(by rw [a.dc.property]; exact j.isLt) =
      a.cols.d.val[(Payment.swapDigits j).val]'(by rw [a.cols.d.property]; exact (Payment.swapDigits j).isLt))
    (rows : ∀ r j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) r j = 0)
    (sums : ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)
    (rep : ReplayAt alg stmt () (replayCall contracts.toContracts)) :
    ∃ res, attempt stmt (trace recovered) master (lo contracts.toContracts) (hi contracts.toContracts) 0#u8 = .ok res ∧
      (res = .Err .Rejected ∨ res = .Err .Transcript ∨
       ∃ proof ranks, res = .Ok (proof,ranks) ∧ layout proof) := by
  rw [first_attempt contracts]
  obtain ⟨ms,hs⟩ := noise_draws h
  obtain ⟨d,h1,h2⟩ := column_draws h
  exact withdrawal contracts.toContracts hterm mat pr run ms 8246 hs d h1 h2 a reached permD rows sums rep

#print axioms legacy_reads
#print axioms noise_draws
#print axioms from_column
#print axioms column_draws
#print axioms recorded_attempt
end
end V2.Prover8
