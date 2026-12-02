import CompilerRowPoseidonBlock25
import EndpointRead9
import AcceptedPathStorage
import PartsRead
import ScheduleInventory9
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem leadPair_congr25 (pre pre' ab ab' c0 c1 : Nat → Nat)
    (hp : ∀ j, j < 16 → pre j = pre' j) (ha : ∀ j, j < 16 → ab j = ab' j) (i : Nat) (hi : i < 16) :
    leadPair25 pre ab c0 c1 i = leadPair25 pre' ab' c0 c1 i := by
  unfold leadPair25
  apply fullRound_congr25 _ _ _ _ i hi
  intro j hj
  apply fullRound_congr25 _ _ _ _ j hj
  intro l hl
  apply extLin_congr25 _ _ _ l hl
  intro m hm
  unfold absIn25
  by_cases h8 : m < 8
  · rw [if_pos h8, if_pos h8, hp m hm, ha m hm]
  · rw [if_neg h8, if_neg h8, hp m hm]

theorem rpair_congr25 (s s' : Nat → Nat) (h : ∀ j, j < 16 → s j = s' j) (t i : Nat) (hi : i < 16) :
    rpair25 s t i = rpair25 s' t i := by
  unfold rpair25
  apply applyRound_congr25 _ _ _ _ i hi
  intro j hj
  exact applyRound_congr25 _ _ h _ j hj

/-- The eleven round rows of one written block, in the form the verifier's Poseidon constraint reads. -/
def PoseidonBlockRows25 (blk : Array U32 256#usize) : Prop :=
  (∀ k, k < 16 → (blk[16 + k]!).val = leadPair25 (fun j => (blk[j]!).val) (fun j => (blk[192 + j]!).val)
      (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) k) ∧
  ∀ t, 1 ≤ t → t < 11 → ∀ k, k < 16 →
    (blk[(t + 1) * 16 + k]!).val = rpair25 (fun j => (blk[t * 16 + j]!).val) t k

theorem block_poseidon_rows25 (platform : I1.PlatformWord64) w p h blk
    (hc : rust_writer_chain w p h = ok blk) : PoseidonBlockRows25 blk := by
  obtain ⟨pre, ab, rounds, hperm, hw⟩ := writer_chain_perm25 w p h blk hc
  have rd := write_block_read25 platform pre ab rounds blk hw
  have pv := perm_rounds_val25 platform pre ab rounds hperm
  refine ⟨?_, ?_⟩
  · intro k hk
    have e := rd.2.2 0 k (by omega) hk
    rw [show (0 + 1) * 16 + k = 16 + k from by omega] at e
    rw [e, pv.1 k hk]
    apply leadPair_congr25 _ _ _ _ _ _ _ _ k hk
    · intro j hj
      unfold st25
      rw [(rd.1 j hj)]
    · intro j hj
      unfold st25
      rw [(rd.2.1 j hj)]
  · intro t ht1 ht2 k hk
    have e := rd.2.2 t k ht2 hk
    rw [e, pv.2 t ht1 ht2 k hk]
    apply rpair_congr25 _ _ _ t k hk
    intro j hj
    unfold st25
    have e2 := rd.2.2 (t - 1) j (by omega) hj
    rw [show (t - 1 + 1) * 16 + j = t * 16 + j from by
      have : t - 1 + 1 = t := by omega
      rw [this]] at e2
    rw [e2]

/-- Poseidon rows of the compiler's bank, block by block (rows 16n .. 16n+15 of the registry bank). -/
def PoseidonRows25 (c : I1.Compilation) : Prop :=
  ∀ n, n < 57 →
    (∀ k, k < 16 → (bankWord9 c k (16 * n + 1)).val = leadPair25 (fun j => (bankWord9 c j (16 * n)).val)
        (fun j => (bankWord9 c j (16 * n + 12)).val)
        (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) k) ∧
    ∀ t, 1 ≤ t → t < 11 → ∀ k, k < 16 →
      (bankWord9 c k (16 * n + (t + 1))).val = rpair25 (fun j => (bankWord9 c j (16 * n + t)).val) t k

theorem poseidon_rows_of_storage25 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hst : CompilationStorage c) : PoseidonRows25 c := by
  obtain ⟨w, p, hs⟩ := hst
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  intro n hn
  have hbl := block_poseidon_rows25 platform w p (usizen9 n) _ (by
    have := hblk (usizen9 n) (by rw [usizen9_val n (by omega)]; omega)
    rw [usizen9_val n (by omega)] at this
    exact this)
  have bw : ∀ col j, col < 16 → j < 16 → (bankWord9 c col (16 * n + j)).val =
      ((pt.blocks.val[n]!)[j * 16 + col]!).val := by
    intro col j hc hj
    rw [block_bank_word9 platform c w p pt hs hpt col (16 * n + j) hc (by omega)]
    have d : (16 * n + j) / 16 = n := by omega
    have m : (16 * n + j) % 16 = j := by omega
    rw [d, m]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [bw k 1 hk (by omega), show 1 * 16 + k = 16 + k from by omega, hbl.1 k hk]
    apply leadPair_congr25 _ _ _ _ _ _ _ _ k hk
    · intro j hj
      have := bw j 0 hj (by omega)
      rw [show 0 * 16 + j = j from by omega, Nat.add_zero] at this
      exact this.symm
    · intro j hj
      have := bw j 12 hj (by omega)
      rw [show 12 * 16 + j = 192 + j from by omega] at this
      exact this.symm
  · intro t ht1 ht2 k hk
    rw [bw k (t + 1) hk (by omega), show (t + 1) * 16 + k = (t + 1) * 16 + k from rfl, hbl.2 t ht1 ht2 k hk]
    apply rpair_congr25 _ _ _ t k hk
    intro j hj
    have := bw j t hj (by omega)
    exact this.symm

#print axioms poseidon_rows_of_storage25
end I2
