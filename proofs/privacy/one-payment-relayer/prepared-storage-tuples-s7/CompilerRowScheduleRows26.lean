import CompilerRowScheduleSponge26
import VariantStorage12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1 pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem zero_kind_false26 (std : StdRangeInclusiveContains) (p : RP) (h : Usize)
    (hz : (27 ≤ h.val ∧ h.val ≤ 29) → p.transfer = true) : zero_kind p h = ok false := by
  apply (zero_kind_false_boundary p h).mpr
  cases ht : p.transfer
  · right
    refine ⟨rfl, ?_⟩
    rw [inclusiveRow_draft std]
    have hn : ¬((27#usize) ≤ h ∧ h ≤ 29#usize) := by
      change ¬(27 ≤ h.val ∧ h.val ≤ 29)
      intro hh
      have := hz hh
      rw [ht] at this
      exact Bool.false_ne_true this
    simp only [hn, decide_false]
  · left; rfl

/-- First-row lanes of a block that starts a sponge. -/
theorem first_pre26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) w p (h : Usize) block D L
    (hspec : (h.val = 0 ∧ D = 1095958529#u32 ∧ L = 8#u32) ∨
      ((h.val = 1 ∨ h.val = 27 ∨ h.val = 30) ∧ D = 1095958531#u32 ∧ L = 18#u32) ∨
      (h.val = 25 ∧ D = 1095958530#u32 ∧ L = 16#u32))
    (htr : h.val = 27 → p.transfer = true)
    (hw : rust_writer_chain w p h = ok block) :
    ∀ k, k < 16 → block[k]! = if k = 8 then D else if k = 9 then L else 0#u32 := by
  have hk : node_kind h = ok false := carry_node_false12 std h (by omega)
  have hz : zero_kind p h = ok false := zero_kind_false26 std p h (fun hh => htr (by omega))
  obtain ⟨pre, chunk, len, ab, hpre, _, _, hb, _⟩ := writer_sponge_full26 platform w p h block hk hz hw
  intro k hk'
  rw [hb k hk']
  exact sponge_pre_first26 w p h pre D L hpre hspec k hk'

/-- The absorb row of a sponge block: lanes beyond the chunk length (2 for blocks 3, 29, 32, else 8) are zero. -/
theorem absorb_zero26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) w p (h : Usize) block
    (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 32))
    (htr : (27 ≤ h.val ∧ h.val ≤ 29) → p.transfer = true)
    (hw : rust_writer_chain w p h = ok block) :
    ∀ k, k < 16 → (8 ≤ k ∨ ((h.val = 3 ∨ h.val = 29 ∨ h.val = 32) ∧ 2 ≤ k)) → block[192 + k]! = 0#u32 := by
  have hk : node_kind h = ok false := carry_node_false12 std h hh
  have hz : zero_kind p h = ok false := zero_kind_false26 std p h htr
  obtain ⟨pre, chunk, len, ab, _, hlen, hab, _, hb⟩ := writer_sponge_full26 platform w p h block hk hz hw
  intro k hk' hc
  rw [hb k hk']
  apply sponge_absorb_zero26 platform chunk len ab hab k hk'
  by_cases h2 : h.val = 3 ∨ h.val = 29 ∨ h.val = 32
  · rw [sclen_two26 h h2] at hlen
    have : len = 2#usize := (Result.ok_injective hlen).symm
    subst this
    rcases hc with hc | hc
    · exact Or.inr hc
    · left; exact hc.2
  · have n3 : h.val ≠ 3 := fun e => h2 (Or.inl e)
    have n29 : h.val ≠ 29 := fun e => h2 (Or.inr (Or.inl e))
    have n32 : h.val ≠ 32 := fun e => h2 (Or.inr (Or.inr e))
    rcases hc with hc | hc
    · exact Or.inr hc
    · exact absurd hc.1 h2

/-- A zero block (withdrawal, kinds 27..29): its first row and its absorb row are zero. -/
theorem zero_block26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) w p (h : Usize) block
    (hh : 27 ≤ h.val ∧ h.val ≤ 29) (ht : p.transfer = false)
    (hw : rust_writer_chain w p h = ok block) :
    (∀ k, k < 16 → block[k]! = 0#u32) ∧ (∀ k, k < 16 → block[192 + k]! = 0#u32) :=
  writer_zero_full26 platform w p h block (carry_node_false12 std h (by omega))
    (zero_kind_true26 std p h ht hh) hw

def PreRow26 (c : I1.Compilation) (n : Nat) (D L : U32) : Prop :=
  ∀ k, k < 16 → bankWord9 c k (16 * n) = if k = 8 then D else if k = 9 then L else 0#u32

def FirstSpec26 (tr : Bool) (n : Nat) (D L : U32) : Prop :=
  (n = 0 ∧ D = 1095958529#u32 ∧ L = 8#u32) ∨
  ((n = 1 ∨ n = 30 ∨ (n = 27 ∧ tr = true)) ∧ D = 1095958531#u32 ∧ L = 18#u32) ∨
  (n = 25 ∧ D = 1095958530#u32 ∧ L = 16#u32)

def EightSet26 (tr : Bool) (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (tr = true ∧ (n = 27 ∨ n = 28))

def TwoSet26 (tr : Bool) (n : Nat) : Prop := n = 3 ∨ n = 32 ∨ (tr = true ∧ n = 29)

/-- Cell facts of the sponge, zero and absorb rows of the compiled blocks (the schedule lanes' witness side). -/
def SchedBank26 (c : I1.Compilation) (tr : Bool) : Prop :=
  (∀ n D L, FirstSpec26 tr n D L → PreRow26 c n D L) ∧
  (tr = false → ∀ n, 27 ≤ n → n ≤ 29 →
    ∀ k, k < 16 → bankWord9 c k (16 * n) = 0#u32 ∧ bankWord9 c k (16 * n + 12) = 0#u32) ∧
  (∀ n, EightSet26 tr n → ∀ k, 8 ≤ k → k < 16 → bankWord9 c k (16 * n + 12) = 0#u32) ∧
  (∀ n, TwoSet26 tr n → ∀ k, 2 ≤ k → k < 16 → bankWord9 c k (16 * n + 12) = 0#u32)

theorem sched_bank_of_storage26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) w p
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1) :
    SchedBank26 c p.transfer := by
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  have bw : ∀ n, n < 57 → ∀ col j, col < 16 → j < 16 →
      bankWord9 c col (16 * n + j) = (pt.blocks.val[n]!)[j * 16 + col]! := by
    intro n hn col j hc hj
    rw [block_bank_word9 platform c w p pt hs hpt col (16 * n + j) hc (by omega)]
    have d : (16 * n + j) / 16 = n := by omega
    have m : (16 * n + j) % 16 = j := by omega
    rw [d, m]
  have wr : ∀ n, n < 57 → rust_writer_chain w p (usizen9 n) = ok pt.blocks.val[n]! := by
    intro n hn
    have := hblk (usizen9 n) (by rw [usizen9_val n (by omega)]; omega)
    rwa [usizen9_val n (by omega)] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n D L hf k hk
    have hn : n < 57 := by unfold FirstSpec26 at hf; omega
    have hv := usizen9_val n (by omega)
    have f := first_pre26 std platform w p (usizen9 n) _ D L
      (by rw [hv]; unfold FirstSpec26 at hf
          rcases hf with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c⟩
          · refine Or.inr (Or.inl ⟨?_, b, c⟩)
            rcases a with a | a | a
            · exact Or.inl a
            · exact Or.inr (Or.inr a)
            · exact Or.inr (Or.inl a.1)
          · exact Or.inr (Or.inr ⟨a, b, c⟩))
      (by rw [hv]; intro h27; unfold FirstSpec26 at hf
          rcases hf with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
          · omega
          · rcases a with a | a | a
            · omega
            · omega
            · exact a.2
          · omega)
      (wr n hn)
    have := bw n hn k 0 (by omega) (by omega)
    rw [show 16 * n + 0 = 16 * n from rfl, show 0 * 16 + k = k from by omega] at this
    rw [this]
    exact f k hk
  · intro ht n h1 h2 k hk
    have hv := usizen9_val n (by omega)
    have z := zero_block26 std platform w p (usizen9 n) _ (by rw [hv]; omega) ht (wr n (by omega))
    constructor
    · have := bw n (by omega) k 0 (by omega) (by omega)
      rw [show 16 * n + 0 = 16 * n from rfl, show 0 * 16 + k = k from by omega] at this
      rw [this]; exact z.1 k hk
    · have := bw n (by omega) k 12 (by omega) (by omega)
      rw [show 12 * 16 + k = 192 + k from by omega] at this
      rw [this]; exact z.2 k hk
  · intro n hn k h1 h2
    have hn' : n < 57 := by unfold EightSet26 at hn; omega
    have hv := usizen9_val n (by omega)
    have z := absorb_zero26 std platform w p (usizen9 n) _
      (by rw [hv]; unfold EightSet26 at hn; omega)
      (by rw [hv]; intro h27; unfold EightSet26 at hn
          rcases hn with a | a | a | a | a | a | a | a
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact a.1)
      (wr n hn')
    have := bw n hn' k 12 (by omega) (by omega)
    rw [show 12 * 16 + k = 192 + k from by omega] at this
    rw [this]
    exact z k h2 (Or.inl h1)
  · intro n hn k h1 h2
    have hn' : n < 57 := by unfold TwoSet26 at hn; omega
    have hv := usizen9_val n (by omega)
    have z := absorb_zero26 std platform w p (usizen9 n) _
      (by rw [hv]; unfold TwoSet26 at hn; omega)
      (by rw [hv]; intro h27; unfold TwoSet26 at hn
          rcases hn with a | a | a
          · omega
          · omega
          · exact a.1)
      (wr n hn')
    have := bw n hn' k 12 (by omega) (by omega)
    rw [show 12 * 16 + k = 192 + k from by omega] at this
    rw [this]
    exact z k h2 (Or.inr ⟨by rw [hv]; unfold TwoSet26 at hn; omega, h1⟩)

/-- The schedule bank facts of a successful compile return, with the compile's own variant tag. -/
def SchedFacts26 (c : I1.Compilation) : Prop :=
  ∃ tr : Bool, c.trace.variant = (if tr then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧ SchedBank26 c tr

theorem sched_facts_of_variant_storage26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) (hv : VariantStorage12 c) :
    SchedFacts26 c := by
  obtain ⟨w, p, hs, hvar⟩ := hv
  exact ⟨p.transfer, hvar, sched_bank_of_storage26 std platform c w p hs⟩

theorem sched_facts_transfer26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    SchedFacts26 c :=
  sched_facts_of_variant_storage26 std platform c (transfer_variant_storage12 p w ctx s c h)

theorem sched_facts_withdrawal26 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    SchedFacts26 c :=
  sched_facts_of_variant_storage26 std platform c (withdrawal_variant_storage12 p w ctx s c h)

#print axioms sched_facts_transfer26
#print axioms sched_facts_withdrawal26
end I2
