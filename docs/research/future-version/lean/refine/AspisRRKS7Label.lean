import AspisRRKS7Expect
import AspisRRKS6Cap

/-! RR-KS round 7, step 1b: the weight of a verifier node read by the digest byte it reads, and
its mean over a fresh oracle answer.

A verifier node read is `0x12 || left || right` (65 bytes).  One child is the running digest, an
oracle answer, and the other is a sibling or a second digest.

* `node_weight_le`: for every children `c` and table `T`, the weight a read of `nodeInput c` adds
  to `decoderFirstWeight` (`charge40` when `decFinal` decodes the frame, else `0`) is at most
  `labelCap (c 1 0)` (`capMax` for label 191, `capMax / 8` for the other labels `161 .. 199`, `0`
  otherwise) AND at most `capMax` when `c 0 31 = 0` (`0` otherwise).  Both follow from `node_class`
  (round 5), `node_charge_le` and `rowCap_le_eighth` (round 6).
* `mean_labelCap`: the mean of `labelCap (a 0)` over a uniform digest `a` is `(23 / 1024) * capMax`
  (`1 + 38/8` weighted units over 256 byte values); `mean_zeroCap`: the mean of the left-child
  condition over a uniform digest is `capMax / 256`.
* `expW`, `expW_done`, `expW_cached`, `expW_fresh`: the expected trace weight of a program as a
  recursion on its first read (generic in the decoder and the charge).
* `fresh_right_expect`, `fresh_left_expect`: if a read at a FRESH address `y` is followed by a node
  read whose right (left) child is the answer, the expected weight of the pair, with an arbitrary
  continuation bounded by `B` at every table, is at most the weight of `y` plus
  `(23/1024) * capMax` (`capMax / 256`) plus `B`.

The freshness hypothesis `T y = none` is what these statements need; for an answer the attacker has
read before (`T y = some a`) the table fixes the byte and `expW_cached` gives no averaging.
Generic and local lemmas: nothing here says what the verifier reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisPerStep.WeightedFirstRead
open AspisRR.RoundKS6

/-- The cap of a decoded node start by its label byte. -/
def labelCap (b : Nat) : ℚ :=
  if b = 191 then capMax else if 161 ≤ b ∧ b ≤ 199 then capMax / 8 else 0

/-- The cap of a decoded node start by the last byte of its left child. -/
def zeroCap (z : Nat) : ℚ := if z = 0 then capMax else 0

/-- The weights `1` at label 191 and `1/8` at the other labels `161 .. 199`. -/
def gLabel (n : Nat) : ℚ := if n = 191 then 1 else if 161 ≤ n ∧ n ≤ 199 then 1 / 8 else 0

def gZero (n : Nat) : ℚ := if n = 0 then 1 else 0

theorem labelCap_eq (n : Nat) : labelCap n = capMax * gLabel n := by
  unfold labelCap gLabel
  split_ifs <;> ring

theorem zeroCap_eq (n : Nat) : zeroCap n = capMax * gZero n := by
  unfold zeroCap gZero
  split_ifs <;> ring

theorem gLabel_split (n : Nat) : gLabel n =
    (if n = 191 then (1 : ℚ) else 0) + (if (161 ≤ n ∧ n ≤ 199 ∧ n ≠ 191) then (1 / 8 : ℚ) else 0) := by
  unfold gLabel
  by_cases h1 : n = 191
  · subst h1; norm_num
  · by_cases h2 : 161 ≤ n ∧ n ≤ 199
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos ⟨h2.1, h2.2, h1⟩]; ring
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]; ring

theorem card_label_filter :
    ((Finset.range 256).filter (fun n => 161 ≤ n ∧ n ≤ 199 ∧ n ≠ 191)).card = 38 := by
  decide

theorem sum_gLabel : (∑ n ∈ Finset.range 256, gLabel n) = 23 / 4 := by
  simp only [gLabel_split, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range 256) 191 (fun _ => (1 : ℚ))]
  rw [← Finset.sum_filter, Finset.sum_const, card_label_filter]
  norm_num

theorem sum_gZero : (∑ n ∈ Finset.range 256, gZero n) = 1 := by
  unfold gZero
  rw [Finset.sum_ite_eq' (Finset.range 256) 0 (fun _ => (1 : ℚ))]
  norm_num

attribute [local instance] Classical.propDecidable

theorem labelCap_nonneg (b : Nat) : 0 ≤ labelCap b := by
  unfold labelCap
  have := capMax_nonneg
  split_ifs <;> positivity

theorem zeroCap_nonneg (z : Nat) : 0 ≤ zeroCap z := by
  unfold zeroCap
  have := capMax_nonneg
  split_ifs <;> positivity

theorem label_val' (n : Nat) (hn : n < 96) : (UnifiedLabels.label n).val = 160 + n := by
  simp only [UnifiedLabels.label, Fin.val_mk]
  rw [Nat.mod_eq_of_lt]
  omega

/-- A decoded node start is charged at most `labelCap` of its label byte. -/
theorem node_charge_le_label (c : BinMerkle32Path.Children) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none) :
    c 0 ⟨31, by norm_num⟩ = 0 ∧
      charge40 (BinMerkle32Path.nodeInput c) T ≤ labelCap (c 1 ⟨0, by norm_num⟩).val := by
  obtain ⟨h31, ha, hb⟩ := AspisRR.RoundKS5.node_class c T h
  refine ⟨h31, ?_⟩
  have hn : (c 1 ⟨0, by norm_num⟩).val - 160 < 40 := by omega
  have hl : c 1 ⟨0, by norm_num⟩ = p.lbl ((c 1 ⟨0, by norm_num⟩).val - 160) := by
    rw [lbl_eq]
    apply Fin.ext
    rw [label_val' _ (by omega)]
    omega
  have hc := node_charge_le c h31 ((c 1 ⟨0, by norm_num⟩).val - 160) (by omega) hn hl T
  unfold labelCap
  by_cases h191 : (c 1 ⟨0, by norm_num⟩).val = 191
  · rw [if_pos h191]
    exact hc.trans ((le_of_eq (by rw [show (c 1 ⟨0, by norm_num⟩).val - 160 = 31 by omega,
      rowCap_31])))
  · rw [if_neg h191, if_pos ⟨ha, hb⟩]
    exact hc.trans (rowCap_le_eighth _ (by omega) hn (by omega))

/-- The weight a read of a node frame adds: at most the cap of its label byte, and at most
`capMax` only when the last byte of its left child is zero. -/
theorem node_weight_le (c : BinMerkle32Path.Children) (T : Table Bytes State) :
    (if AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none then
        charge40 (BinMerkle32Path.nodeInput c) T else 0) ≤ labelCap (c 1 ⟨0, by norm_num⟩).val ∧
    (if AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none then
        charge40 (BinMerkle32Path.nodeInput c) T else 0) ≤ zeroCap (c 0 ⟨31, by norm_num⟩).val := by
  by_cases h : AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none
  · rw [if_pos h]
    obtain ⟨h0, hc⟩ := node_charge_le_label c T h
    refine ⟨hc, ?_⟩
    unfold zeroCap
    rw [if_pos (by rw [h0]; rfl)]
    exact charge40_le_capMax _ T
  · rw [if_neg h]
    exact ⟨labelCap_nonneg _, zeroCap_nonneg _⟩

/-! ### The expected weight as a recursion on the first read -/

/-- The expected trace weight of `q` from table `t`. -/
def expW {X M C I A Y O : Type} [DecidableEq I] [Fintype A]
    (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (q : Program I A O) (t : Table I A) : ℚ :=
  lazyMean q t (fun v => decoderFirstWeight dec wt t v.1)

theorem expW_done {X M C I A Y O : Type} [DecidableEq I] [Fintype A]
    (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (o : O) (t : Table I A) :
    expW dec wt (.done o) t = 0 := by
  simp [expW, lazyMean, decoderFirstWeight]

theorem expW_cached {X M C I A Y O : Type} [DecidableEq I] [Fintype A]
    (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (i : I) (next : A → Program I A O)
    (t : Table I A) (a : A) (ht : t i = some a) :
    expW dec wt (.ask i next) t = expW dec wt (next a) t := by
  unfold expW
  simp only [lazyMean, ht]
  apply lazyMean_congr
  intro v
  simp only [decoderFirstWeight, ht, put_self t i a ht, reduceCtorEq, false_and, ite_false,
    zero_add]

theorem expW_fresh {X M C I A Y O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ) (i : I) (next : A → Program I A O)
    (t : Table I A) (ht : t i = none) :
    expW dec wt (.ask i next) t =
      (if dec i t ≠ none then wt i t else 0) +
        mean (fun a => expW dec wt (next a) (put t i a)) := by
  unfold expW
  simp only [lazyMean, ht]
  have e2 : ∀ a : A, lazyMean (next a) (put t i a)
      (fun r => decoderFirstWeight dec wt t ((i, a) :: r.1)) =
      (if dec i t ≠ none then wt i t else 0) +
        lazyMean (next a) (put t i a) (fun r => decoderFirstWeight dec wt (put t i a) r.1) := by
    intro a
    have e : ∀ r : View I A O, decoderFirstWeight dec wt t ((i, a) :: r.1) =
        (if dec i t ≠ none then wt i t else 0) + decoderFirstWeight dec wt (put t i a) r.1 := by
      intro r
      by_cases hd : dec i t = none
      · simp only [decoderFirstWeight, ht, hd, ne_eq, not_true_eq_false, and_false, ite_false,
          zero_add]
      · simp only [decoderFirstWeight, ht, hd, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [lazyMean_congr _ _ (fun r => e r), lazyMean_add, lazyMean_const]
  rw [mean_congr e2, mean_add, mean_const]

/-! ### Means over a uniform digest -/

theorem mean_coord {β : Type} [Fintype β] [Nonempty β] (F : β → ℚ) (i : Fin 32) :
    mean (fun s : Fin 32 → β => F (s i)) = mean F := by
  have h := mean_equiv (Equiv.piSplitAt i (fun _ : Fin 32 => β)).symm
    (fun s : Fin 32 → β => F (s i))
  rw [← h]
  have h2 : ∀ x : β × ((j : {j : Fin 32 // j ≠ i}) → β),
      F ((Equiv.piSplitAt i (fun _ : Fin 32 => β)).symm x i) = F x.1 := by
    intro x
    simp
  rw [mean_congr h2]
  rw [mean_prod (fun (a : β) (_ : (j : {j : Fin 32 // j ≠ i}) → β) => F a)]
  simp only [mean_const]

/-- The mean over a uniform byte of a function of its value. -/
theorem mean_byte (g : Nat → ℚ) :
    mean (fun b : Fin 256 => g b.val) = (∑ n ∈ Finset.range 256, g n) / 256 := by
  unfold mean
  rw [Fin.sum_univ_eq_sum_range (fun n => g n) 256]
  simp

/-- THE PROBABILISTIC CHARGE OF THE LABEL BYTE: over a uniform digest `a`, the mean of the cap
of a node start whose label byte is `a 0` is `(23 / 1024) * capMax` (`capMax` at 191 with
probability `1/256`, `capMax / 8` at the 38 other labels `161 .. 199`). -/
theorem mean_labelCap :
    mean (fun a : State => labelCap (a ⟨0, by norm_num⟩).val) = (23 / 1024) * capMax := by
  have h := mean_coord (fun b : AspisV8R19.DuplexFrames.Byte => labelCap b.val) ⟨0, by norm_num⟩
  rw [h]
  have e : mean (fun b : AspisV8R19.DuplexFrames.Byte => labelCap b.val) =
      mean (fun b : Fin 256 => capMax * gLabel b.val) := mean_congr (fun b => labelCap_eq b.val)
  rw [e]
  have h2 : mean (fun b : Fin 256 => capMax * gLabel b.val) =
      capMax * mean (fun b : Fin 256 => gLabel b.val) := by
    unfold mean
    rw [← Finset.mul_sum]
    ring
  rw [h2, mean_byte, sum_gLabel]
  ring

/-- The mean over a uniform digest of the cap by the last byte of the left child: `capMax / 256`. -/
theorem mean_zeroCap :
    mean (fun a : State => zeroCap (a ⟨31, by norm_num⟩).val) = capMax / 256 := by
  have h := mean_coord (fun b : AspisV8R19.DuplexFrames.Byte => zeroCap b.val) ⟨31, by norm_num⟩
  rw [h]
  have e : mean (fun b : AspisV8R19.DuplexFrames.Byte => zeroCap b.val) =
      mean (fun b : Fin 256 => capMax * gZero b.val) := mean_congr (fun b => zeroCap_eq b.val)
  rw [e]
  have h2 : mean (fun b : Fin 256 => capMax * gZero b.val) =
      capMax * mean (fun b : Fin 256 => gZero b.val) := by
    unfold mean
    rw [← Finset.mul_sum]
    ring
  rw [h2, mean_byte, sum_gZero]
  ring

/-! ### The charge of a node read whose child is a fresh answer -/

/-- One node read, at any table, followed by a continuation of expected weight at most `B` at every
table and answer: the expected weight is at most the cap of the read plus `B`. -/
theorem node_step {O : Type} (c : BinMerkle32Path.Children)
    (rest : State → Program Bytes State O) (B : ℚ)
    (hB : ∀ (d : State) (T : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal charge40 (rest d) T ≤ B) (T : Table Bytes State) :
    expW AspisRows40.FinalStarts.decFinal charge40
        (.ask (BinMerkle32Path.nodeInput c) rest) T ≤
      min (labelCap (c 1 ⟨0, by norm_num⟩).val) (zeroCap (c 0 ⟨31, by norm_num⟩).val) + B := by
  obtain ⟨w1, w2⟩ := node_weight_le c T
  have hl := labelCap_nonneg (c 1 ⟨0, by norm_num⟩).val
  have hz := zeroCap_nonneg (c 0 ⟨31, by norm_num⟩).val
  cases hx : T (BinMerkle32Path.nodeInput c) with
  | some a =>
    rw [expW_cached _ _ _ _ _ a hx]
    have := hB a T
    have := le_min hl hz
    linarith
  | none =>
    rw [expW_fresh _ _ _ _ _ hx]
    have hm : mean (fun d => expW AspisRows40.FinalStarts.decFinal charge40 (rest d)
        (put T (BinMerkle32Path.nodeInput c) d)) ≤ B := by
      calc _ ≤ mean (fun _ : State => B) := mean_mono (fun d => hB d _)
        _ = B := mean_const _
    have := le_min w1 w2
    linarith

/-- THE PROBABILISTIC CHARGE OF A NODE READ WHOSE RIGHT CHILD IS THE FRESH ANSWER: a read at an
address `y` the table has not answered, followed by the node read of `sib` with the answer as right
child and an arbitrary continuation of expected weight at most `B`: the expected weight is at most
the weight of `y` itself plus `(23 / 1024) * capMax` plus `B`. -/
theorem fresh_right_expect {O : Type} (y : Bytes) (T : Table Bytes State) (hy : T y = none)
    (sib : BinMerkle32Path.Children) (rest : State → State → Program Bytes State O) (B : ℚ)
    (hB : ∀ (a d : State) (T' : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal charge40 (rest a d) T' ≤ B) :
    expW AspisRows40.FinalStarts.decFinal charge40
        (.ask y (fun a => .ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 1 sib a))
          (rest a))) T ≤
      (if AspisRows40.FinalStarts.decFinal y T ≠ none then charge40 y T else 0) +
        ((23 / 1024) * capMax + B) := by
  rw [expW_fresh _ _ _ _ _ hy]
  have hstep : ∀ a : State, expW AspisRows40.FinalStarts.decFinal charge40
      (.ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 1 sib a)) (rest a))
      (put T y a) ≤ labelCap (a ⟨0, by norm_num⟩).val + B := by
    intro a
    have h := node_step (BinMerkle32Path.fillChild 1 sib a) (rest a) B (fun d T' => hB a d T')
      (put T y a)
    have e : (BinMerkle32Path.fillChild 1 sib a) 1 ⟨0, by norm_num⟩ = a ⟨0, by norm_num⟩ := by
      simp [BinMerkle32Path.fillChild]
    rw [e] at h
    have hmin := min_le_left (labelCap (a ⟨0, by norm_num⟩).val) (zeroCap ((BinMerkle32Path.fillChild 1 sib a) 0 ⟨31, by norm_num⟩).val)
    linarith
  have hm : mean (fun a => expW AspisRows40.FinalStarts.decFinal charge40
      (.ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 1 sib a)) (rest a))
      (put T y a)) ≤ (23 / 1024) * capMax + B := by
    calc _ ≤ mean (fun a : State => labelCap (a ⟨0, by norm_num⟩).val + B) := mean_mono hstep
      _ = (23 / 1024) * capMax + B := by rw [mean_add, mean_const, mean_labelCap]
  linarith

/-- The same with the answer as LEFT child: the cap is `capMax / 256` in the mean (the node decodes
only if the last byte of the left child is zero). -/
theorem fresh_left_expect {O : Type} (y : Bytes) (T : Table Bytes State) (hy : T y = none)
    (sib : BinMerkle32Path.Children) (rest : State → State → Program Bytes State O) (B : ℚ)
    (hB : ∀ (a d : State) (T' : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal charge40 (rest a d) T' ≤ B) :
    expW AspisRows40.FinalStarts.decFinal charge40
        (.ask y (fun a => .ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 0 sib a))
          (rest a))) T ≤
      (if AspisRows40.FinalStarts.decFinal y T ≠ none then charge40 y T else 0) +
        (capMax / 256 + B) := by
  rw [expW_fresh _ _ _ _ _ hy]
  have hstep : ∀ a : State, expW AspisRows40.FinalStarts.decFinal charge40
      (.ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 0 sib a)) (rest a))
      (put T y a) ≤ zeroCap (a ⟨31, by norm_num⟩).val + B := by
    intro a
    have h := node_step (BinMerkle32Path.fillChild 0 sib a) (rest a) B (fun d T' => hB a d T')
      (put T y a)
    have e : (BinMerkle32Path.fillChild 0 sib a) 0 ⟨31, by norm_num⟩ = a ⟨31, by norm_num⟩ := by
      simp [BinMerkle32Path.fillChild]
    rw [e] at h
    have hmin := min_le_right (labelCap ((BinMerkle32Path.fillChild 0 sib a) 1 ⟨0, by norm_num⟩).val) (zeroCap (a ⟨31, by norm_num⟩).val)
    linarith
  have hm : mean (fun a => expW AspisRows40.FinalStarts.decFinal charge40
      (.ask (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild 0 sib a)) (rest a))
      (put T y a)) ≤ capMax / 256 + B := by
    calc _ ≤ mean (fun a : State => zeroCap (a ⟨31, by norm_num⟩).val + B) := mean_mono hstep
      _ = capMax / 256 + B := by rw [mean_add, mean_const, mean_zeroCap]
  linarith

#print axioms node_charge_le_label
#print axioms node_weight_le
#print axioms expW_done
#print axioms expW_cached
#print axioms expW_fresh
#print axioms mean_coord
#print axioms mean_labelCap
#print axioms mean_zeroCap
#print axioms node_step
#print axioms fresh_right_expect
#print axioms fresh_left_expect
end AspisRR.RoundKS7
end
