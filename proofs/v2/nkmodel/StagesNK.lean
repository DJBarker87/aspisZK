import nkmodel.BookNK
import nkmodel.CostNK
import P5.Transport

/-!
# Per-Stage Byte-Oracle Soundness Bound for `V2-PIN-8` (`≤ errorNK Q k L`, `< 2^-133`)

Proves the weighted per-stage soundness bound for the V2-PIN-8 split-key book
`readerNK` / `markedBadNK` / `coveredNK`, directly mirroring `closeout7/Weighted7.lean`
and `closeout7/Stages7.lean` with NKSPLIT's sharper copy-stage charge `copyCostNK =
469 * (3346 * atom)^2`:

1. `copiesNK_degrees` & `copies_bound_nk`: because `copiesNK` stores polynomials
   of degree at most `2,832` (`compareBoundNK`) and `514` (`numeratorBoundNK`),
   the copy stage satisfies `prob (event (both (copiesNK s D C t))) ≤ copyCostNK`.
2. `stage_bound_nk`: `prob (event (markedBadNK l b)) ≤ factor * priceNK b` for
   every byte key `b : Key Bytes`.
3. `weightedNK`: causal weighted union bound over a length-`L` grouped tape.
4. `missing_nk`: for every byte user `u` satisfying `ScheduleFitsNK u L Q k`,
   `prob (event fun y => ¬ coveredNK u L (byteRun u L [] y)) ≤ errorNK Q k L`.
-/

noncomputable section
namespace V2Model.NK.Stages

open Finset Polynomial
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Cost2 V2.Campaign
open V2.NKModel.Cost V2Model.NK.Book
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local notation "e₀" => v2EquivF_comp
local notation "D₀" => v2Geometry
local notation "S" => Game D₀ Record.excluded

/-! ## 1. Sharper copy-stage probability bound (`copyCostNK = 469 * (3346 * atom)^2`) -/

private theorem poly_root_prob {d : ℕ} (q : Short F d) (hd : q.val.natDegree ≤ d) :
    prob (event fun x : F => q.val ≠ 0 ∧ q.val.eval x = 0) ≤ (d : ℚ) * atom := by
  have ha : 1 / (Fintype.card F : ℚ) ≤ atom := field_atom card_f
  let q' : Polys F 1 d := fun _ => ⟨q.val, hd⟩
  have h := cancels q' atom_nonneg id Function.injective_id ha
  have h1 : (d : ℚ) * ((1 : ℕ) : ℚ) * atom = (d : ℚ) * atom := by ring
  rw [h1] at h
  refine le_trans (prob_mono ?_) h
  intro x hx
  rw [occurs] at hx ⊢
  exact ⟨0, hx.1, hx.2⟩

theorem testNK_degrees (s : Statement) (a : BaseTrace) (i : LinkNK) :
    ((testNK s a i).1 0).val.natDegree ≤ 2832 ∧
    (∀ x, ((testNK s a i).2 x 0).val.natDegree ≤ 514) := by
  refine ⟨compareBoundNK s a i, fun x => numeratorBoundNK (linksNK s a) x (enabledCountNK s a)⟩

theorem chooseTestNK_degrees (s : Statement) (a : BaseTrace) :
    ((chooseTestNK s a).1 0).val.natDegree ≤ 2832 ∧
    (∀ x, ((chooseTestNK s a).2 x 0).val.natDegree ≤ 514) := by
  unfold chooseTestNK
  split
  · exact testNK_degrees s a _
  · exact testNK_degrees s a 0

theorem copiesNK_degrees (s : Statement) (D : Geometry M F G) (C : Codes D)
    (t : Circle → Fin 27 → M) (j : Fin 469) :
    (((copiesNK s D C t j).1).1 0).val.natDegree ≤ 2832 ∧
    (∀ x, (((copiesNK s D C t j).1).2 x 0).val.natDegree ≤ 514) ∧
    (((copiesNK s D C t j).2).1 0).val.natDegree ≤ 2832 ∧
    (∀ x, (((copiesNK s D C t j).2).2 x 0).val.natDegree ≤ 514) := by
  unfold copiesNK
  have h := chooseTestNK_degrees s (fun c => D.read ((projected D C t).choose j c))
  exact ⟨h.1, h.2, h.1, h.2⟩

theorem conceal_bound_nk (t : CopyTrial F)
    (h1 : (t.1 0).val.natDegree ≤ 2832) (h2 : ∀ x, (t.2 x 0).val.natDegree ≤ 514) :
    prob (event (conceal t)) ≤ 3346 * atom := by
  have ha : 1 / (Fintype.card F : ℚ) ≤ atom := field_atom card_f
  have a : prob (event fun w : F × F => cancel t.1 w.1) ≤ 2832 * atom := by
    have hs := sections (Equiv.refl (F × F)) (fun _ => event (cancel t.1)) (fun _ => by
      have hp := poly_root_prob ⟨(t.1 0).val, h1⟩ h1
      refine le_trans (prob_mono ?_) hp
      intro x hx
      rw [occurs] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      fin_cases i
      exact hi)
    exact (prob_mono fun w hw => by simpa [occurs] using hw).trans hs
  have b : prob (event fun w : F × F => cancel (t.2 w.1) w.2) ≤ 514 * atom := by
    have hs := sections (Equiv.prodComm F F) (fun x => event (cancel (t.2 x))) (fun x => by
      have hp := poly_root_prob ⟨(t.2 x 0).val, h2 x⟩ (h2 x)
      refine le_trans (prob_mono ?_) hp
      intro y hy
      rw [occurs] at hy ⊢
      obtain ⟨i, hi⟩ := hy
      fin_cases i
      exact hi)
    exact (prob_mono fun w hw => by simpa [occurs] using hw).trans hs
  apply le_trans _ ((prob_join a b).trans_eq (by ring))
  apply prob_mono
  intro w hw
  simp only [mem_union, occurs] at *
  exact hw

/-- Exact NK copy-stage soundness bound (`469 * (3346 * atom)^2 = copyCostNK`). -/
theorem copies_bound_nk (s : Statement) (D : Geometry M F G) (C : Codes D)
    (t : Circle → Fin 27 → M) :
    prob (event (both (copiesNK s D C t))) ≤ copyCostNK := by
  let E_j := fun j : Fin 469 => event fun w : (F × F) × F × F =>
    conceal (copiesNK s D C t j).1 w.1 ∧ conceal (copiesNK s D C t j).2 w.2
  have bj (j : Fin 469) : prob (E_j j) ≤ (3346 * atom) ^ 2 := by
    obtain ⟨h1, h2, h3, h4⟩ := copiesNK_degrees s D C t j
    unfold E_j
    rw [independent (conceal (copiesNK s D C t j).1) (conceal (copiesNK s D C t j).2), sq]
    exact mul_le_mul (conceal_bound_nk _ h1 h2) (conceal_bound_nk _ h3 h4)
      (by unfold prob; positivity) (mul_nonneg (by norm_num) atom_nonneg)
  have sz : ((univ : Finset (Fin 469)).card : ℚ) = 469 := by simp
  unfold copyCostNK
  rw [← sz]
  apply charge univ E_j _ (fun i _ => bj i)
  intro w hw
  obtain ⟨j, hj⟩ := occurs.mp hw
  exact ⟨j, mem_univ _, occurs.mpr hj⟩

/-! ## 2. Per-key price, stage bound, and causal weighted union bound -/

/-- Only parsed challenge requests incur a field error, charged at NKSPLIT's `costNK`. -/
def priceNK : Key Bytes → ℚ
  | .ask i _ _ _ _ => costNK i
  | _ => 0

def allowanceNK (Q k : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submissionNK

/-- Deterministic byte-schedule condition for NKSPLIT (mirrors `Closeout7.ScheduleFits`). -/
def ScheduleFitsNK (u : User) (L Q k : ℕ) : Prop :=
  L ≤ Q + 1369 * k ∧ ∀ y : Words L,
    ∑ i : Fin L, priceNK (parse (request u i (past i y))) ≤ allowanceNK Q k

theorem all_reads_nk (u : User) (L k : ℕ) : ScheduleFitsNK u L L k := by
  refine ⟨Nat.le_add_right _ _, fun y => ?_⟩
  have cap (b : RO.Key Exchange.Bytes) : priceNK b ≤ readLimit := by
    cases b with
    | ask i _ _ _ _ => exact (costNK_le i).trans (read_bound i)
    | _ => unfold priceNK readLimit unit133; positivity
  refine (Finset.sum_le_sum (fun i _ => cap (parse (request u i (past i y))))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) submissionNK_nonneg)

private theorem impossible_nk {A : Type} [Fintype A] :
    prob (event fun _ : A => False) ≤ RO.factor * 0 := by
  rw [mul_zero, prob, show event (fun _ : A => False) = ∅ by ext; simp]
  simp only [card_empty, Nat.cast_zero, zero_div, le_refl]

/-- **Per-stage byte-oracle soundness bound for `markedBadNK`**:
uses `copies_bound_nk` (`copyCostNK`) on `.copy` and `per_stage` on all other stages. -/
theorem stage_bound_nk (l : Log Bytes (Raw (v2 e₀))) (b : Key Bytes) :
    prob (event (markedBadNK l b)) ≤ RO.factor * priceNK b := by
  have pos : 0 ≤ RO.factor := zero_le_one.trans (by
    unfold RO.factor; exact le_trans (le_max_left _ _) (le_max_left _ _))
  cases b with
  | ask i n p d r =>
    have density : Density (grouped (v2 e₀) S packNK i) RO.factor := fun z =>
      (grouped_density (v2 e₀) S packNK i z).trans
        (div_le_div_of_nonneg_right (limits e₀ i) (Nat.cast_nonneg _))
    cases i with
    | copy =>
      refine (RO.transfer density _).trans (mul_le_mul_of_nonneg_left ?_ pos)
      exact copies_bound_nk _ D₀ v2Codes _
    | _ =>
      exact (RO.transfer density _).trans
        (mul_le_mul_of_nonneg_left (per_stage D₀ v2_proximity _
          (Exchange.book D₀ v2Codes readerNK l (.ask _ n p d r) _)) pos)
  | _ => exact impossible_nk

section WeightedNK
variable {P X : Type} {L : ℕ} [Fintype X] [Nonempty X]
    (f : Exchange.Tape X L → Fin L → Key P) (bad : Fault P X) (price : Key P → ℚ)

attribute [-instance] Fintype.decidablePiFintype in
private theorem conditionalNK
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f) (i : Fin L) :
    prob (event fun w => ¬ Safe (logAt f w i.val) (f w i) (w i) ∨
      bad (logAt f w i.val) (f w i) (w i).2) ≤
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Exchange.Tape X L) := by
  let e := Equiv.piSplitAt i (fun _ => Answer X)
  let z : Answer X := Classical.arbitrary _
  let v := fun r => e.symm (z, r)
  rw [mass_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro r _
  let l := logAt f (v r) i.val
  let k := f (v r) i
  have h := step (fun _ _ => bad l k) (fun _ _ => law l k) l k (size f (v r) i.val)
  rw [mass_eq, div_le_iff₀ (by positivity), mul_comm] at h
  have eq (a : Answer X) (j : Fin L) (hj : j < i) : e.symm (a, r) j = v r j := by
    simp [v, e, Equiv.piSplitAt, hj.ne]
  have here (a : Answer X) : e.symm (a, r) i = a := by simp [e, Equiv.piSplitAt]
  have history (a : Answer X) : logAt f (e.symm (a, r)) i.val = l := prior f ok _ _ i.val (eq a)
  have key (a : Answer X) : f (e.symm (a, r)) i = k := ok i _ _ (eq a)
  simp only [history, key, here, sum_const, card_univ, nsmul_eq_mul]
  refine le_trans ?_ h
  apply sum_le_sum
  intro a _
  by_cases ha : ¬ Safe l k a ∨ bad l k a.2 <;> simp only [ha, ite_true, ite_false, le_refl]

attribute [-instance] Fintype.decidablePiFintype in
theorem weightedNK {cap : ℚ}
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f)
    (limit : ∀ w, ∑ i, price (f w i) ≤ cap) :
    prob (event fun w => ¬ Clean bad (logAt f w L)) ≤ cap + J L := by
  let fail := fun (i : Fin L) (w : Exchange.Tape X L) =>
    ¬ Safe (logAt f w i.val) (f w i) (w i) ∨ bad (logAt f w i.val) (f w i) (w i).2
  let c := fun i : Fin L =>
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Exchange.Tape X L)
  have total : ∑ i, c i ≤ cap + J L := by
    unfold c
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity), mul_comm,
      ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro w _
    rw [sum_add_distrib, ← hash_budget, ← Fin.sum_univ_eq_sum_range]
    exact add_le_add (limit w) le_rfl
  refine (cover univ (fun i => event (fail i)) c ?_
    (fun i _ => conditionalNK f bad price law ok i)).trans total
  intro w hw
  rw [occurs] at hw
  by_contra hn
  apply hw
  suffices ∀ n, Clean bad (logAt f w n) from this L
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [logAt]
    split
    · rename_i hi
      have clear : ¬ fail ⟨n, hi⟩ w :=
        fun he => hn ⟨⟨n, hi⟩, mem_univ _, occurs.mpr he⟩
      unfold next; split
      · exact ih
      · exact ⟨ih, Classical.byContradiction fun h => clear (.inl h), fun h => clear (.inr h)⟩
    · exact ih

end WeightedNK

/-- **Main V2-PIN-8 byte-oracle missing-trace bound (`missing_nk`)**:
for any byte user `u` satisfying `ScheduleFitsNK u L Q k`, the probability that
`byteRun u L [] y` fails to be covered (`¬ coveredNK u L (byteRun u L [] y)`) is
at most `errorNK Q k L` (without grinding). -/
theorem missing_nk {u : User} {L Q k : ℕ} (fits : ScheduleFitsNK u L Q k) :
    prob (event fun y => ¬ coveredNK u L (byteRun u L [] y)) ≤ errorNK Q k L := by
  have pos : 0 ≤ RO.factor := zero_le_one.trans (by
    unfold RO.factor; exact le_trans (le_max_left _ _) (le_max_left _ _))
  rw [bytes e₀ u (once (proposed e₀ u)) (fun t => ¬ coveredNK u L t)]
  have h := sections (Equiv.refl (Group e₀ L × Noise e₀ L))
    (fun d => event fun w => ¬ Clean markedBadNK (liftLog e₀ u d w))
    (fun d => weightedNK (reads e₀ u d) markedBadNK (fun b => RO.factor * priceNK b)
      stage_bound_nk (causal e₀ u d) (cap := RO.factor * allowanceNK Q k) (fun w => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (fits.2 (exposed e₀ u d w)) pos))
  apply le_trans _ h
  apply prob_mono
  rintro ⟨w, d⟩ hw
  rw [occurs, occurs]
  exact fun ok => occurs.mp hw ⟨_, realisation e₀ u d w, ok⟩

#print axioms copiesNK_degrees
#print axioms copies_bound_nk
#print axioms all_reads_nk
#print axioms stage_bound_nk
#print axioms weightedNK
#print axioms missing_nk
end V2Model.NK.Stages
