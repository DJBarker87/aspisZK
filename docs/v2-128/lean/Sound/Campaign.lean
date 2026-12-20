import Sound.Charges

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound

variable {Ω : Type} [Fintype Ω]

def J (s : ℕ) : ℚ := ((s.choose 2 : ℚ) + s * ((s:ℚ)+1)) / 2^256

/-- At zero-based call i there are i earlier answers and at most
2(i+1) marked fields including the fields of the current input. -/
theorem hash_budget (s : ℕ) :
    ∑ i ∈ range s, ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256 = J s := by
  simp only [J, div_eq_mul_inv, ← sum_mul]
  congr 1
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

def groups (D : Test → Finset Ω) := tests.biUnion D

/-- The weights are the probabilities of starting each group at this read.
The remaining probability mass may include repeats and unrelated inputs. -/
theorem one_read (D : Test → Finset Ω) (weight : Test → ℚ)
    (positive : ∀ i, 0 ≤ weight i) (total : ∑ i ∈ tests, weight i ≤ 1)
    (law : ∀ i, prob (D i) ≤ weight i * cost i) : prob (groups D) ≤ readLimit := by
  apply le_trans (cover tests D (fun i => weight i * readLimit)
    (fun _ hw => mem_biUnion.mp hw)
    (fun i _ => (law i).trans (mul_le_mul_of_nonneg_left (read_bound i) (positive i))))
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right total
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 659/1000) unit_pos.le)).trans_eq (one_mul _)

theorem one_submission (D : Test → Finset Ω) (law : ∀ i, prob (D i) ≤ cost i) :
    prob (groups D) ≤ R :=
  cover tests D cost (fun _ hw => mem_biUnion.mp hw) (fun i _ => law i)

def unionAll {n : ℕ} (D : Fin n → Finset Ω) := univ.biUnion D

theorem repeat_bound {n : ℕ} (D : Fin n → Finset Ω) {a : ℚ}
    (law : ∀ i, prob (D i) ≤ a) : prob (unionAll D) ≤ n * a := by
  simpa only [card_univ, Fintype.card_fin] using
    charge univ D (E := unionAll D) (fun _ hw => mem_biUnion.mp hw) (fun i _ => law i)

/-- Q includes any additional external shared reads. The event inclusion is
an input about the experiment. No independence between submissions is used. -/
theorem campaign (Q k : ℕ) (failure : Finset Ω)
    (read : Fin Q → Test → Finset Ω) (submit : Fin k → Test → Finset Ω)
    (sha : ℕ → Finset Ω) (weight : Fin Q → Test → ℚ)
    (pos : ∀ j i, 0 ≤ weight j i) (total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1)
    (reads : ∀ j i, prob (read j i) ≤ weight j i * cost i)
    (submissions : ∀ j i, prob (submit j i) ≤ cost i)
    (binding : ∀ i ∈ range (Q+1369*k),
      prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256)
    (accounted : failure ⊆
      (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
      (range (Q+1369*k)).biUnion sha) :
    prob failure ≤ Q * readLimit + k * submitLimit + J (Q+1369*k) := by
  apply (prob_mono accounted).trans
  have hq := repeat_bound (fun j => groups (read j))
    (fun j => one_read _ _ (pos j) (total j) (reads j))
  have hk := repeat_bound (fun j => groups (submit j))
    (fun j => (one_submission _ (submissions j)).trans submission_bound)
  have hs := cover _ sha _ (E := (range (Q+1369*k)).biUnion sha)
    (fun _ hw => mem_biUnion.mp hw) binding
  exact prob_join (prob_join hq hk) (hs.trans_eq (hash_budget _))

#print axioms hash_budget
#print axioms one_read
#print axioms one_submission
#print axioms campaign
end V2.Sound
