import AspisRR183Kernel
import AspisRR182TerminalReference

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round183
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Repeats test no new candidate: the abstract estimate with the first-read
count from the empty table and the distinct-window count, as in round 178. -/
theorem abstract_first_three_term {O X : Type} [Fintype X] [Nonempty X] (good : X → Prop)
    {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, Round178.distinctW (eval (complete base H) p).1 ≤ W)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun x : X => lazyMean p base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  have union (x : X) :
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0) ≤
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) +
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input) then (1:ℚ) else 0) +
      lazyMean p base (fun r => if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        ∃ g, bytes (gd g x) = Round123.seedSuffix (guardDecode g input) then (1:ℚ) else 0) := by
    rw [← lazyMean_add,← lazyMean_add]
    apply Round164.table_score_mono
    intro H
    by_cases hit : good x ∧ ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input
    · rw [if_pos hit]
      obtain ⟨g,input,answer,mem,h | h | h⟩ := hit
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ j, Round56.SuppliedLabel q (lab j x) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i q) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
      · have one : good x ∧ ∃ q v, (q,v) ∈ (eval (complete base H) p).1 ∧
            ∃ i, bytes (gd i x) = Round123.seedSuffix (guardDecode i q) := ⟨g,input,answer,mem,h⟩
        simp only [if_pos one]; split <;> split <;> norm_num
    · rw [if_neg hit]; split <;> split <;> split <;> norm_num
  have integrated := mean_mono union
  simp only [AspisRR.HonestIdeal.mean_add] at integrated
  refine integrated.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    have fixed : ∀ x : X, (good x ∧ ∃ input answer, (input,answer) ∈ (eval (complete base H) p).1 ∧
        ∃ j, Round56.SuppliedLabel input (lab j x)) ↔
        (good x ∧ ∃ input answer, (input,answer) ∈
          Round178.distinctLog (eval (complete base H) p).1 ∧
          ∃ j, Round56.SuppliedLabel input (lab j x)) :=
      fun x => and_congr_right (fun _ => Round178.distinct_test _ (fun input =>
        ∃ j, Round56.SuppliedLabel input (lab j x)))
    have key := abstract_fixed_windows good lab labMarginal
      (Round178.distinctLog (eval (complete base H) p).1)
    have rewrite : (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        (eval (complete base H) p).1 ∧ ∃ j, Round56.SuppliedLabel input (lab j x)
        then (1:ℚ) else 0) =
      (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        Round178.distinctLog (eval (complete base H) p).1 ∧
          ∃ j, Round56.SuppliedLabel input (lab j x) then (1:ℚ) else 0) := by
      funext x
      simp only [fixed x]
    simp only [rewrite]
    apply key.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast windows H
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    have key := abstract_fixed_touch good sd sdMarginal seedDecode
      (Round178.distinctLog (eval (complete base H) p).1)
    have rewrite : (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        (eval (complete base H) p).1 ∧
        ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input) then (1:ℚ) else 0) =
      (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        Round178.distinctLog (eval (complete base H) p).1 ∧
        ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input) then (1:ℚ) else 0) := by
      funext x
      simp only [and_congr_right (fun _ => Round178.distinct_test (eval (complete base H) p).1
        (fun input => ∃ i, bytes (sd i x) = Round123.seedSuffix (seedDecode i input)))]
    simp only [rewrite]
    apply key.trans
    rw [Round178.distinct_length]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast queries H
  · rw [← lazyMean_mean]
    apply Round102.lazyMean_bound
    intro H
    have key := abstract_fixed_touch good gd gdMarginal guardDecode
      (Round178.distinctLog (eval (complete base H) p).1)
    have rewrite : (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        (eval (complete base H) p).1 ∧
        ∃ i, bytes (gd i x) = Round123.seedSuffix (guardDecode i input) then (1:ℚ) else 0) =
      (fun x : X => if good x ∧ ∃ input answer, (input,answer) ∈
        Round178.distinctLog (eval (complete base H) p).1 ∧
        ∃ i, bytes (gd i x) = Round123.seedSuffix (guardDecode i input) then (1:ℚ) else 0) := by
      funext x
      simp only [and_congr_right (fun _ => Round178.distinct_test (eval (complete base H) p).1
        (fun input => ∃ i, bytes (gd i x) = Round123.seedSuffix (guardDecode i input)))]
    simp only [rewrite]
    apply key.trans
    rw [Round178.distinct_length]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast queries H

/-- The capped reference has exactly the original Q and W at every completion,
so the three-term estimate holds for any suffix program, abstract carrier and
marginal-only coordinate premises. -/
theorem abstract_budget_reference_three_term {O X : Type} [Fintype X] [Nonempty X]
    (good : X → Prop) {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun x : X => lazyMean (Round182.budgetReference Q W [] p) base (fun r =>
      if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 :=
  abstract_first_three_term good W Q lab sd gd labMarginal sdMarginal gdMarginal seedDecode
    guardDecode _ base (fun H => (Round182.reference_budgets Q W p base H).2)
    (fun H => (Round182.reference_budgets Q W p base H).1)

/-- The independent public reference after two roots and the public prefix,
with an abstract private carrier whose coordinates do not depend on the roots
or the public view. Roots and public cache stay outside the private mean. -/
theorem abstract_public_reference_three_term {O X : Type} [Fintype X] [Nonempty X]
    (good : X → Prop) {B S G : Nat} (W Q : Nat)
    (lab : Fin B → X → State) (sd : Fin S → X → State) (gd : Fin G → X → State)
    (labMarginal : ∀ j, SubUniform good (lab j)) (sdMarginal : ∀ i, SubUniform good (sd i))
    (gdMarginal : ∀ g, SubUniform good (gd g))
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (post : Reply → Reply → Program Bytes State O) :
    mean (fun roots : Fin 2 → State =>
      lazyMean (Round182.publicProgram roots) emptyTable (fun pub =>
        mean (fun x : X =>
          lazyMean (Round182.budgetReference Q W [] (Round182.publicSuffix post roots))
            (Round167.cacheWrites pub.1 emptyTable) (fun r =>
              if good x ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
                abstractDanger lab sd gd seedDecode guardDecode x input then (1:ℚ) else 0)))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256 := by
  apply le_trans (mean_mono (fun roots => ?_)) (le_of_eq (mean_const _))
  apply Round102.lazyMean_bound
  intro H
  exact abstract_budget_reference_three_term good W Q lab sd gd labMarginal sdMarginal gdMarginal
    seedDecode guardDecode (Round182.publicSuffix post roots) _

#print axioms abstract_first_three_term
#print axioms abstract_budget_reference_three_term
#print axioms abstract_public_reference_three_term
end AspisRR.Round183
end
