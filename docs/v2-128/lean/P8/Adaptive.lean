import P7.Tables

noncomputable section
namespace V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

variable (D : Geometry M F G) (s : Statement) (C₀ : Codes D)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "A" => completeAir s D
variable (P : Prover D m) (bits : Bits ≃ Row) (truth : Truth D)

/-- Feed the prover the history available at the absorption. In the two
sequences the prover also receives the prefix of the current sequence. -/
def adaptiveStrategy : Strategy S
  | .masked => fun h => (⟨P.semantic h, truth h⟩ : Rounds F)
  | .finalRounds => fun h i r _ =>
    let w := extend D .finalRounds h
    let u := Cube.steps 5 (P.final (restrict (by decide) h)) (lastWeight D A m w) (D.e ∘ r) i
    ⟨(P.certificate h i r).val - u.val,
      Polynomial.natDegree_sub_le _ _ |>.trans (max_le (P.certificate h i r).property u.property)⟩
  | j => fun h => fixedStrategy D s C₀ (run D m P (extend D j h)) bits truth j h

variable (w : Coins D m)
local notation "T" => run D m P w
local notation "p₁" => adaptiveStrategy D s C₀ P bits truth
local notation "p₀" => fixedStrategy D s C₀ T bits truth

set_option maxRecDepth 4096
theorem earlierHistory (i j : Test) (h : i.ctorIdx ≤ j.ctorIdx) :
    before S i (extend D j (before S j w)) = before S i w := by
  funext k
  simp only [before,extend,dif_pos (lt_of_lt_of_le k.property h)]

theorem earlierCoin (i j : Test) (h : i.ctorIdx < j.ctorIdx) :
    extend D j (before S j w) i = w i := by
  simp only [before,extend,dif_pos h]

theorem sameStage (j : Test) (h : j ≠ .masked) (g : j ≠ .finalRounds) :
    msg D m w p₁ j = msg D m w p₀ j := by
  cases j <;> first | contradiction | (
    simp (disch := decide) only [msg,play,adaptiveStrategy,run,earlierHistory,earlierCoin]
    rfl)

theorem adaptiveFinal (h : FinalTests D A m T w p₀) :
    FinalTests D A m T w p₁ := by
  obtain ⟨t,ht,rec⟩ := h.partialSums
  refine ⟨h.evaluation,?_,?_,t,ht,?_⟩
  · rw [sameStage D s C₀ P bits truth w _ (by decide) (by decide)]
    exact h.residuals
  · rw [sameStage D s C₀ P bits truth w _ (by decide) (by decide)]
    exact h.pair
  · intro i
    have eq : (msg D m w p₁ .finalRounds : Sequence F G 6 1 2) i
        (prefixAt i (w .finalRounds)) = (msg D m w p₀ .finalRounds : Sequence F G 6 1 2)
          i (prefixAt i (w .finalRounds)) := by
      funext k
      apply Subtype.ext
      rfl
    rw [eq]
    exact rec i

theorem adaptiveTables
    (semanticChain : ∀ v, listed D T v → InCode D v → ∃ j,
      Chain (fun i => (truth (before S .masked w) i j (prefixAt i (w .masked))).val)
        (w .masked) (trueTotal D A m w bits v) (terminal D A m w (trueAnswers D A m w v))) :
    Tables D A m T w p₁ bits (links s) := by
  have t := tables D s C₀ T bits truth w semanticChain
  have eq := sameStage D s C₀ P bits truth w
  refine ⟨adaptiveFinal D s C₀ P bits truth w t.final,?_,?_,?_,?_,?_,t.endpoint,?_,?_⟩
  · rw [eq .affineBatch (by decide) (by decide)]
    exact t.parity
  · rw [eq .affineBatch (by decide) (by decide)]
    exact t.values
  · rw [eq .kappa (by decide) (by decide)]
    exact t.kappa
  · rw [eq .fold₀ (by decide) (by decide)]
    exact t.first
  · rw [eq .fold₁ (by decide) (by decide)]
    exact t.second
  · intro v h code
    obtain ⟨a,b,c,d,e,f⟩ := t.semantic v h code
    refine ⟨?_,?_,?_,?_,fun _ => rfl,?_⟩
    · rw [eq .theta (by decide) (by decide)]; exact a
    · rw [eq .equality (by decide) (by decide)]; exact b
    · rw [eq .mu (by decide) (by decide)]; exact c
    · rw [eq .eta (by decide) (by decide)]; exact d
    exact f
  · obtain ⟨a,b,c,d⟩ := t.copy
    refine ⟨a,b,?_,d⟩
    rw [eq .copy (by decide) (by decide)]
    exact c

#print axioms adaptiveStrategy
#print axioms adaptiveFinal
#print axioms adaptiveTables
end V2.Sound.IOP.Payment
