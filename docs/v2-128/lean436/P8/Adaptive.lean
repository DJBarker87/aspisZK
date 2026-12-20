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
  have hbase (j : Test) : (run D m P (extend D j (before S j w))).base = (run D m P w).base := rfl
  have hmask (j : Test) : (run D m P (extend D j (before S j w))).mask = (run D m P w).mask := rfl
  have hhelp (j : Test) (hj : Test.theta.ctorIdx ≤ j.ctorIdx) :
      (run D m P (extend D j (before S j w))).helpers = (run D m P w).helpers := by
    simp only [run, earlierHistory D w .theta j hj]
  have choose_eq : ∀ {α : Type} {p q : α → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x),
      (∀ x, p x ↔ q x) → Classical.choose hp = Classical.choose hq := by
    intro α p q hp hq he
    have e : p = q := funext fun x => propext (he x)
    subst e; rfl
  have hcand (j : Test) (hj : Test.theta.ctorIdx ≤ j.ctorIdx) :
      Classical.choose (candidates D C₀ (run D m P (extend D j (before S j w)))) =
        Classical.choose (candidates D C₀ (run D m P w)) := by
    have hw : word D (run D m P (extend D j (before S j w))) = word D (run D m P w) := by
      funext x c
      simp only [word, hbase, hmask, hhelp j hj]
    exact choose_eq _ _ fun f => by simp only [listed, hw]
  have hword (j : Test) (hj : Test.theta.ctorIdx ≤ j.ctorIdx) :
      word D (run D m P (extend D j (before S j w))) = word D (run D m P w) := by
    funext x c; simp only [word, hbase, hmask, hhelp j hj]
  have hBword (j : Test) (hj : Test.theta.ctorIdx ≤ j.ctorIdx) :
      Bword D m (run D m P (extend D j (before S j w))) (extend D j (before S j w)) =
        Bword D m (run D m P w) (extend D j (before S j w)) := by
    funext x; unfold Bword; simp only [hword j hj]
  have hleft (j : Test) (hj : Test.fold₁.ctorIdx ≤ j.ctorIdx) :
      left D m (run D m P (extend D j (before S j w))) (extend D j (before S j w)) =
        left D m (run D m P w) (extend D j (before S j w)) := by
    have hv : (run D m P (extend D j (before S j w))).V = (run D m P w).V := by
      simp only [run, earlierHistory D w .fold₁ j hj]
    funext x; unfold left; simp only [U, hBword j (le_trans (by decide) hj), hv]
  have hrightVal (j : Test) (hj : Test.fold₁.ctorIdx ≤ j.ctorIdx) :
      rightValue D m (run D m P (extend D j (before S j w))) (extend D j (before S j w)) =
        rightValue D m (run D m P w) (extend D j (before S j w)) := by
    have hv : (run D m P (extend D j (before S j w))).V = (run D m P w).V := by
      simp only [run, earlierHistory D w .fold₁ j hj]
    funext x; unfold rightValue; simp only [Vchan, hv]
  have hright (j : Test) (hj : Test.queries.ctorIdx ≤ j.ctorIdx) :
      right D m (run D m P (extend D j (before S j w))) (extend D j (before S j w)) =
        right D m (run D m P w) (extend D j (before S j w)) := by
    have hfin : (run D m P (extend D j (before S j w))).final = (run D m P w).final := by
      simp only [run, earlierHistory D w .queries j hj]
    funext x; unfold right; rw [hrightVal j (le_trans (by decide) hj), hfin]
  have htests : ∀ {T₁ T₂ : Messages M F G} {w' : Coins D m} {f₁ f₂ : Fin 469 → Tuple F},
      T₁.answers = T₂.answers → f₁ = f₂ → tests D T₁ A w' f₁ = tests D T₂ A w' f₂ := by
    rintro T₁ T₂ w' f₁ _ hans rfl
    apply congrArg (Batch.mk _)
    funext k
    by_cases hk : k.1 = 0
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      have hd : discrepancy D A m T₁ w' (f₁ k.2) = discrepancy D A m T₂ w' (f₁ k.2) := by
        funext i j; simp only [discrepancy, hans]
      rw [hd]
  have hkappa : ∀ {T₁ T₂ : Messages M F G} {w' : Coins D m} {f₁ f₂ : Fin 469 → Tuple F},
      T₁.answers = T₂.answers → T₁.inactive = T₂.inactive → f₁ = f₂ →
      kappaTests D T₁ A w' f₁ = kappaTests D T₂ A w' f₂ := by
    rintro T₁ T₂ w' f₁ _ hans hin rfl
    funext k; apply Subtype.ext; simp only [kappaTests, claimPoly, hans, hin]
  have hfirst : ∀ {A' : Air F G} {T₁ T₂ : Messages M F G} {w' : Coins D m} {f₁ f₂ : Fin 469 → Tuple F},
      Bword D m T₁ w' = Bword D m T₂ w' → T₁.first = T₂.first → f₁ = f₂ →
      firstTests D T₁ A' w' f₁ = firstTests D T₂ A' w' f₂ := by
    rintro A' T₁ T₂ w' f₁ _ hbw hf rfl
    cases T₁; cases T₂
    dsimp only at hf
    subst hf
    exact congrArg (fun u => Fold.mk u _) (by simp only [U, hbw])
  have hsecond : ∀ {T₁ T₂ : Messages M F G} {w' : Coins D m} {f₁ f₂ : Fin 469 → Tuple F},
      T₁.V = T₂.V → T₁.second = T₂.second → f₁ = f₂ →
      secondTests D T₁ A w' f₁ = secondTests D T₂ A w' f₂ := by
    rintro T₁ T₂ w' f₁ _ hv hs rfl
    apply congrArg₂ Fold.mk
    · simp only [Vchan, hv]
    · funext k; apply Subtype.ext; simp only [secondError, hs]
  cases j with
  | masked => exact absurd rfl h
  | finalRounds => exact absurd rfl g
  | copy => rfl
  | theta =>
    unfold msg play adaptiveStrategy fixedStrategy; dsimp only
    funext k; simp only [hcand .theta (by decide)]
  | equality =>
    unfold msg play adaptiveStrategy fixedStrategy; dsimp only
    funext i r k; simp only [hcand .equality (by decide)]
  | mu =>
    unfold msg play adaptiveStrategy fixedStrategy; dsimp only
    funext k; apply Subtype.ext; simp only [hcand .mu (by decide)]
  | eta =>
    have htot : (run D m P (extend D .eta (before S .eta w))).total = (run D m P w).total := by
      simp only [run, earlierHistory D w .eta .eta (by decide)]
    unfold msg play adaptiveStrategy fixedStrategy; dsimp only
    funext k; apply Subtype.ext; simp only [hcand .eta (by decide), totalError, htot]
  | ood =>
    unfold msg play adaptiveStrategy fixedStrategy; dsimp only
    exact congrArg (fun R => (circle_candidates _ (D.b.injective.comp (distinctNodes D C₀)) R).choose)
      (hword .ood (by decide))
  | affineBatch =>
    have hans : (run D m P (extend D .affineBatch (before S .affineBatch w))).answers = (run D m P w).answers := by
      funext i; simp only [run, earlierHistory D w .ood .affineBatch (by decide),
        earlierHistory D w .affineBatch .affineBatch (by decide)]
    exact htests hans (hcand .affineBatch (by decide))
  | kappa =>
    have hans : (run D m P (extend D .kappa (before S .kappa w))).answers = (run D m P w).answers := by
      funext i; simp only [run, earlierHistory D w .ood .kappa (by decide),
        earlierHistory D w .affineBatch .kappa (by decide)]
    have hin : (run D m P (extend D .kappa (before S .kappa w))).inactive = (run D m P w).inactive := by
      simp only [run, earlierHistory D w .kappa .kappa (by decide)]
    exact hkappa hans hin (hcand .kappa (by decide))
  | fold₀ =>
    have hf : (run D m P (extend D .fold₀ (before S .fold₀ w))).first = (run D m P w).first := by
      simp only [run, earlierHistory D w .fold₀ .fold₀ (by decide)]
    exact hfirst (hBword .fold₀ (by decide)) hf (hcand .fold₀ (by decide))
  | fold₁ =>
    have hv : (run D m P (extend D .fold₁ (before S .fold₁ w))).V = (run D m P w).V := by
      simp only [run, earlierHistory D w .fold₁ .fold₁ (by decide)]
    have hs : (run D m P (extend D .fold₁ (before S .fold₁ w))).second = (run D m P w).second := by
      simp only [run, earlierHistory D w .fold₁ .fold₁ (by decide)]
    exact hsecond hv hs (hcand .fold₁ (by decide))
  | queries =>
    change (support D m (run D m P (extend D .queries (before S .queries w)))
      (extend D .queries (before S .queries w)) : Finset Line₁) =
      support D m (run D m P w) (extend D .queries (before S .queries w))
    unfold support
    rw [hleft .queries (by decide), hright .queries (by decide)]
  | residual =>
    change (residualTests D (run D m P (extend D .residual (before S .residual w)))
      (extend D .residual (before S .residual w)) : Polys G 2 20) =
      residualTests D (run D m P w) (extend D .residual (before S .residual w))
    funext k; apply Subtype.ext
    unfold residualTests
    dsimp only
    rw [hleft .residual (by decide), hright .residual (by decide)]
  | finalBatch =>
    have hfin : (run D m P (extend D .finalBatch (before S .finalBatch w))).final = (run D m P w).final := by
      simp only [run, earlierHistory D w .queries .finalBatch (by decide)]
    have hsec : (run D m P (extend D .finalBatch (before S .finalBatch w))).second = (run D m P w).second := by
      simp only [run, earlierHistory D w .fold₁ .finalBatch (by decide)]
    change (pairTest D s (run D m P (extend D .finalBatch (before S .finalBatch w)))
      (extend D .finalBatch (before S .finalBatch w)) : Polys G 1 1) =
      pairTest D s (run D m P w) (extend D .finalBatch (before S .finalBatch w))
    funext k; apply Subtype.ext
    unfold pairTest lastError secondOut queryClaim
    dsimp only
    rw [hrightVal .finalBatch (by decide), hfin, hsec]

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
