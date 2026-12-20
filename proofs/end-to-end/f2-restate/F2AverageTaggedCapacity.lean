import F2AverageUncapped

/-! Specialize the diversity charge to the old missed-win residual.
Keep the private tag out of every callback and auxiliary input. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal F2Reduction
open AspisR1.SpendRelation (Wspend)

variable {I : Type} {B : I → Type} {U : Nat} {A Q T J : Fin U → Type}
    (Phi : Law (Record I)) (L : ∀ i, Law (B i))
    (key : (Σ i, B i) → Fin U → Key) (aux : ∀ i, (Σ j, B j) → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, (Σ j, B j) → Q i → Option AspisRR.Public)
    (handed : (Σ i, B i) → List AspisRR.Public) (cands : (Σ i, B i) → List (AspisRR.Public × Wspend))
    (F : (Σ i, B i) → Prop)

theorem tagged_capacity (d cap : Nat)
    (hHon : ∀ w ∈ (originalDraw Phi L).weights.map Prod.fst,
      ∀ u ∈ (handed w).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hOne : ∀ w ∈ (originalDraw Phi L).weights.map Prod.fst, (cands w).length ≤ 1)
    (hReal : ∀ i, ∀ w ∈ (originalDraw Phi L).weights.map Prod.fst,
      cands w = (D i).realCands (aux i w) (O i w))
    (hUnif : ∀ i, KeyUniformIndep (originalDraw Phi L) (fun w => key w i) (aux i))
    (hCollRed : ∀ w ∈ (originalDraw Phi L).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (cands w) → F w) :
    let E := missed (win handed cands) (guessed key aux D) F d
    let drop := untag (D := B)
    (privateDraw Phi L).mass E ≤ (U:ℚ)*((cap:ℚ)/p8) +
      (privateDraw Phi L).mass (overflow (privateDraw Phi L) (key ∘ drop)
        (fun i => aux i ∘ drop) D (fun i => O i ∘ drop) E cap) := by
  intro E drop
  apply missed_capacity _ _ _ _ _ E cap
    (fun i => (untag_unif Phi L _ _).mpr (hUnif i)) (cands ∘ drop)
    (fun a ha => hOne _ (untag_support Phi L a ha))
    (fun i a ha => hReal i _ (untag_support Phi L a ha))
  · intro a ha he
    exact win_candidate _ key handed cands F hHon hCollRed _ (untag_support Phi L a ha)
      he.2.2.1 he.2.2.2.2
  · exact fun _ _ he => he.2.2.2.1

theorem tagged_absorb (N m cap : Nat) (hn : 3*2^110 ≤ N) (hN : N ≤ 2^113+2^33)
    (hm : m ≤ 2^21) (hu : U ≤ 2^32) (hc : U * cap ≤ 2^226)
    (W G C R Z : ℚ) (hw : W ≤ G + C + m * (16/17:ℚ)^512 + R)
    (hg : G ≤ epsB4 U N) (hf : C ≤ UtxoConservation.epsP2Coll N)
    (hr : R ≤ (U:ℚ)*((cap:ℚ)/p8) + Z) :
    W ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 + Z := by
  apply hw.trans
  apply le_trans (add_le_add (add_le_add (add_le_add hg hf) le_rfl) hr)
  rw [← add_assoc]
  exact add_le_add (capacity_budget N m U cap hn hN hm hu hc) le_rfl

#print axioms tagged_capacity
#print axioms tagged_absorb
end AspisE2E.F2Average
