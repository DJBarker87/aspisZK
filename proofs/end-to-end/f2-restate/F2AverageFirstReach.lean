import F2AverageFirstLaw

/-! Sufficient correspondence only on simulated requests of a responsible
slot on residual draws. No handling of off-path answer functions is needed. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall F2Law F2Reduction WitnessHardnessN1

variable {Ω : Type} {U : Nat} {A Q T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, Ω → Q i → Option AspisRR.Public)
    (obs : Ω → Observation) (R : Ω → Prop)

def reachedError (w : Ω) :=
  R w ∧ ¬ guessed key aux D w ∧ ∃ i, firstKey (obs w).cands = key w i ∧
    let S := (D i).ans (aux i w) ((D i).table (aux i w) (key w i))
    ∃ q, Sum.inr (q,S q) ∈ path S ((D i).adv (aux i w)) ∧ O i w q ≠ S q

theorem reached_bound (QA : Nat) :
    L.mass (cutLoss key aux D O obs R QA) ≤ L.mass (reachedError key aux D O obs R) := by
  apply AspisRR.RealDelivered.mass_mono_support
  rintro w _ ⟨hr,hg,i,hi,l,q,t,u,hq,_,hs,_⟩
  refine ⟨hr,hg,i,hi,q,?_,hq⟩
  rw [hs]
  exact List.mem_append.mpr (Or.inr List.mem_cons_self)

theorem reached_agreement (QA : Nat)
    (h : ∀ w ∈ L.weights.map Prod.fst, R w → ∀ i, firstKey (obs w).cands = key w i →
      let S := (D i).ans (aux i w) ((D i).table (aux i w) (key w i))
      ∀ q, Sum.inr (q,S q) ∈ path S ((D i).adv (aux i w)) → O i w q = S q) :
    L.mass (cutLoss key aux D O obs R QA) ≤ 0 := by
  apply (reached_bound L key aux D O obs R QA).trans
  have he : L.mass (reachedError key aux D O obs R) = L.mass (fun _ => False) := by
    apply HonestCall.Rev2.mass_congr_support
    intro w hw
    constructor
    · rintro ⟨hr,_,i,hi,q,hq,hn⟩
      exact hn (h w hw hr i hi q hq)
    · exact False.elim
  rw [he]
  simp [Law.mass]

#print axioms reached_bound
#print axioms reached_agreement
end AspisE2E.F2Average
