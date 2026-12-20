import F2AverageReplies

/-! Charge the missed wins even when the simulated public answers differ.
Only large sets of distinct missed keys can still cost mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal IdealKeyRecovery F2Reduction
open UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
attribute [local irreducible] Finset.univ

def trim {X : Type} (t : Finset X) (cap : Nat) : Finset X :=
  if t.card ≤ cap then t else ∅

private theorem trim_card {X : Type} (t : Finset X) (cap : Nat) :
    ((trim t cap).card:ℚ) ≤ cap := by
  unfold trim
  split
  · rename_i h
    exact_mod_cast h
  · simp

private theorem trim_mem {X : Type} (t : Finset X) (cap : Nat) (k : X)
    (h : t.card ≤ cap) (e : k ∈ t) : k ∈ trim t cap := by
  rw [trim,ite_eq_left h]
  exact e

private theorem small_set {Ω A : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)
    (hu : KeyUniformIndep L key aux) (s : A → Finset Key) (cap : Nat) :
    L.mass (fun w => key w ∈ trim (s (aux w)) cap) ≤ (cap:ℚ)/p8 := by
  rw [fibre_charge L key aux hu (fun a => trim (s a) cap)]
  exact div_le_div_of_nonneg_right
    (expectation_le_const _ _ _ (fun w => trim_card (s (aux w)) cap))
    (by norm_num [p8,MerkleForest.poseidon2DigestCard])

private theorem member_fibre {Ω A : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)
    (E : Ω → Prop) (w : Ω) (hw : w ∈ L.weights.map Prod.fst) (he : E w) :
    key w ∈ fibre L key aux E (aux w) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,rfl,he,rfl⟩

theorem small_fibres {Ω A : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)
    (hu : KeyUniformIndep L key aux) (E : Ω → Prop) (cap : Nat) :
    L.mass (fun w => E w ∧ (fibre L key aux E (aux w)).card ≤ cap) ≤ (cap:ℚ)/p8 := by
  apply le_trans _ (small_set L key aux hu (fibre L key aux E) cap)
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  exact trim_mem _ _ _ he.2 (member_fibre L key aux E w hw he.1)

variable {Ω : Type} {U : Nat} {A Q T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, Ω → Q i → Option AspisRR.Public)
    (E : Ω → Prop)

def missAt (i : Fin U) := exceptional (D i) (fun w => key w i) (aux i) (O i) E
def width (i : Fin U) (a : A i) :=
  (fibre L (fun w => key w i) (aux i) (missAt key aux D O E i) a).card

def overflow (cap : Nat) (w : Ω) :=
  ∃ i, missAt key aux D O E i w ∧ cap < width L key aux D O E i (aux i w)

theorem missed_capacity (cap : Nat)
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (cands : Ω → List (AspisRR.Public × Wspend))
    (hOne : ∀ w ∈ L.weights.map Prod.fst, (cands w).length ≤ 1)
    (hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst, cands w = (D i).realCands (aux i w) (O i w))
    (hk : ∀ w ∈ L.weights.map Prod.fst, E w → ∃ i x v, (x,v) ∈ cands w ∧ v.sk = key w i)
    (hm : ∀ w ∈ L.weights.map Prod.fst, E w →
      ¬ ∃ i, ((D i).toSim.toQAlg.toAlg.output (key w i) (aux i w)).1 = key w i) :
    L.mass E ≤ (U:ℚ) * ((cap:ℚ)/p8) + L.mass (overflow L key aux D O E cap) := by
  let B := fun i w => missAt key aux D O E i w ∧ width L key aux D O E i (aux i w) ≤ cap
  have hb : L.mass (fun w => ∃ i, B i w) ≤ (U:ℚ) * ((cap:ℚ)/p8) :=
    mass_exists_fin_le L B _ (fun i => small_fibres L _ _ (hu i) _ _)
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L (fun w => ∃ i, B i w)
    (overflow L key aux D O E cap)).trans (add_le_add hb le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  obtain ⟨i,x,v,hv,hkey⟩ := hk w hw he
  have hr : decodedKey (D i) (aux i w) (readLog (D i) (aux i) (O i) w) = key w i := by
    rw [readLog,decoded_real,← hReal i w hw]
    exact firstKey_unique _ _ (hOne w hw) ⟨x,v,hv,hkey⟩
  have hs : decodedKey (D i) (aux i w) (simLog (D i) (fun w => key w i) (aux i) w) ≠ key w i := by
    rw [simLog,decoded_sim]
    exact fun h => hm w hw he ⟨i,h⟩
  have hx : missAt key aux D O E i w :=
    ⟨he,fun e => hs (e ▸ hr),hr,hs⟩
  rcases le_or_gt (width L key aux D O E i (aux i w)) cap with h | h
  · exact Or.inl ⟨i,hx,h⟩
  · exact Or.inr ⟨i,hx,h⟩

set_option exponentiation.threshold 512 in
theorem capacity_budget (N m U cap : Nat) (hn : 3*2^110 ≤ N) (hN : N ≤ 2^113+2^33)
    (hm : m ≤ 2^21) (hu : U ≤ 2^32) (hc : U * cap ≤ 2^226) :
    epsB4 U N + epsP2Coll N + m * (16/17:ℚ)^512 + U*((cap:ℚ)/p8) ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hl : (3*2^110:ℚ) ≤ N := by exact_mod_cast hn
  have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hN
  have hcap : (U:ℚ)*cap ≤ 2^226 := by exact_mod_cast hc
  have hrows : (m:ℚ) ≤ 2^21 := by exact_mod_cast hm
  have hkeys : (U:ℚ) ≤ 2^32 := by exact_mod_cast hu
  have h1 := mul_le_mul_of_nonneg_right hkeys (by positivity : (0:ℚ) ≤ N + 1)
  have h2 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N)
  have h3 := mul_le_mul_of_nonneg_right hrows (by positivity : (0:ℚ) ≤ (16/17)^512)
  norm_num [epsB4,epsKeyRec,p8,epsP2Coll,MerkleForest.poseidon2BirthdayBound,
    MerkleForest.poseidon2DigestCard] at h3 ⊢
  linarith only [hl,hcap,h1,h2,h3]

#print axioms small_fibres
#print axioms missed_capacity
#print axioms capacity_budget
end AspisE2E.F2Average
