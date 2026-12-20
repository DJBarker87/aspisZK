import F2AverageRouteRows

/-! Reduce overflow to long public paths or many varying routed rows.
The latter count uses only supported draws with a responsible slot. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical HonestCall ManySpend.FiniteLaw
open F2Fac F2Reduction F2Law F2WitnessIdeal WitnessHardnessN1
open UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ

variable {Ω : Type} {U : Nat} {A T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) Query (T i) (J i)) (tbl : Ω → Table)
    (obs : Ω → Observation) (R : Ω → Prop) (QA M m d : Nat)

def wide (w : Ω) :=
  cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA w ∧
  ∀ i, splitAt key aux D tbl obs QA i w →
    m < (replies (answer (tbl w)) ((D i).adv (aux i w))).length ∨
    d < (live M (eligible L key aux D tbl obs R QA i (aux i w))).card

theorem excess_wide (hM : 0 < M)
    (ht : ∀ w ∈ L.weights.map Prod.fst, ∀ n, tbl w n = tbl w (min n (M-1))) :
    L.mass (excess L key aux D tbl obs R QA (fun _ _ => reject) m d) ≤
      L.mass (wide L key aux D tbl obs R QA M m d) := by
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw h
  refine ⟨h.1,fun i hi => ?_⟩
  let P := eligible L key aux D tbl obs R QA i (aux i w)
  have hp : bounded M P := by
    rintro _ ⟨v,hv,_,_,_,_,rfl⟩
    exact ht _ hv
  have hmem : P (tbl w) := ⟨w,hw,rfl,h.1.1,h.1.2.1,hi,rfl⟩
  by_contra! e
  apply h.2 i hi
  exact ⟨(effort_le reject _ _ P).2.trans e.1,(errors_live M hM _ _ P hp hmem).trans e.2⟩

theorem route_budget (N t b n : Nat) (hn : N ≤ 2^113+2^33)
    (c d : ℚ) (hc : c ≤ 2^20 * ((min 8000 (N+1):Nat)/p8))
    (hd : d ≤ 2^20 * (((t*b:Nat):ℚ)/p8))
    (h : min 8000 (N+1) + t*b + n ≤ 2^95*N + 2^11) :
    epsP2Coll N + c + d + epsB4 (2^20) N + ((2^20:Nat):ℚ)*((n:ℚ)/p8) ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  rw [add_comm _ (epsB4 _ _),add_assoc (epsP2Coll N),← add_assoc,add_assoc]
  apply le_trans _ (full_capacity N (2^20) (2^95*N + 2^11) hn (by norm_num) (schedule_capacity N))
  apply add_le_add le_rfl
  apply (add_le_add (add_le_add hc hd) le_rfl).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_add,← mul_add,← add_div,← add_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ p8_pos.le
  exact_mod_cast h

theorem ten_rows (N t b : Nat) (hn : 2^108 ≤ N) (ht : t ≤ 2^20) (hb : b ≤ 2^100) :
    min 8000 (N+1) + t*b + leaves (2^20) 10 ≤ 2^95*N + 2^11 := by
  have h := Nat.mul_le_mul ht hb
  have h' := leaves_power (2^20) 10
  omega

#print axioms excess_wide
#print axioms route_budget
#print axioms ten_rows
end AspisE2E.F2Average.Routing
