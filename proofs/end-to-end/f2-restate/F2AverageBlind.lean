import F2AverageQueryLaw

/-! An auxiliary-only replay has a proved N1 comparison. It can be
a different draw at each auxiliary input. The agreement needed is
membership of the one owner input, with no comparison of suffixes. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open IdealKeyRecovery F2WitnessIdeal F2CountExt WitnessHardnessN1
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)
attribute [local irreducible] Finset.univ

variable {Ω A R : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)

def blind (t : A → PermQ M31Exact R) : Prepare A where
  salts := fun _ => []
  build := fun a _ _ => .ret ((t a).map (fun _ => ()))

theorem blind_inputs (t : A → PermQ M31Exact R) (a : A) (k : Key) :
    (blind t).inputs a k = qs poseidonPermutation (t a) := by
  change qs poseidonPermutation ((t a).map (fun _ => ())) = _
  exact qs_map _ _ _

theorem blind_n1 (t : A → PermQ M31Exact R) (N j : Nat) :
    N1KeyRecovery L key aux ((blind t).select N j) N := by
  intro hu _
  let g := fun a => (((blind t).select N j).output 0 a).1
  have h : L.mass (fun w => (((blind t).select N j).output (key w) (aux w)).1 = key w) ≤
      L.mass (fun w => key w ∈ ({g (aux w)} : Finset Key)) := by
    apply AspisRR.RealDelivered.mass_mono_support
    intro w _ he
    exact Finset.mem_singleton.mpr he.symm
  rw [fibre_charge L _ _ hu (fun a => {g a})] at h
  simp only [Finset.card_singleton,Nat.cast_one,expectation_const] at h
  exact h.trans (div_le_div_of_nonneg_right (by simp) p8_pos.le)

theorem blind_reaches (t : A → PermQ M31Exact R) (N : Nat) (a : A) (k : Key) :
    (blind t).reaches N a k ↔
      ownerState k ∈ (qs poseidonPermutation (t a)).take (min 8000 (N+1)) := by
  rw [List.mem_iff_getElem]
  have hc : (blind t).cost a k = 0 := rfl
  constructor
  · rintro ⟨j,hb,he⟩
    rw [blind_inputs] at he
    obtain ⟨h,ht⟩ := List.getElem?_eq_some_iff.mp he
    refine ⟨j.val,by rw [List.length_take]; omega,?_⟩
    rw [List.getElem_take]
    exact ht
  · rintro ⟨j,hj,he⟩
    have h := hj
    rw [List.length_take] at h
    rw [List.getElem_take] at he
    refine ⟨⟨j,by omega⟩,by dsimp; omega,?_⟩
    rw [blind_inputs,List.getElem?_eq_getElem (by dsimp; omega)]
    exact congrArg some he

theorem blind_no_violation {U : Nat} {B : Fin U → Type} (keys : Ω → Fin U → Key)
    (views : ∀ i, Ω → B i) (trees : ∀ i, B i → PermQ M31Exact R) (N : Nat) :
    ¬ violated L keys views (fun i => blind (trees i)) N := by
  rintro ⟨i,j,h⟩
  exact h (blind_n1 _ _ _ _ _ _)

#print axioms blind_inputs
#print axioms blind_n1
#print axioms blind_reaches
#print axioms blind_no_violation
end AspisE2E.F2Average
