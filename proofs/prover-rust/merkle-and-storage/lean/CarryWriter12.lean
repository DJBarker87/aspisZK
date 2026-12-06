import SpongeRead12
import ScalarSelectors12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def CarryFrom12 (f : Nat) : Prop := f ∈ [1,2,25,27,28,30,31]

theorem carry_pre_step12 w p (f t : Usize) (hf : CarryFrom12 f.val) (ht : t.val = f.val+1) :
    sponge_pre w p t = (do
      let pre ← sponge_pre w p f
      let chunk ← schunk w p f
      let len ← sclen f
      sponge_step pre chunk len) := by
  have ff : f.val=1 ∨ f.val=2 ∨ f.val=25 ∨ f.val=27 ∨ f.val=28 ∨ f.val=30 ∨ f.val=31 := by
    simpa [CarryFrom12] using hf
  rcases ff with hf | hf | hf | hf | hf | hf | hf
  · have ef : f = 1#usize := UScalar.eq_of_val_eq hf
    have et : t = 2#usize := UScalar.eq_of_val_eq (by change t.val = 2; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 2#usize := UScalar.eq_of_val_eq hf
    have et : t = 3#usize := UScalar.eq_of_val_eq (by change t.val = 3; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 25#usize := UScalar.eq_of_val_eq hf
    have et : t = 26#usize := UScalar.eq_of_val_eq (by change t.val = 26; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 27#usize := UScalar.eq_of_val_eq hf
    have et : t = 28#usize := UScalar.eq_of_val_eq (by change t.val = 28; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 28#usize := UScalar.eq_of_val_eq hf
    have et : t = 29#usize := UScalar.eq_of_val_eq (by change t.val = 29; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 30#usize := UScalar.eq_of_val_eq hf
    have et : t = 31#usize := UScalar.eq_of_val_eq (by change t.val = 31; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]
  · have ef : f = 31#usize := UScalar.eq_of_val_eq hf
    have et : t = 32#usize := UScalar.eq_of_val_eq (by change t.val = 32; omega)
    subst f
    subst t
    simp [sponge_pre,bind_assoc]

 theorem carry_node_false12 (std : StdRangeInclusiveContains) h
    (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 32)) : node_kind h = ok false := by
  apply (node_kind_false_boundary h).mpr
  constructor <;> rw [inclusiveRow_draft std]
  all_goals
    have hn : ¬((4#usize) ≤ h ∧ h ≤ 24#usize) := by change ¬(4 ≤ h.val ∧ h.val ≤ 24); omega
    have hn' : ¬((33#usize) ≤ h ∧ h ≤ 56#usize) := by change ¬(33 ≤ h.val ∧ h.val ≤ 56); omega
    simp only [hn,hn',decide_false]

theorem carry_zero_false12 (std : StdRangeInclusiveContains) p f t
    (hf : CarryFrom12 f.val) (ht : t.val = f.val+1)
    (active : (f.val=27 ∨ f.val=28) → p.transfer = true) :
    zero_kind p f = ok false ∧ zero_kind p t = ok false := by
  have ff : f.val=1 ∨ f.val=2 ∨ f.val=25 ∨ f.val=27 ∨ f.val=28 ∨ f.val=30 ∨ f.val=31 := by
    simpa [CarryFrom12] using hf
  have helper (h : Usize) (outside : ¬(27 ≤ h.val ∧ h.val ≤ 29)) : zero_kind p h = ok false := by
    apply (zero_kind_false_boundary p h).mpr
    cases hp : p.transfer
    · right
      refine ⟨rfl,?_⟩
      rw [inclusiveRow_draft std]
      have ne : ¬(27#usize ≤ h ∧ h ≤ 29#usize) := outside
      simp only [ne,decide_false]
    · exact Or.inl rfl
  by_cases hp : p.transfer = true
  · constructor <;> apply (zero_kind_false_boundary p _).mpr <;> exact Or.inl hp
  · have nf : ¬(f.val=27 ∨ f.val=28) := fun h => hp (active h)
    exact ⟨helper f (by omega),helper t (by omega)⟩

theorem carry_writer_equal12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    w p f t bf bt (hf : CarryFrom12 f.val) (ht : t.val=f.val+1)
    (active : (f.val=27 ∨ f.val=28) → p.transfer=true)
    (hbf : rust_writer_chain w p f = ok bf) (hbt : rust_writer_chain w p t = ok bt) :
    ∀ k, k < 16 → bf[176+k]! = bt[k]! := by
  have ff : f.val=1 ∨ f.val=2 ∨ f.val=25 ∨ f.val=27 ∨ f.val=28 ∨ f.val=30 ∨ f.val=31 := by
    simpa [CarryFrom12] using hf
  have nf := carry_node_false12 std f (by omega)
  have nt := carry_node_false12 std t (by omega)
  obtain ⟨zf,zt⟩ := carry_zero_false12 std p f t hf ht active
  have source := hbf
  unfold rust_writer_chain at hbf
  simp only [nf,zf,bind_ok,Bool.false_eq_true,↓reduceIte] at hbf
  obtain ⟨pre,hpre,hbf⟩ := I1.bind_returns _ _ _ hbf
  obtain ⟨chunk,hchunk,hbf⟩ := I1.bind_returns _ _ _ hbf
  obtain ⟨len,hlen,hbf⟩ := I1.bind_returns _ _ _ hbf
  obtain ⟨ab,hab,hbf⟩ := I1.bind_returns _ _ _ hbf
  obtain ⟨rounds,hperm,hbf⟩ := I1.bind_returns _ _ _ hbf
  obtain ⟨preT,chunkT,lenT,abT,roundsT,hpreT,rest⟩ :=
    writer_sponge_inputs12 platform w p t bt nt zt hbt
  rw [carry_pre_step12 w p f t hf ht,hpre] at hpreT
  simp only [bind_ok] at hpreT
  rw [hchunk] at hpreT
  simp only [bind_ok] at hpreT
  rw [hlen] at hpreT
  simp only [bind_ok,sponge_step] at hpreT
  rw [hab] at hpreT
  simp only [bind_ok] at hpreT
  rw [hperm] at hpreT
  simp only [bind_ok] at hpreT
  have read := index_read _ _ _ hpreT
  intro k hk
  have outread := block_output_read platform pre ab rounds bf hbf k hk
  have targetread := rest.2.2.2.2.1 k hk
  rw [targetread,read]
  exact outread

#print axioms carry_pre_step12
#print axioms carry_node_false12
#print axioms carry_zero_false12
#print axioms carry_writer_equal12
end I2
