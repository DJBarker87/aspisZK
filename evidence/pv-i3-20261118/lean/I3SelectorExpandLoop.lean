import I3SelectorExpandStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def expandChild (old : Nat → QM31Exact) (coordinate : QM31Exact) (j : Nat) :=
  old (j/2)*(if j%2=0 then 1-coordinate else coordinate)

theorem selector_expand_loop (platform : I1.PlatformWord64)
    {N : Usize} (before after : Array aspis_core.field.QM31 N)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (coordinate : QM31Exact) (len : Usize)
    (hlen : 2*len.val≤N.val) (hN : N.val≤1024)
    (hp : PreparedQ prepared coordinate) (hb : ∀ q ∈ before.val, CanonQM31 q)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0 before prepared len=ok after) :
    (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ j, j<2*len.val →
      absQM31 after[j]! = expandChild (fun k => absQM31 before[k]!) coordinate j := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0 at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body prepared s.1 s.2)
    (fun s => s.2.val≤len.val ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧
      (∀ j, j<s.2.val → absQM31 s.1[j]! =absQM31 before[j]!) ∧
      ∀ j, 2*s.2.val≤j → j<2*len.val →
        absQM31 s.1[j]! =expandChild (fun k => absQM31 before[k]!) coordinate j)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j, j<2*len.val →
      absQM31 b[j]! =expandChild (fun k => absQM31 before[k]!) coordinate j) ?_
    (before,len) (by dsimp only; refine ⟨le_rfl,hb,by simp,?_⟩; intro j hj hj'; omega) after success
  rintro ⟨b,i⟩ ⟨hi,cb,ep,ec⟩ cf hh
  dsimp only at hi cb ep ec
  by_cases hpos : 0 < i.val
  · cases cf with
    | done out =>
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body at hh
      have cond : i>0#usize := hpos
      simp only [cond,↓reduceIte,lift,bind_ok] at hh
      repeat obtain ⟨_,_,hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
    | cont state =>
      rcases state with ⟨b1,next⟩
      obtain ⟨hn,cb1,eb1⟩ := selector_expand_step platform b b1 prepared coordinate i next
        ⟨hpos,by omega⟩ hN hp cb hh
      dsimp only
      refine ⟨by omega,cb1,?_,?_⟩
      · intro j hj
        rw [eb1 j]
        have h0 : j≠2*(i.val-1) := by omega
        have h1 : j≠2*(i.val-1)+1 := by omega
        rw [ite_eq_right h0,ite_eq_right h1,ep j (by omega)]
      · intro j hj htop
        rw [eb1 j]
        by_cases he : j=2*(i.val-1)
        · rw [ite_eq_left he,ep (i.val-1) (by omega)]
          simp [expandChild,he]
        · rw [ite_eq_right he]
          by_cases ho : j=2*(i.val-1)+1
          · rw [ite_eq_left ho,ep (i.val-1) (by omega)]
            simp only [expandChild,ho]
            rw [show (2*(i.val-1)+1)/2=i.val-1 by omega,show (2*(i.val-1)+1)%2=1 by omega]
            simp
          · rw [ite_eq_right ho,ec j (by omega) htop]
  · unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body at hh
    have cond : ¬i>0#usize := hpos
    simp only [cond,↓reduceIte] at hh
    cases Result.ok_injective hh
    exact ⟨cb,by intro j hj; exact ec j (by omega) hj⟩

#print axioms selector_expand_loop
end I3
