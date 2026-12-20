import P14.Prior
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) (i : Fin 8)
theorem independentAt {A B : Type} [Fintype A] [Nonempty A]
    (g : (Fin 8 → A) → B) (U : B → Prop) (T : B → PMF Bool) (z : A → PMF Bool)
    (past : ∀ b d, (∀ j, j ≠ i → b j = d j) → U (g b) = U (g d))
    (take : ∀ b, U (g b) → T (g b) = z (b i)) :
    let q := (uniformOfFintype (Fin 8 → A)).map g
    yes (q.bind (selectTest U T)) = yes (q.bind (indicator U)) *
      yes ((uniformOfFintype A).bind z) := by
  intro q
  let P := Equiv.piSplitAt i (fun _ => A)
  let a : A := Classical.arbitrary _
  unfold q
  rw [PMF.bind_map,PMF.bind_map,split P,split P (indicator U ∘ g),
    PMF.bind_comm,PMF.bind_comm (p := uniformOfFintype A),yes_bind,yes_bind]
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc]
  apply congrArg (_ * ·)
  let f := fun b => P.symm (b,r)
  have same (b) : U (g (f b)) ↔ U (g (f a)) :=
    Iff.of_eq (past _ _ (by intro j hj; simp [f,P,Equiv.piSplitAt,hj]))
  have atI (b) : f b i = b := congrArg Prod.fst (P.apply_symm_apply (b,r))
  change yes ((uniformOfFintype A).bind fun b => selectTest U T (g (f b))) =
    yes ((uniformOfFintype A).bind fun b => indicator U (g (f b))) * _
  by_cases hit : U (g (f a))
  · have ok (b) := (same b).mpr hit
    have eq (b) : selectTest U T (g (f b)) = z b := by rw [selectTest,if_pos (ok b),take _ (ok b),atI]
    have one (b) : indicator U (g (f b)) = PMF.pure true := by rw [indicator,decide_eq_true (ok b)]
    simp only [eq,one,PMF.bind_const,show yes (PMF.pure true) = 1 by simp [yes],one_mul]
  · have no (b) := mt (same b).mp hit
    have eq (b) : selectTest U T (g (f b)) = PMF.pure false := if_neg (no b)
    have zero (b) : indicator U (g (f b)) = PMF.pure false := by rw [indicator,decide_eq_false (no b)]
    simp only [eq,zero,PMF.bind_const,show yes (PMF.pure false) = 0 by simp [yes],zero_mul]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
