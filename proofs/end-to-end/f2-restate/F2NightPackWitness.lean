import F2NightPackTape
import F2NightRetryWitness

/-! The existing refused-pair witness exercises the full retained pack on
one side of the first draw. The tape suffix contributes no work. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber

attribute [local irreducible] meteredRetryTape meteredTowerTape

private theorem towerTape_of_first_refusal (n : Nat) (xs : ActualWidePairInputTape (n + 1))
    (h : meteredRetryTape (n + 1) xs = ((none, 1), ⟨24, 1⟩)) :
    meteredTowerTape (n + 1) xs = ((none, 1), 24, ⟨8, 8, 4, 2, 1⟩) := by
  rw [meteredTowerTape_spec, h]
  rfl

theorem towerTape_first_refusal_one_pack (n : Nat) :
    ∃ xs : ActualWidePairInputTape (n + 1),
      meteredTowerTape (n + 1) xs = ((none, 1), 24, ⟨8, 8, 4, 2, 1⟩) :=
  ⟨_, towerTape_of_first_refusal n _ (retryTape_first_refusal_one_pack n)⟩

#print axioms towerTape_first_refusal_one_pack

end AspisE2E.F2Night
