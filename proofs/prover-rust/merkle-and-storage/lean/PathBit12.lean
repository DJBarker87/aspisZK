import OccupancyBank12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem path_bit_bank12 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (hp : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l) :
    bankWord9 c 0 913 = w.bits[0]! := by
  obtain ⟨pt',hpt',read⟩ := native_registry_path_read platform w p _ _ _ hs 0#usize 913#usize 913#usize
    (by decide) (by decide) (by decide) (by decide)
  have eq : pt'=pt := Result.ok_injective (hpt'.symm.trans hpt)
  subst pt'
  have bit := (hp 0 (by decide)).1
  have rb : bankWord9 c 0 913 = pt.path[16]! := by simpa [bankWord9] using read
  exact rb.trans (by simpa [pathBase,pathRow] using bit)

#print axioms path_bit_bank12
end I2
