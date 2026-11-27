import AspisFirstBaseSum
import AspisFirstCoefficientsStep
import AspisFirstExtensionLoop
import AspisFirstRightRead

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstPhysicalCircle (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (j : Fin 22) (k : Fin 4) : QM31Exact :=
  firstCircle (absQM31 rho ^ j.val)
    ((geometryQueryModel (queries.val.getD j.val 0#u32) ⟨0,by decide⟩)⁻¹)
    ((geometryQueryModel (queries.val.getD j.val 0#u32) ⟨1,by decide⟩)⁻¹) k

noncomputable def firstPhysicalBaseSigned (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (a : Fin 26) (k : Fin 4) : QM31Exact :=
  let q := firstQuery480 openings j
    (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
  firstBase (firstSigned ((firstBaseLaneWord q a 0).val : M31Exact)
    ((firstBaseLaneWord q a 1).val : M31Exact) ((firstBaseLaneWord q a 2).val : M31Exact)
    ((firstBaseLaneWord q a 3).val : M31Exact) k)

noncomputable def firstPhysicalExtensionSigned (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (which : Fin 3) (k : Fin 4) : QM31Exact :=
  let q := firstQuery608 openings j
    (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
  firstSigned (absQM31 (firstExtensionK q which.val 0)) (absQM31 (firstExtensionK q which.val 1))
    (absQM31 (firstExtensionK q which.val 2)) (absQM31 (firstExtensionK q which.val 3)) k

/-- Exact physical-source finite expression. It retains all physical query
positions, including potentially inconsistent repeated-parent V regions. -/
noncomputable def firstPhysicalChannel (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (k : Fin 4) : AspisWideTower.WideExact :=
  (∑ a : Fin 26, absE (g.val[a.val]'(by simpa using Nat.lt_trans a.isLt (by decide : 26 < 29))) *
    algebraMap QM31Exact AspisWideTower.WideExact
      (∑ j : Fin 22, firstPhysicalCircle queries rho j k * firstPhysicalBaseSigned openings hlen j a k)) +
  ∑ w : Fin 3, absE (g.val[26+w.val]'(by simpa using Nat.add_lt_add_left w.isLt 26)) *
    algebraMap QM31Exact AspisWideTower.WideExact
      (∑ j : Fin 22, firstPhysicalCircle queries rho j k * firstPhysicalExtensionSigned openings hlen j w k)

noncomputable def firstPhysicalRhs (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) : AspisWideTower.WideExact :=
  ∑ j : Fin 22, firstRightValue (Parser.byteSlice openings (j.val*832) 832)
    ⟨(queries.val[j.val]'(by simp)).val%4,Nat.mod_lt _ (by decide)⟩ *
      algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho ^ j.val)

end AspisRefine
