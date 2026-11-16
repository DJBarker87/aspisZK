import AspisFirstPhysicalDefinitions
import AspisFirstPhysicalAlgebra

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The 29 physical lane values, prior to any global-word identification.
The split is the real source layout: 26 M31 lanes, then three QM31 lanes. -/
noncomputable def firstPhysicalWord (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (l : Fin 29) (s : Fin 4) : AspisWideTower.WideExact :=
  if hb : l.val < 26 then
    let q := firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
    algebraMap QM31Exact AspisWideTower.WideExact
      (firstBase ((firstBaseLaneWord q ⟨l.val,hb⟩ s).val : M31Exact))
  else
    let q := firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
    algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (firstExtensionK q (l.val-26) s))

theorem first_physical_word_base (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (a : Fin 26) (s : Fin 4) :
    firstPhysicalWord openings hlen j ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ s =
      algebraMap QM31Exact AspisWideTower.WideExact
        (firstBase ((firstBaseLaneWord (firstQuery480 openings j
          (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)) a s).val : M31Exact)) := by
  simp only [firstPhysicalWord,a.isLt,_root_.dite_true]

theorem first_physical_word_extension (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (w : Fin 3) (s : Fin 4) :
    firstPhysicalWord openings hlen j ⟨26+w.val,by have := w.isLt; omega⟩ s =
      algebraMap QM31Exact AspisWideTower.WideExact
        (absQM31 (firstExtensionK (firstQuery608 openings j
          (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)) w.val s)) := by
  simp only [firstPhysicalWord,show ¬26+w.val < 26 by omega,_root_.dite_false,Nat.add_sub_cancel_left]

theorem first_physical_base_signed_map (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (a : Fin 26) (k : Fin 4) :
    algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalBaseSigned openings hlen j a k) =
      firstSigned (firstPhysicalWord openings hlen j ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ 0)
        (firstPhysicalWord openings hlen j ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ 1)
        (firstPhysicalWord openings hlen j ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ 2)
        (firstPhysicalWord openings hlen j ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ 3) k := by
  rw [first_physical_word_base,first_physical_word_base,first_physical_word_base,first_physical_word_base]
  simpa only [firstPhysicalBaseSigned,firstBaseHom,firstBase,RingHom.comp_apply] using
    first_signed_map ((algebraMap QM31Exact AspisWideTower.WideExact).comp firstBaseHom) _ _ _ _ k

theorem first_physical_extension_signed_map (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (j : Fin 22) (w : Fin 3) (k : Fin 4) :
    algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalExtensionSigned openings hlen j w k) =
      firstSigned (firstPhysicalWord openings hlen j ⟨26+w.val,by have := w.isLt; omega⟩ 0)
        (firstPhysicalWord openings hlen j ⟨26+w.val,by have := w.isLt; omega⟩ 1)
        (firstPhysicalWord openings hlen j ⟨26+w.val,by have := w.isLt; omega⟩ 2)
        (firstPhysicalWord openings hlen j ⟨26+w.val,by have := w.isLt; omega⟩ 3) k := by
  rw [first_physical_word_extension,first_physical_word_extension,first_physical_word_extension,first_physical_word_extension]
  exact first_signed_map (algebraMap QM31Exact AspisWideTower.WideExact) _ _ _ _ k

#print axioms first_physical_word_base
#print axioms first_physical_word_extension
#print axioms first_physical_base_signed_map
#print axioms first_physical_extension_signed_map
end AspisRefine
