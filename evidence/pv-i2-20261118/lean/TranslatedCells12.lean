import ShiftLimb12
import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem limb_map_read12 (xs : List PoolV1PairTupleLimbV1) i (hi : i < xs.length) :
    (xs.map translatedLimb12)[i]! = translatedLimb12 xs[i]! := by
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

theorem translated_cells12 (platform : I1.PlatformWord64) row start count original out
    (hr : row.val < 976) (hc : count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count false = ok original)
    (ht : translate_aux_tuple original = ok out) :
    aspis_statement.pool_v1.pair_trace.tuple_cells (shiftedRow12 row) start count false = ok out := by
  obtain ⟨mapped,hm,rm,lm⟩ := translate_tuple_map12 original
  have eq : mapped = out := Result.ok_injective (hm.symm.trans ht)
  subst mapped
  obtain ⟨candidate,hnew,rnew⟩ := legacy_tuple_cells_total10 (shiftedRow12 row) start count hc false
  have old := h
  rw [legacy_tuple_cells_eq_forest10] at old
  obtain ⟨limbs,hl,originaleq⟩ := tuple_cells_bank row start count false original old
  have rows : out.row = candidate.row := by
    rw [rnew]
    rw [originaleq] at rm
    exact rm.trans (shifted_tag12 platform row hr)
  have arreq : out.limbs = candidate.limbs := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem (by simp [Array.length])
    intro i hi hn
    have ib : i < 16 := by simpa [Array.length] using hi
    have iv := usizen9_val i (by omega)
    have op := tuple_cells_read12 platform row start count original hc old (usizen9 i) (by rw [iv]; exact ib)
    have np := hnew
    rw [legacy_tuple_cells_eq_forest10] at np
    have nr := tuple_cells_read12 platform (shiftedRow12 row) start count candidate hc np (usizen9 i) (by rw [iv]; exact ib)
    have ii : i < original.limbs.val.length := by simpa [Array.length] using ib
    have mappedread : out.limbs[i]! = translatedLimb12 original.limbs[i]! := by
      rw [Array.getElem!_Nat_eq,lm,limb_map_read12 _ i ii,←Array.getElem!_Nat_eq]
    have cells : out.limbs[i]! = candidate.limbs[i]! := by
      rw [mappedread]
      rw [iv] at op nr
      rw [op,nr]
      split
      · exact shifted_limb12 platform row start (usizen9 i) hr
      · rfl
    simpa only [Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem hi),
      List.getElem!_of_getElem? (List.getElem?_eq_getElem hn)] using cells
  have tupleeq : out = candidate := by
    cases out with
    | mk r a =>
      cases candidate with
      | mk s b =>
        simp only at rows arreq
        cases rows
        cases arreq
        rfl
  simpa only [tupleeq] using hnew

#print axioms translated_cells12
end I2
