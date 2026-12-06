import AspisSemanticScalarWindows
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

theorem packedWindow_append (xs ys : List QM31Exact) (start g : Nat) :
    packedWindow (xs++ys) start g = packedWindow xs start g +
      packedWindow ys (start+xs.length) g := by
  change R0P.poseidonPackingFormula _ _ (fun k => windowAt (xs++ys) start (4*g+k.val)) = _
  simp_rw [windowAt_append]
  exact packedWindow_add _ _ g

theorem packedWindow_map_mul (xs : List QM31Exact) (w : QM31Exact) (start g : Nat) :
    packedWindow (xs.map (w * ·)) start g = w*packedWindow xs start g := by
  change R0P.poseidonPackingFormula _ _ (fun k => windowAt (xs.map (w * ·)) start (4*g+k.val)) = _
  simp_rw [windowAt_map_mul]
  exact packedWindow_mul _ _ g

/-- An eight-coordinate digest window occupies exactly packed groups 21 and 22. -/
theorem packedWindow_digest (d : Fin 8 → QM31Exact) (g : Nat) :
    packedWindow (List.ofFn d) 84 g =
      (if g=21 then R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)
        AspisWideTower.wideU (fun k : Fin 4 => d ⟨k.val,by omega⟩) else 0) +
      (if g=22 then R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)
        AspisWideTower.wideU (fun k : Fin 4 => d ⟨4+k.val,by omega⟩) else 0) := by
  by_cases h21 : g=21
  · subst g
    rw [if_pos (show (21 : Nat)=21 from rfl),if_neg (by omega : ¬ (21 : Nat)=22),add_zero]
    unfold packedWindow
    apply congrArg (R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU)
    funext k
    have hk := k.isLt
    simp only [if_pos (by omega : 84≤4*21+k.val),
      List.getElem?_eq_getElem (show 4*21+k.val-84 < (List.ofFn d).length from by simpa only [List.length_ofFn] using (show 4*21+k.val-84<8 by omega)),
      List.getElem_ofFn,Option.getD_some]
    apply congrArg d
    apply Fin.ext
    dsimp only
    omega
  · by_cases h22 : g=22
    · subst g
      rw [if_neg h21,if_pos (show (22 : Nat)=22 from rfl),zero_add]
      unfold packedWindow
      apply congrArg (R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU)
      funext k
      have hk := k.isLt
      simp only [if_pos (by omega : 84≤4*22+k.val),
        List.getElem?_eq_getElem (show 4*22+k.val-84 < (List.ofFn d).length from by simpa only [List.length_ofFn] using (show 4*22+k.val-84<8 by omega)),
        List.getElem_ofFn,Option.getD_some]
      apply congrArg d
      apply Fin.ext
      dsimp only
      omega
    · rw [if_neg h21,if_neg h22,zero_add]
      change R0P.poseidonPackingFormula _ _ (fun k => windowAt (List.ofFn d) 84 (4*g+k.val)) = 0
      have hz (k : Fin 4) : windowAt (List.ofFn d) 84 (4*g+k.val)=0 := by
        apply windowAt_outside
        simp only [List.length_ofFn]
        have := k.isLt
        omega
      simp only [hz,R0P.poseidonPackingFormula,mul_zero,add_zero]

#print axioms packedWindow_append
#print axioms packedWindow_map_mul
#print axioms packedWindow_digest
end AspisRefine.Semantic
