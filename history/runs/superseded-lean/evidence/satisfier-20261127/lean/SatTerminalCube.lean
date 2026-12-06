import SatTerminalPole

noncomputable section
open scoped BigOperators
namespace PTOP.Satisfier.NativePole
open I3 Polynomial PTOP.EarlyRows PTOP.MaskValidity2
open PTOP.ComposeArithmetic22P PTOP.Satisfier.Payment
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] semanticPublic

/-- Native equality evaluation on a symbolic Boolean row. No cube is reduced. -/
theorem equality_boolean (r : Fin 10 → Bool) :
    (equalityPolynomial (fun i => point44.getD i.val 0)
      (fun i => C ((point r : List F).getD i.val 0))).eval 0 =
      if r = rowBits42 (44 : Fin 1024) then 1 else 0 := by
  rw [show (if r = rowBits42 (44 : Fin 1024) then (1 : F) else 0) =
      basis point44 r from (basis_point (rowBits42 (44 : Fin 1024)) r).symm]
  unfold equalityPolynomial basis
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hx : (point r : List F).getD i.val 0 = (if r i then 1 else 0) := by
    exact congrFun (PTOP.TraceReadGeometryP.point_coordinates (F := F) r) i
  simp only [equalityCell,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_C,hx]
  cases r i <;> simp <;> ring

/-- The unchanged native terminal vanishes away from its Boolean selector. -/
theorem terminal_boolean_off (q : Fin 3 → Fin 17 → F) (r : Fin 10 → Bool) (t : F)
    (hr : r ≠ rowBits42 (44 : Fin 1024)) :
    terminal q (point r) (challenge44 t) = 0 := by
  change (completeTerminalPolynomial semanticPublic (emittedRep42 0)
    ((1124073481 : Nat) : F) t 0 (fun i => point44.getD i.val 0)
    (claims40 (terminalTransport42 base (canonicalEmbedding42 base)) q)
    (fun i => C ((point r : List F).getD i 0))).eval 0 = 0
  simp only [completeTerminalPolynomial,terminalPartsPolynomial,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,equality_boolean,if_neg hr,zero_mul,add_zero]

/-- The full Boolean cube of the original terminal selects the exact row44 claims. -/
theorem terminal_cube (q : List F → Fin 3 → Fin 17 → F) (t : F) :
    cube 10 (fun x => terminal (q x) x (challenge44 t)) =
      terminal (q point44) point44 (challenge44 t) := by
  rw [cube_sum]
  apply Finset.sum_eq_single (rowBits42 (44 : Fin 1024))
  · intro r _ hr
    exact terminal_boolean_off _ r t hr
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

#print axioms equality_boolean
#print axioms terminal_boolean_off
#print axioms terminal_cube
end PTOP.Satisfier.NativePole
end
