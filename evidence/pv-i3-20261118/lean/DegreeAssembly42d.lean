import DegreeAssembly42c
import DegreeWord42
noncomputable section
namespace I3
open Aeneas Aeneas.Std Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem suffix_round_to_fin42 (p : Polynomial QM31Exact) (O : List QM31Exact → QM31Exact)
    (alpha : Fin 10 → QM31Exact) (r : Fin 10)
    (he : ∀ x, p.eval x = cube (9-(roundWord42 r.val r.isLt).val)
      (fun s => O (oraclePrefix41 alpha (roundWord42 r.val r.isLt) r.isLt ++ x :: s))) :
    ∀ x, p.eval x = cube (10-1-r.val) (fun s => O
      (List.ofFn (fun i : Fin r.val => alpha ⟨i.val,Nat.lt_trans i.isLt r.isLt⟩) ++ x :: s)) := by
  exact he

#print axioms suffix_round_to_fin42
end I3
