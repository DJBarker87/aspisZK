import Priv.P12.Folds
import Priv.P12.Mask
import Priv.P11.Minors

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def dCell (i j : ℕ) :=
  let r := D.rows.getD i 0 % 416
  let t := column (fun k => !selected k) (D.columns.getD j 0 % 744)
  if r < 92 then front r t else part (fold (23,11) (31,13) ((r-92)/2) t) (r%2)

def hPair (i j : ℕ) :=
  let r := Helper.rows.getD i 0 % 254
  let t := column inactive (Helper.columns.getD j 0 % 817)
  if r < 92 then real (full r t) else fold (23,0) (31,0) (r-92) t

theorem fixedD : Fixed (artificial dTest) := by
  refine ⟨fun i => ?_,fun i => ?_,rfl⟩
  · refine Eq.trans ?_ (testFixed.1 i)
    let u : Fin 18 := ⟨i.val+3,by omega⟩
    change dTest u = test u
    have le : u.val < 13 := by dsimp [u]; omega
    rw [dTest,if_neg (by intro he; rw [he] at le; contradiction),
      if_neg (by intro he; rw [he] at le; contradiction)]
  · refine Eq.trans ?_ (testFixed.2.1 i)
    let u : Fin 18 := ⟨i.val,by omega⟩
    change dTest u = test u
    have le : u.val < 3 := i.isLt
    rw [dTest,if_neg (by intro he; rw [he] at le; contradiction),
      if_neg (by intro he; rw [he] at le; contradiction)]

theorem dFold (r j : ℕ) :
    Concrete.L (artificial dTest) r j = embed (fold (23,11) (31,13) r j) := by
  apply fold_eq fixedD <;> norm_num [artificial,dTest,test,embed,Fin.ext_iff,map_ofNat]

theorem hFold (r j : ℕ) :
    Concrete.L (artificial test) r j = embed (fold (23,0) (31,0) r j) := by
  apply fold_eq testFixed <;> norm_num [artificial,test,embed,map_ofNat]

attribute [local irreducible] fold front full column
theorem dEntry (i j : Fin 319) :
    maskMatrix (artificial dTest) (select D.rows i) (select D.columns j) =
      algebraMap M F (dCell i j) := by
  let t := spareIndex (select D.columns j)
  let r := select (m := 416) D.rows i
  change (if r.val < 92 then W _ _ t else coord _ (Concrete.L _ _ t) _) =
    algebraMap M F (if r.val < 92 then front r.val t else
      part (fold (23,11) (31,13) ((r.val-92)/2) t) (r.val%2))
  split
  · exact front_eq fixedD _ _ (fun _ => zeroWeight _ _)
  · rw [dFold,coordinate _ _ (by omega)]

theorem hEntry (i j : Fin 209) :
    helperMatrix (artificial test) (select Helper.rows i) (select Helper.columns j) =
      embed (hPair i j) := by
  let r := select (m := 254) Helper.rows i
  let t := column inactive (select (m := 817) Helper.columns j).val
  change (if r.val < 92 then algebraMap F G (W _ _ t) else Concrete.L _ _ t) =
    embed (if r.val < 92 then real (full r.val t) else fold (23,0) (31,0) (r.val-92) t)
  split
  · rw [full_eq testFixed,embReal,← IsScalarTower.algebraMap_apply M F G]
  · rw [hFold]

#print axioms fixedD
#print axioms dFold
#print axioms hFold
#print axioms dEntry
#print axioms hEntry
end V2.ZK.Packed.Eval
