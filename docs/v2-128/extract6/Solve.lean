import extract6.Project

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Eliminate V2.Dense
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def matrix (inp : ConcreteInput) := (assembleM2 v2TableA v2TableB inp.baseWord loc).val

def channel (y : Witness M) (j : Channel) (r : Mid) : M :=
  y j.1 (Payment.perm.symm (r,j.2))

def fits (A : Aug M) (y : Witness M) : Prop :=
  ∀ j r, action (channel y j) (A r) = A r (.inr j)

def verify (A : Aug M) (y : Witness M) : Bool :=
  let table := Array.ofFn fun j : Fin (27*4) => Array.ofFn fun i : Fin (64*4) =>
    channel y (finProdFinEquiv.symm j) (finProdFinEquiv.symm i)
  allTrue fun j : Fin 27 => allTrue fun k : Lane =>
    allTrue fun r : Fin 64 => allTrue fun s : Lane =>
      let row := A (r,s)
      decide ((∑ i : Mid, (table[(finProdFinEquiv (j,k)).val]'(by simp [table]))[(finProdFinEquiv i).val]'(by simp [table]) * row (.inl i)) = row (.inr (j,k)))

theorem fits_of (A : Aug M) (y : Witness M) (h : verify A y = true) : fits A y := by
  simp only [verify,allTrue_eq_true,decide_eq_true_eq] at h
  rintro ⟨j,k⟩ ⟨r,s⟩
  rw [apply_action]
  simpa only [Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,Prod.mk.eta] using h j k r s

noncomputable section
open Polynomial Geom
local notation "D" => v2Geometry

theorem nonsingular (inp : ConcreteInput) : Regular (matrix inp) := by
  let φ := (algebraMap F G).comp (algebraMap M F)
  intro u hu
  let v : Mid → G := φ ∘ u
  have vanish (r : Mid) : (v2Geometry.line.poly v).eval (v2Geometry.nodes.y (loc r)) = 0 := by
    have h := hu r
    rw [apply_action] at h
    have split : v = ∑ j : Mid, v j • (Pi.single j 1 : Mid → G) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [split,map_sum,eval_finsetSum]
    have lhs (j : Mid) : (v2Geometry.line.poly (Pi.single j 1)).eval (v2Geometry.nodes.y (loc r)) =
        φ (matrix inp r (.inl j)) := by
      rw [v2Geometry_realizes.linePoly_eq]
      simp only [matrix,assembleM2,gridM_val,bind_val,readAt,assembleRowM2,mk_pure_val,Sum.elim_inl]
      rfl
    simpa only [map_sum,map_mul,map_zero,map_smul,eval_smul,smul_eq_mul,lhs,v,Function.comp_apply]
      using (congrArg φ h)
  let S := first.toFinset
  have size : S.card = 256 := (List.toFinset_card_of_nodup distinct).trans first_len
  have unique (w : Mid → G) (hw : ∀ r, (v2Geometry.line.poly w).eval (v2Geometry.nodes.y (loc r)) = 0) :
      v2Geometry.line.poly w = Lagrange.interpolate S v2Geometry.nodes.y (fun _ => 0) := by
    have degree : (v2Geometry.line.poly w).degree < ↑S.card := by
      rw [size]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((v2Codes.first.degree w).trans_lt (by decide : 255 < 256)))
    apply Lagrange.eq_interpolate_of_eval_eq _ v2Geometry.nodes.iy.injOn degree
    intro i hi
    obtain ⟨r,hr⟩ := (V2.Dense.range first first_len i).mpr (List.mem_toFinset.mp hi)
    rw [first_idx] at hr
    rw [← hr]
    exact hw r
  have eq := v2Codes.first.injective ((unique v vanish).trans (unique 0 (by simp)).symm)
  intro i
  apply φ.injective
  rw [map_zero]
  exact congrFun eq i

def finish (A : Aug M) :=
  ((solveM A order).val).map fun B => (readWitnessM Payment.perm B).val

theorem finish_eq (A : Aug M) (y : Witness M) (reg : Regular A) (h : fits A y) :
    finish A = some y := by
  obtain ⟨B,hB,eq⟩ := V2.Eliminate.solve _ reg complete (channel y) h
  rw [finish,solveM_val,hB,Option.map_some,readWitnessM_val]
  apply congrArg some
  funext j r
  rw [eq,channel,Prod.mk.eta,Equiv.symm_apply_apply]

def afterPick (inp : ConcreteInput) (l : List Line₁) :=
  if h : l.length = 256 then
    finish (assembleM2 v2TableA v2TableB inp.baseWord (indices l h)).val
  else none

theorem run_eq (inp : ConcreteInput) (s : Payment.Statement) (sc : Scan) :
    (recoverD1M v2TableA v2TableB inp s sc).val =
      afterPick inp (filterFibresM2 v2TableA v2TableB inp sc).val := by
  rw [recoverD1M,bind_val,bind_val,afterPick]
  generalize (filterFibresM2 v2TableA v2TableB inp sc).val = l
  split
  · rename_i h
    rw [bind_val,bind_val,finish]
    generalize (solveM (assembleM2 v2TableA v2TableB inp.baseWord (indices l h)).val order).val = sol
    cases sol <;> rfl
  · rfl

theorem solved (inp : ConcreteInput) (s : Payment.Statement) (y : Witness M)
    (ok : first.all (good inp) = true) (h : fits (matrix inp) y) :
    (recoverD1M v2TableA v2TableB inp s scan).val = some y := by
  have idx : indices first first_len = loc := funext first_idx
  rw [run_eq,picked inp ok,afterPick,dite_eq_left first_len,idx]
  exact finish_eq _ y (nonsingular inp) h

#print axioms fits_of
#print axioms nonsingular
#print axioms solved
end
end V2Model.Extract6
