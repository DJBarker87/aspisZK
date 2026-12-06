import AspisWeightsFactorState

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
attribute [local irreducible] absQM31
noncomputable section

/-- Width-generic no-wrap arithmetic for the constructor's point indices. -/
theorem weights_point_indices (d : Fin 5) :
    (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize (arrayAt transport.TAU d))).val =
      9-2*(AspisR1.d18Tau d).val ∧
    (Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize (arrayAt transport.TAU d))).val =
      8-2*(AspisR1.d18Tau d).val := by
  have ht := weights_tau_model d
  have hb := (AspisR1.d18Tau d).isLt
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  have hm : (Usize.wrapping_mul 2#usize (arrayAt transport.TAU d)).val =
      2*(AspisR1.d18Tau d).val := by
    rw [Usize.wrapping_mul_val_eq,ht]
    simp only [show (2#usize).val = 2 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  constructor <;> rw [Usize.wrapping_sub_val_eq,hm]
  · have hn : (9#usize).val = 9 := by scalar_tac
    rw [hn,show 9+(UScalar.size .Usize-2*(AspisR1.d18Tau d).val) =
      (9-2*(AspisR1.d18Tau d).val)+UScalar.size .Usize from by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · have hn : (8#usize).val = 8 := by scalar_tac
    rw [hn,show 8+(UScalar.size .Usize-2*(AspisR1.d18Tau d).val) =
      (8-2*(AspisR1.d18Tau d).val)+UScalar.size .Usize from by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

def weightsPointFill (p : Fin 10 → QM31Exact) (k : Fin 5) :
    Nat → Nat → WeightsFactorModel → WeightsFactorModel
  | 0,_,f => f
  | n+1,i,f => if h : i < 5 then weightsPointFill p k n (i+1)
      (Function.update f k (Function.update (f k) ⟨i,h⟩ (AspisWeightsFactors.pointFactor p ⟨i,h⟩)))
    else f

/-- The five point-factor writes in source order. -/
theorem weights_new_point_loop_refines
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (hp : ∀ k j, CanonQM31 (arrayAt (arrayAt points k) j))
    (k : Usize) (hk : k.val < 3)
    (n : Nat) (i : Usize) (hi : i.val+n = 5)
    (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop0_loop0 {start := i, «end» := 5#usize} points f k = .ok out ∧
      weightsFactorCanon out ∧ weightsFactorAbs out =
        weightsPointFill (fun j => absQM31 (arrayAt (arrayAt points ⟨k.val,hk⟩) j))
          ⟨k.val,by omega⟩ n i.val (weightsFactorAbs f) := by
  induction n generalizing i f with
  | zero =>
    refine ⟨f,?_,hf,rfl⟩
    have hn := usize_range_next_ge i 5#usize (by scalar_tac)
    unfold weights.Weights.new_loop0_loop0
    rw [loop]
    simp [weights.Weights.new_loop0_loop0.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 5 := by omega
    let d : Fin 5 := ⟨i.val,hil⟩
    let row := arrayAt points ⟨k.val,hk⟩
    let ia := Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize (arrayAt transport.TAU d))
    let ib := Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize (arrayAt transport.TAU d))
    have hidx := weights_point_indices d
    have hia : ia.val < 10 := by dsimp [ia]; rw [hidx.1]; omega
    have hib : ib.val < 10 := by dsimp [ib]; rw [hidx.2]; omega
    let a := arrayAt row ⟨ia.val,hia⟩
    let b := arrayAt row ⟨ib.val,hib⟩
    obtain ⟨qa,hqa,cqa,eqa⟩ := qm31_sub_refines aspis_core.field.QM31.ONE a qm31_one_canon (hp _ _)
    obtain ⟨qb,hqb,cqb,eqb⟩ := qm31_sub_refines aspis_core.field.QM31.ONE b qm31_one_canon (hp _ _)
    obtain ⟨v0,hv0,cv0,ev0⟩ := qm31_mul_refines qa qb cqa cqb
    obtain ⟨v1,hv1,cv1,ev1⟩ := qm31_mul_refines a qb (hp _ _) cqb
    obtain ⟨v2,hv2,cv2,ev2⟩ := qm31_mul_refines qa b cqa (hp _ _)
    obtain ⟨v3,hv3,cv3,ev3⟩ := qm31_mul_refines a b (hp _ _) (hp _ _)
    let v := Array.make 4#usize [v0,v1,v2,v3]
    have cv : ∀ m, CanonQM31 (arrayAt v m) := by
      intro m
      fin_cases m <;> simp [v,arrayAt,cv0,cv1,cv2,cv3]
    have ev : (fun m => absQM31 (arrayAt v m)) =
        AspisWeightsFactors.pointFactor (fun j => absQM31 (arrayAt row j)) d := by
      funext m
      have ha : a = arrayAt row ⟨9-2*(AspisR1.d18Tau d).val,by have := (AspisR1.d18Tau d).isLt; scalar_tac⟩ := by
        exact congrArg (arrayAt row) (Fin.ext hidx.1)
      have hb : b = arrayAt row ⟨8-2*(AspisR1.d18Tau d).val,by have := (AspisR1.d18Tau d).isLt; scalar_tac⟩ := by
        exact congrArg (arrayAt row) (Fin.ext hidx.2)
      fin_cases m <;> simp [v,arrayAt,AspisWeightsFactors.pointFactor,AspisR1.pairFactor,
        ev0,ev1,ev2,ev3,eqa,eqb,absQM31_one,ha,hb]
    let f1 := weightsSetFactor f k i (by omega) v
    have cf1 := weights_set_factor_canon f hf k i (by omega) v cv
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize)
      (by have := small_increment i (by omega); omega) f1 cf1
    refine ⟨out,?_,cout,?_⟩
    · have hn := small_range_next i 5#usize (by scalar_tac) (by scalar_tac)
      dsimp only [a,b] at hqa hqb hv1 hv2 hv3
      have body : weights.Weights.new_loop0_loop0.body points k
          {start := i, «end» := 5#usize} f =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 5#usize},f1)) := by
        simp only [weights.Weights.new_loop0_loop0.body,hn,bind_ok,uncurry,bind_lift,
          array_index_at transport.TAU i hil,array_index_at points k hk]
        change (do
          let a ← Array.index_usize row ia
          let b ← Array.index_usize row ib
          let qa ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE a
          let qb ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE b
          let v0 ← aspis_core.field.QM31.mul qa qb
          let v1 ← aspis_core.field.QM31.mul a qb
          let v2 ← aspis_core.field.QM31.mul qa b
          let v3 ← aspis_core.field.QM31.mul a b
          let (r,back) ← Array.index_mut_usize f k
          let r1 ← Array.update r i (Array.make 4#usize [v0,v1,v2,v3])
          .ok (ControlFlow.cont (β := WeightsFactorArray)
            (({start := Usize.wrapping_add i 1#usize, «end» := 5#usize} : core.ops.range.Range Usize),back r1))) = _
        simp [Bind.bind,array_index_at row ia hia,array_index_at row ib hib,bind_ok,
          hqa,hqb,hv0,hv1,hv2,hv3,array_mut_at f k (by scalar_tac),
          weights_array_update (arrayAt f ⟨k.val,by scalar_tac⟩) i hil v]
        simp only [hqa,hqb,hv0,hv1,hv2,hv3,bind_ok,
          weights_array_update (arrayAt f ⟨k.val,by scalar_tac⟩) i hil
            (Array.make 4#usize [v0,v1,v2,v3])]
        rfl
      unfold weights.Weights.new_loop0_loop0 at hout ⊢
      rw [loop]
      simpa only [body,bind_ok] using hout
    · rw [eout]
      simp only [weightsPointFill,dite_eq_left hil,small_increment i (by omega)]
      congr 1
      rw [weights_set_factor_abs f k i (by omega) hil v]
      apply congrArg (Function.update (weightsFactorAbs f) ⟨k.val,by omega⟩)
      apply congrArg (Function.update (weightsFactorAbs f ⟨k.val,by omega⟩) ⟨i.val,hil⟩)
      exact ev

#print axioms weights_point_indices
#print axioms weights_new_point_loop_refines
end
end AspisRefine
