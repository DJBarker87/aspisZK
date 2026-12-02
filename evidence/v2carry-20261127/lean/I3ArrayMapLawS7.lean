import I3PartialScaleMapS7

/-! `core::array::map` law for the CLIENT emission namespace (ProverAspis).  Identical text to
`AspisContracts.CoreArraySliceOps.arrayMap` (AspisX1, contracts/CoreArraySliceOps_arrayMap.lean at
d039dc00f86), transcribed for this emission's own `core.array.Array.map`.  Hypothesis only. The
partial-scale fact `StdArrayMapPartialScaleS7` is then a PROVED INSTANCE. -/
set_option autoImplicit false
noncomputable section
namespace ProverAspis
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.mapListProver {T F U : Type}
    (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U × F)
  | [], f => .ok ([], f)
  | x::xs, f => do
      let (y,f') ← inst.call_mut f x
      let (ys,f'') ← AspisContracts.CoreArraySliceOps.mapListProver inst xs f'
      .ok (y::ys,f'')

def _root_.AspisContracts.CoreArraySliceOps.arrayMapProver : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapListProver inst a.val f
        Result.ok ys)
end ProverAspis

namespace I3
open Aeneas Aeneas.Std Result ProverAspis

theorem mapList_scale (xs : List aspis_core.field.QM31) (c : aspis_core.field.QM31)
    (ys : List aspis_core.field.QM31) (f' : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1)
    (h : AspisContracts.CoreArraySliceOps.mapListProver
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
      xs c = ok (ys,f')) :
    ys.length = xs.length ∧ ∀ i : Nat, i < xs.length → aspis_core.field.QM31.mul c xs[i]! = ok ys[i]! := by
  induction xs generalizing ys f' with
  | nil =>
    simp only [AspisContracts.CoreArraySliceOps.mapListProver] at h
    cases Result.ok_injective h
    simp
  | cons x xs ih =>
    simp only [AspisContracts.CoreArraySliceOps.mapListProver,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut] at h
    obtain ⟨⟨y,c1⟩,hy,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨q,hq,hy⟩ := I1.bind_returns _ _ _ hy
    cases Result.ok_injective hy
    obtain ⟨⟨ys1,f1⟩,hys,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    obtain ⟨hl,hi⟩ := ih ys1 _ hys
    refine ⟨by simp [hl],?_⟩
    intro i hi'
    cases i with
    | zero => simpa using hq
    | succ i => simpa using hi i (by simpa using hi')

/-- The partial-scale fact is a proved instance of the map law for this emission. -/
theorem partial_scale_of_arrayMapProver (law : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    StdArrayMapPartialScaleS7 := by
  intro selector input out success i
  have e := law
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
    input selector
  rw [success] at e
  simp only [bind_tc_eq, bind_ok] at e
  have e' := e
  obtain ⟨⟨ys,f'⟩,hm,h⟩ := I1.bind_returns _ _ _ e'.symm
  have eq : ys = out.val := by
    first | exact Result.ok_injective h | exact (Result.ok_injective h).symm
  obtain ⟨hl,hi⟩ := mapList_scale _ _ ys f' hm
  have := hi i.val (by rw [input.property]; exact i.isLt)
  rw [eq] at this
  simpa [Array.getElem!_Nat_eq] using this

#print axioms partial_scale_of_arrayMapProver
end I3
end
