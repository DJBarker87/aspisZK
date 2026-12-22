import DomainReset
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem allocated {α : Type} (inst : core.marker.Copy α) (n : Usize) (x : α)
    (v : Vec α) (h : aspis_core.r0.heap.filled inst n x = .ok (.Ok v)) :
    v.val.length = n.val := by
  unfold aspis_core.r0.heap.filled at h
  obtain ⟨⟨_,u⟩,_,h⟩ := returned h
  obtain ⟨r,_,h⟩ := returned h
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨w,e,h⟩ := returned h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    unfold alloc.vec.Vec.resize at e
    split at e
    · cases Result.ok_injective e; rw [alloc.vec.Vec.from_val,List.resize_length]
    obtain ⟨_,_,e⟩ := returned e
    cases Result.ok_injective e
    rw [alloc.vec.Vec.from_val,List.resize_length]

theorem mapped {α E F O : Type} {fnOnce : core.ops.function.FnOnce O E F} {o : O}
    {x : core.result.Result α E} {y : α}
    (h : core.result.Result.map_err fnOnce x o = .ok (.Ok y)) : x = .Ok y := by
  cases x with
  | Ok => rw [core.result.Result.map_err] at h; cases core.result.Result.Ok.inj (Result.ok_injective h); rfl
  | Err =>
    unfold core.result.Result.map_err at h
    obtain ⟨_,_,bad⟩ := returned h
    simp at bad

theorem shift (j : U32) (lt : j.val ≤ 8) :
    (Usize.wrapping_shr 1024#usize j).val = 1024/2^j.val := by
  have small : j.val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  change ((1024#usize).bv >>> (j.val % UScalarTy.Usize.numBits)).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow]
  rfl

theorem shapes (d : BlockDomainF5) (h : BlockDomainF5.new 1024#usize = .ok (.Ok d)) :
    Shape d := by
  unfold BlockDomainF5.new at h
  iterate 10
    obtain ⟨res,eq,h⟩ := returned h
    obtain ⟨m,em,h⟩ := returned h
    cases m
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    rw [mapped em] at eq
    have size := allocated _ _ _ _ eq
    try rw [shift _ (by decide)] at size
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  refine ⟨rfl,by assumption,by assumption,?_⟩
  intro i hi
  interval_cases i <;> assumption

theorem constructed (w : WorkerScratch24) (h : WorkerScratch24.new = .ok (.Ok w)) :
    Shape w.dom := by
  unfold WorkerScratch24.new at h
  obtain ⟨s,_,h⟩ := returned h
  cases s with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨d,dom,h⟩ := returned h
    cases d with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok =>
      simp only [bind_ok,lift] at h
      iterate 15
        obtain ⟨_,_,h⟩ := returned h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      unfold STREAM_BLOCK at dom
      exact shapes _ dom

theorem stable (a b : BlockDomainF5) (t : SharedLoPoints) (start : Usize)
    (ha : Shape a) (len : t.lo_pts.val.length = 1024) (h : a.fill_block t start = .ok b) :
    Shape b := by
  obtain ⟨u,e,f⟩ := (success a t start ha len).mpr (Interval.fillCalls a b t start h)
  cases Result.ok_injective (h.symm.trans e)
  exact f

#print axioms constructed
end V2.ClientProof.Domain
