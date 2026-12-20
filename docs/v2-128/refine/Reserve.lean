import DecodeData
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

def reserveF (n : Usize) :=
  Vec.try_reserve_exact alloc.alloc.Global (Vec.new Quintic) n

def allocateF (n : Usize) :=
  aspis_core.r0.heap.filled Quintic.Insts.CoreMarkerCopy n Quintic.ZERO

theorem reserved (n : Usize) (v : Vec Quintic) (h : reserveF n = Result.ok (.Ok (),v)) :
    ∃ out, allocateF n = Result.ok (.Ok out) ∧ out.val.length = n.val := by
  unfold reserveF at h
  simp only [allocateF,aspis_core.r0.heap.filled,h,Aeneas.Std.uncurry,bind_ok,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,Vec.resize,
    Quintic.Insts.CoreMarkerCopy,Quintic.Insts.CoreCloneClone,
    Quintic.Insts.CoreCloneClone.clone]
  split <;> simp

theorem alloc_reject (n : Usize) (v : Vec Quintic) (e : alloc.collections.TryReserveError)
    (h : reserveF n = Result.ok (.Err e,v)) :
    allocateF n = Result.ok (.Err .Allocation) := by
  unfold reserveF at h
  simp only [allocateF,aspis_core.r0.heap.filled,h,Aeneas.Std.uncurry,bind_ok,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from,bind_tc_ok]

#print axioms reserved
#print axioms alloc_reject
end
end V2.Refine
