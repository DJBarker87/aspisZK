import PreparedCanonical
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open alloc.vec aspis_statement.pool_v1.f5w24_types

theorem extend_size {v u : Vec U8} {s}
    (run : Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok u) :
    u.val.length = v.val.length + s.val.length := by
  unfold Vec.extend_from_slice at run
  split at run
  · obtain ⟨a,_,run⟩ := bind_result run
    rw [Result.ok.injEq] at run
    subst u
    rw [Vec.from_val,List.length_append,a.property]
  · simp at run

theorem push_size {v u : Vec U8} {a} (run : Vec.push v a = Result.ok u) :
    u.val.length = v.val.length + 1 := by
  simp only [Vec.push] at run
  split at run
  · rw [Result.ok.injEq] at run
    subst u
    simp [Vec.from_val]
  · simp at run

theorem public_length {pub v}
    (run : PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v)) :
    v.val.length = 2037 := by
  unfold PairForestTerminalStatement24.encode_public_bytes at run
  obtain ⟨p,_,run⟩ := bind_result run
  cases p with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok pay =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_lift] at run
    obtain ⟨live,_,run⟩ := bind_result run
    obtain ⟨after,_,run⟩ := bind_result run
    obtain ⟨_,_,run⟩ := bind_result run
    obtain ⟨_,e1,run⟩ := bind_result run
    obtain ⟨_,e2,run⟩ := bind_result run
    obtain ⟨_,e3,run⟩ := bind_result run
    obtain ⟨_,e4,run⟩ := bind_result run
    obtain ⟨_,e5,run⟩ := bind_result run
    obtain ⟨_,e6,run⟩ := bind_result run
    obtain ⟨_,e7,run⟩ := bind_result run
    rw [Result.ok.injEq,core.result.Result.Ok.injEq] at run
    subst v
    rw [extend_size e7,extend_size e6,extend_size e5,extend_size e4,push_size e3,
      extend_size e2,extend_size e1]
    simp [Vec.with_capacity,Vec.new]

#print axioms extend_size
#print axioms push_size
#print axioms public_length
end
end V2.Refine
