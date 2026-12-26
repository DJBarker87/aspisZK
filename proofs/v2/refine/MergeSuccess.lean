import OpeningReports
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

open AspisV2.aspis_r1_cost_probe.f5w24_verify

def rootAt (p : PreparedF5W24) (i : ℕ) :=
  p.roots.val[i]?.getD (Array.repeat 32#usize 0#u8)

theorem root_at (p : PreparedF5W24) (i : Usize) (lt : i.val < 2) :
    Array.index_usize p.roots i = Result.ok (rootAt p i.val) := by
  have e : i.val < p.roots.val.length := by rw [p.roots.property]; exact lt
  simp [Array.index_usize,rootAt,List.getElem?_eq_getElem e]

theorem merge_success (s : SolanaDigest) (b : Slice U8) (p : PreparedF5W24) (r : Block)
    (x y : RowKeys) (first : merged_keys_f5 p.queries = Result.ok x)
    (last : merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) :
    merged_tree_pair_f5 sha b x (rootAt p 0) (rootAt p 1) s = Result.ok (.Ok ()) ∧
    merged_tree_f5 sha b y r 2#usize s = Result.ok (.Ok ()) := by
  unfold openRange at last
  simp only [merged_merkle_f5,first,bind_ok,root_at p 0#usize (by simp),root_at p 1#usize (by simp),
    UScalar.ofNatCore_val_eq,QUERIES,last] at run
  cases e : merged_tree_pair_f5 sha b x (rootAt p 0) (rootAt p 1) s with
  | ret v =>
    cases v with
    | Ok a =>
      cases a
      simp only [e,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at run
      exact ⟨rfl,run⟩
    | Err err =>
      simp [e,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | _ => simp [e] at run

#print axioms root_at
#print axioms merge_success
end
end V2.Refine
