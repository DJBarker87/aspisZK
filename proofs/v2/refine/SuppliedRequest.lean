import SliceInitial
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_types

set_option maxRecDepth 4096 in
theorem prepared_supplied {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (len : b.val.length = 65372)
    {c g g' p ks} (sizes : SliceSizes c)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub (some c) b s g)
      (.Ok p,g') ks) :
      ks.head? = some (Pin3Wire.pin3Header ++ supplied pub c ++ slice (bytes b.val) 16 32) := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize :=
    by simpa only [SEMANTIC_BYTES] using semantic_size
  obtain ⟨sem,es,sz,wire⟩ := region b 16#usize 8040#usize 8024 (by simp) (by simp; omega)
  simp only [Observed.PreparedF5W24_from_proof_with_slices,semantic_start,size,
    Aeneas.Std.lift,returns_ok,semantic_end,es] at run
  obtain ⟨state,_,er,run,e⟩ := (returns_bind h).mp run
  cases state with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok] at run
    obtain ⟨v,hv,run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok val =>
    rw [e]
    have head := state_supplied h pub sem s _ sz wire sizes ⟨er,rfl⟩
    simp [List.head?_append,head]

theorem supplied_request {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) {c} (sizes : SliceSizes c)
    {ps} (ev : Executes (Explicit.verify_unobserved_with_slices pub (some c) b s)
      ps (.ok (.Ok ()))) :
    (ps.map keyBytes).head? = some (Pin3Wire.pin3Header ++ supplied pub c ++ slice (bytes b.val) 16 32) := by
  rw [Explicit.exact_verify_unobserved_with_slices] at ev
  obtain ⟨ok,_,_⟩ := (verifier_execution H h pub (some c) b s _ _).mp ⟨ps,ev,rfl⟩
  have len := (verifier_format pub (some c) b s ok).1.1
  rw [bytes_length] at len
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,order,prep,_⟩ := accepted_log H h pub (some c) b s ps ev
  rw [order]
  simp [List.head?_append,prepared_supplied h pub b s len sizes prep]

#print axioms prepared_supplied
#print axioms supplied_request
end
end V2.Refine
