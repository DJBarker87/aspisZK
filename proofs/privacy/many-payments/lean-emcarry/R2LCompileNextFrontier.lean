import R2LCompileLateFrontier
import R2LCompileCanonicalEntry

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The exact emitted output_pair returns the canonical writer digest. Uses the
existing symbolic writer arithmetic supplier; no concrete permutation reduces. -/
theorem output_pair_canonical (platform : I1.PlatformWord64)
    (mapRow : I2.StdArrayMapIdentityM31) (records : CopyRecords)
    (op : Array aspis_core.field.M31 8#usize) (h : CopyRecords.output_pair records = ok op) :
    I1.CanonDigest op := by
  unfold CopyRecords.output_pair at h
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  have he : op = a := I2.digest_eq27 mapRow _ _ h
  rw [he]
  apply digest_tail_i1
  intro k _ hk
  have hc := I2.out_pair_canon30 platform records.w records.p a ha k hk
  simpa only [UScalar.lt_equiv,I2.P_val27,I2.pM25] using hc

/-- The final residual serializer word family is forced by actual compilation,
from the checked snapshot and the exact statement append. -/
theorem compile_next_frontier_canonical (platform : I1.PlatformWord64)
    (mapRow : I2.StdArrayMapIdentityM31) (p : I3.Payment32) (c : I1.Compilation)
    (returned : I3.CompileReturn32 p c) :
    ∀ row ∈ frontierWords c.public_statement.candidate_afterstate.next_frontier,
      ∀ v ∈ row, v < aspis_core.field.P := by
  cases p with
  | PrivateTransfer p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hw := transfer_witness_canonical platform p w ctx s c h
    rcases hw with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hfront⟩
    obtain ⟨anchor,hf,_⟩ := I2.transfer_entry28 p w ctx s c h
    obtain ⟨records,op,val,hr,hop,hla,hcand,_⟩ := I2.compile_late30 _ _ _ _ _ _ _ c hf
    have hc := output_pair_canonical platform mapRow records op hop
    have hf := late_append_frontier records s op val (digests_tail_i1 _ hfront) hc hla
    rw [hcand]
    exact i1_frontier_words _ hf
  | Withdrawal p =>
    obtain ⟨w,ctx,s,h⟩ := returned
    have hw := withdrawal_witness_canonical platform p w ctx s c h
    rcases hw with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hfront⟩
    obtain ⟨anchor,hf,_⟩ := I2.withdrawal_entry28 p w ctx s c h
    obtain ⟨records,op,val,hr,hop,hla,hcand,_⟩ := I2.compile_late30 _ _ _ _ _ _ _ c hf
    have hc := output_pair_canonical platform mapRow records op hop
    have hf := late_append_frontier records s op val (digests_tail_i1 _ hfront) hc hla
    rw [hcand]
    exact i1_frontier_words _ hf

#print axioms output_pair_canonical
#print axioms compile_next_frontier_canonical
end PTOP.R2L.Compile
