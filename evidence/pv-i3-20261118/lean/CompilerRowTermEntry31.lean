import CompilerRowTermHelper31
import CompilerRowTermPad31b
import CompilerRowClient28g
import CompilerRowPoseidonHigh26
import CompilerRowPoseidonConsumer25
import CompilerRowColumnsAgree24
import CompilerRowAgreeCopy27
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- ONE ENTRY.  Every per-execution fact about the oracle's columns that the three branches of the composition and the
helper lane consume, from the single successful return of `prove_masked_with_attempt` and the caller binding. -/
theorem entry_facts31 (platform : I1.PlatformWord64) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation)
    (variant : transport.Variant) (hash : H) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding : Array Std.U8 32#usize) (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : T2) (check : C) (ns : T2) (ck : C)
    (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit)
    (hrun : prover.prove_masked_with_attempt dg chk st pub compiled variant hash context binding attempt
      nonce_store check = ok (core.result.Result.Ok pa, ns, ck))
    (hbind : CallerBound27 pub compiled) :
    ∃ (built : host_semantic.BuiltSemantics H)
      (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
      (hv : alloc.vec.Vec aspis_core.field.QM31) (s4 s6 : Slice aspis_core.field.QM31)
      (h1p : Array aspis_core.field.QM31 1024#usize)
      (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (h1 g d : Array aspis_core.field.QM31 1024#usize),
      r0.Public.transition pub = ok pv ∧
      I1.CanonicalCompilation compiled ∧
      ColumnsAgree23 built.columns compiled ∧ ColumnsAgreeCopy27 built.columns compiled ∧
      (∀ i r, i < 16 → r < 1024 → ∃ v : Nat, colCell23 built.columns i r = (v : QM31Exact)) ∧
      CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda built.challenges.chi
        = ok (core.result.Result.Ok hv) ∧
      s4.val = hv.val ∧
      apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1p) = ok (core.result.Result.Ok (), s6) ∧
      h1.val = s6.val ∧
      host_semantic.semantic_columns c1 h1 g d = ok built.columns := by
  obtain ⟨noised_c1, noised, material, applied, c1, d, g, h1p, pv, built, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam,
    hchi, hpv, hhelp, hs4, hap2, hh1, hsem⟩ :=
    entry_wire27 platform asSlice dg chk st pub compiled variant hash context binding attempt nonce_store check ns ck
      pa hrun
  have hst := callerbound_storage27 pub compiled hbind
  have hframe := mask_frame_copy27 platform compiled noised_c1 noised material applied hcl hap
  have hl : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024 := fun i hi => le_of_eq (hlen i hi)
  have hagC := columns_agree_copy27 platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised applied.mask_only_c1 c1 h1 g d
    built.columns hfrom hl hsem hframe
  have hag23 := columns_agree24 platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised_c1 noised material applied
    applied.mask_only_c1 c1 h1 g d built.columns hfrom hl hsem hcl hap
  have hlift := columns_lift25 platform dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)
    noised applied.mask_only_c1 c1 h1 g d built.columns hfrom hl hsem hframe.1
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  exact ⟨built, pv, hv, s4, s6, h1p, c1, h1, g, d, hpv, hcan, hag23, hagC, hlift, hlam, hchi, hhelp, hs4, hap2, hh1, hsem⟩

#print axioms entry_facts31
end I3
