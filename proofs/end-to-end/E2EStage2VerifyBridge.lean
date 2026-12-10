import AspisDigRuntime
import AspisBlitzRustNV5Entry
import CpLinkVerifyBridge

/-!
# E2EStage2VerifyBridge (e2ef16g, seventh pass)

The verifier step of `r1_pool_adapter.owned.stage2_owned`: the proof slice read from the buffer account
(`index [688, 56503)`) and the digest instance (`SolanaDigest` against `dig H`).  Two proved bridge pieces
between the completeness statement (`AspisX1 ... one_tx.verify_unobserved (dig H) pub (deref packed)`) and
the `stage2_owned` call `verify_unobserved SolanaDigest pub s ()`.  Nothing here proves the statement
bridge (`semantic_public statement = trPublic (publicOf32 ..)`), `validate_asq8` on the populated accounts,
or the cell-to-bytes interpretation of the buffer account.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisE2E.Stage2VerifyBridge

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2

/-- The proof slice of the buffer account `pre ++ packed` (688 + 55,815 bytes) is `packed`. -/
theorem buffer_proof_slice (acc packed : Slice U8) (pre : List U8)
    (hacc : acc.val = pre ++ packed.val) (hpre : pre.length = 688) (hpk : packed.val.length = 55815) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) acc
      { start := 688#usize, «end» := 56503#usize } = .ok packed := by
  have hlen : acc.val.length = 56503 := by rw [hacc, List.length_append, hpre, hpk]
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.length, hlen]
  split_ifs with hcond
  · congr 1
    apply (Slice.eq_iff _ _).mpr
    simp only [Slice.from_val, List.slice]
    have h688 : (688#usize).val = 688 := by scalar_tac
    have h56503 : (56503#usize).val = 56503 := by scalar_tac
    rw [h688, h56503, hacc, List.drop_left' hpre]
    exact List.take_of_length_le (by rw [hpk])
  · exfalso; apply hcond; scalar_tac

/-- `stage2_owned` calls `verify_unobserved` with `SolanaDigest.Insts.Aspis_coreDigestDigest32`; under the
runtime SHA-256 row this instance is `dig H`, so acceptance under `dig H` transfers. -/
theorem verify_solana_of_dig (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (s : Slice U8)
    (h : verifier.candidate.one_tx.verify_unobserved (dig H) pub s () = .ok (.Ok ())) :
    verifier.candidate.one_tx.verify_unobserved SolanaDigest.Insts.Aspis_coreDigestDigest32 pub s () =
      .ok (.Ok ()) := by
  rw [solana_instance_eq H runtime]; exact h

/-- Composition: the buffer's proof slice is accepted by the exact `stage2_owned` verifier call. -/
theorem stage2_verify_step_of_completeness (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (acc packed : Slice U8) (pre : List U8)
    (hacc : acc.val = pre ++ packed.val) (hpre : pre.length = 688) (hpk : packed.val.length = 55815)
    (h : verifier.candidate.one_tx.verify_unobserved (dig H) pub packed () = .ok (.Ok ())) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) acc
        { start := 688#usize, «end» := 56503#usize } = .ok s ∧
      verifier.candidate.one_tx.verify_unobserved SolanaDigest.Insts.Aspis_coreDigestDigest32 pub s () =
        .ok (.Ok ()) :=
  ⟨packed, buffer_proof_slice acc packed pre hacc hpre hpk, verify_solana_of_dig H runtime pub packed h⟩

#print axioms buffer_proof_slice
#print axioms verify_solana_of_dig
#print axioms stage2_verify_step_of_completeness

end AspisE2E.Stage2VerifyBridge
end
