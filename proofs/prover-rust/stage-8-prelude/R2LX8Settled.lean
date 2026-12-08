import R2LGlueEmittedExistence
import R2LGluePureHelpers8
import R2LX8Stage8RoundFold
import R2LX8EvalMain
import R2LX8ProgLeavesTree
import R2LX8ProgQueries

/-!
# Stage 8 Early Exits Settled (`stage8_exits_settled`)

Chains all 24 Stage 8 prefix helper totality theorems (all 24/24 classified `(a) UNREACHABLE`,
`0 (b)`, `0 (c)`) to construct `Stage8PureHelpersOk H backend sem reserved ctx` under:
- `platform : I1.PlatformWord64`
- `hmap : ArrayMapQueryWords8` (stdlib contract for opaque `Array.map` in `query_words`)
- `hmsg : backend.messages.val.length = 29` (canonical S2 message count)
- `hdom : DomainLevelsOk backend.domain` (9 levels, `levels[d].len = 2 ^ (18 - d)`)
- `hctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved ctx = ok (.Ok ())`
- `hseed : ∃ seed, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref ... reserved.leaf_salt_seed = ok seed`
- `havail : NativeAllocationSuccess Stage8AllocationRequirements`
- `hres : StdTryReserveExactContents`

Hence no `Stage8PrefixEarlyExit` occurs on the values the attempt actually produces in Stage 8.
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Glue PTOP.R2L.Facts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Exact `try_reserve_exact` allocation calls reached in Stage 8 (`Weights.materialize`,
`EncodingDomain.evaluate`, and `derive_private_salts`). -/
def Stage8AllocationRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = aspis_core.field.wide_exact.WideExact ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) ∧ n.val ≤ 262144) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize))
  intoBoxedSlice := fun _ _ _ => False

/-- All 24 Stage 8 prefix helpers succeed on the actual attempt values under the stated
canonical-shape, context/seed, stdlib-contract, and `havail` allocation hypotheses.
Thus `Stage8PureHelpersOk` is inhabited and none of the 24 `Stage8PrefixEarlyExit` branches
is reachable (0 `(b)` branches, 0 `(c)` findings). -/
theorem stage8_exits_settled
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    (H : Hash)
    (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (hmsg : backend.messages.val.length = 29)
    (hdom : DomainLevelsOk backend.domain)
    (hctx : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      reserved ctx = ok (.Ok ()))
    (hseed : ∃ seed, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok seed)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hres : StdTryReserveExactContents) :
    Nonempty (Stage8PureHelpersOk H backend sem reserved ctx) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h29 : (29#usize).val = 29 := rfl
  -- Allocation helpers derived from `havail` + `hres`
  have htry_we : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = [] := by
    intro n hn
    obtain ⟨out, hout⟩ := havail.tryReserveExact aspis_core.field.wide_exact.WideExact
      alloc.alloc.Global (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n
      ⟨rfl, Or.inl ⟨rfl, HEq.rfl, hn⟩⟩
    exact ⟨out, hout, by
      have hv := hres _ _ _ _ _ hout
      simpa [alloc.vec.Vec.new] using hv⟩
  have htry_salts : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), out) ∧
        out.val = [] := by
    obtain ⟨out, hout⟩ := havail.tryReserveExact (Array U8 32#usize)
      alloc.alloc.Global (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize
      ⟨rfl, Or.inr ⟨rfl, HEq.rfl, rfl⟩⟩
    exact ⟨out, hout, by
      have hv := hres _ _ _ _ _ hout
      simpa [alloc.vec.Vec.new] using hv⟩
  -- Exit #1 (hcoeffs)
  have hmsg_deref : (alloc.vec.Vec.deref backend.messages).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hmsg
  obtain ⟨coefficients, hcoeffs, hcoeffs_len⟩ :=
    opening_coefficients_s2_total platform (alloc.vec.Vec.deref backend.messages) (by omega)
  have hcoeffs_deref : (alloc.vec.Vec.deref coefficients).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  -- Pure helpers before Exit #2
  obtain ⟨scp, hscp⟩ := sem_z_index_1_ok sem
  obtain ⟨we, hwe⟩ := wide_exact_from_qm31_total scp.x
  obtain ⟨we1, hwe1⟩ := wide_exact_from_qm31_total scp.y
  -- Exit #2 (hy1)
  obtain ⟨y1, hy1⟩ := opening_claim_bytes_total platform
    (wide_exact_to_le_bytes_total platform)
    (alloc.vec.Vec.deref coefficients) { x := we, y := we1 } (by omega)
  -- Exit #3 (ht0_ok)
  obtain ⟨t0, ht0_ok⟩ := transcript_new_program_s2_total H sem.transcript.state
  have ht0_hash : t0.hash = H := transcript_new_program_s2_hash H sem.transcript.state ht0_ok
  -- Exit #4 (ht1_ok)
  obtain ⟨⟨gamma, t1⟩, ht1_ok⟩ :=
    transcript_scalar_program_total platform H t0 27#u8 (alloc.vec.Vec.deref y1) true
  have ht1_hash : t1.hash = H :=
    (transcript_scalar_program_state_hash platform H t0 27#u8 (alloc.vec.Vec.deref y1) true ht1_ok).1.trans ht0_hash
  -- Exit #5 (hgp)
  obtain ⟨gp, hgp⟩ := weights_powers_total platform 29#usize (by omega) gamma
  -- Exit #6 (hq)
  obtain ⟨q, hq, hq_len⟩ := opening_batch_total platform (alloc.vec.Vec.deref coefficients) gp hcoeffs_deref
  have hq_deref : (alloc.vec.Vec.deref q).val.length = 1024 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hq_len
  -- Exit #7 (hw)
  obtain ⟨w, hw, hw_var⟩ := weights_new_s2_total platform sem.alpha sem.z
  -- Exit #8 (hinactive)
  obtain ⟨inactive, hinactive⟩ := opening_inactive_total platform (alloc.vec.Vec.deref q) hq_deref w hw_var
  obtain ⟨a1, ha1⟩ := wide_exact_to_le_bytes_total platform inactive
  -- Exit #9 (ht2_ok)
  obtain ⟨⟨kappa, t2⟩, ht2_ok⟩ :=
    transcript_scalar_program_total platform H t1 28#u8 (Array.to_slice a1) false
  have ht2_hash : t2.hash = H :=
    (transcript_scalar_program_state_hash platform H t1 28#u8 (Array.to_slice a1) false ht2_ok).1.trans ht1_hash
  -- Exit #10 (hval1)
  obtain ⟨val1, hval1, hval1_len⟩ :=
    weights_materialize_s2_total platform w hw_var kappa (htry_we 1024#usize (by omega))
  have hval1_deref : (alloc.vec.Vec.deref val1).val.length = 1024 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hval1_len
  -- Exit #11 (hc0)
  obtain ⟨c0, hc0⟩ := prover_round_total platform (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref val1)
    (by omega) (by omega)
  obtain ⟨c0bytes, hc0bytes, _⟩ := encoded_slice_total platform (Array.to_slice c0)
    (by simp [Array.to_slice, c0.property])
  -- Exit #12 (ht3_ok)
  obtain ⟨⟨alpha0, t3⟩, ht3_ok⟩ :=
    transcript_scalar_program_total platform H t2 29#u8 (alloc.vec.Vec.deref c0bytes) false
  have ht3_hash : t3.hash = H :=
    (transcript_scalar_program_state_hash platform H t2 29#u8 (alloc.vec.Vec.deref c0bytes) false ht3_ok).1.trans ht2_hash
  -- Exit #13 (hq1)
  obtain ⟨q1, hq1, hq1_len⟩ := prover_fold_total platform (alloc.vec.Vec.deref q) (by omega) alpha0 false
  have hq1_deref : (alloc.vec.Vec.deref q1).val.length = 256 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  -- Exit #14 (hw1)
  obtain ⟨w1, hw1, hw1_len⟩ := prover_fold_total platform (alloc.vec.Vec.deref val1) (by omega) alpha0 true
  have hw1_deref : (alloc.vec.Vec.deref w1).val.length = 256 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  -- Exit #15 (hval2)
  obtain ⟨val2, hval2, hval2_len⟩ := encoding_domain_evaluate_wide_exact_total platform
    backend.domain hdom (alloc.vec.Vec.deref q1) hq1_deref htry_we
  have hval2_deref : (alloc.vec.Vec.deref val2).val.length = 262144 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hval2_len
  -- Exit #16 (hsalts72_ok)
  obtain ⟨val3, hsalts72_ok, hval3_len⟩ :=
    derive_private_salts_program_total platform H reserved ctx hctx hseed htry_salts
  -- Exit #17 (hleaves_ok)
  obtain ⟨leaves, hleaves_ok, hleaves_len⟩ := folded_leaves_program_total platform
    (wide_exact_to_le_bytes_total platform) H (alloc.vec.Vec.deref val2) hval2_deref val3 hval3_len
  -- Exit #18 (htree_ok)
  obtain ⟨val4, htree_ok, htree_levels, htree_top⟩ :=
    binary_tree_new_program_total platform H leaves hleaves_len
  -- Exit #19 (hroot)
  obtain ⟨root, hroot⟩ := binary_tree_root_total platform val4 htree_levels (htree_top (by omega))
  -- Exit #20 (hc1)
  obtain ⟨c1, hc1⟩ := prover_round_total platform (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1)
    (by omega) (by omega)
  obtain ⟨c1bytes, payload, payload1, hc1bytes, hpayload, hpayload1⟩ :=
    stage8_c1_payload_ok platform root c1
  -- Exit #21 (ht4_ok)
  obtain ⟨⟨alpha1, t4⟩, ht4_ok⟩ :=
    transcript_scalar_program_total platform H t3 30#u8 (alloc.vec.Vec.deref payload1) false
  obtain ⟨ht4_hash', s4, ht4_state⟩ :=
    transcript_scalar_program_state_hash platform H t3 30#u8 (alloc.vec.Vec.deref payload1) false ht4_ok
  have ht4_eq : t4 = { state := sourceState s4, hash := H } := by
    cases t4 with
    | mk st h =>
      dsimp only at ht4_hash' ht4_state
      rw [ht4_state, ht4_hash', ht3_hash]
  -- Exit #22 (hfinal)
  obtain ⟨final_message, hfinal, hfinal_len⟩ :=
    prover_fold_total platform (alloc.vec.Vec.deref q1) (by omega) alpha1 false
  have hfinal_deref : (alloc.vec.Vec.deref final_message).val.length = 64 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  -- Exit #23 (hfbytes)
  obtain ⟨fbytes, hfbytes, hfbytes_len⟩ :=
    encoded_slice_total platform (alloc.vec.Vec.deref final_message) (by omega)
  have hfbytes_deref : (alloc.vec.Vec.deref fbytes).val.length < 2 ^ 32 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  -- Exit #24 (ht5_ok)
  obtain ⟨⟨qres, t5⟩, ht5_ok⟩ :=
    transcript_queries_program_total platform hmap H s4 (alloc.vec.Vec.deref fbytes) hfbytes_deref
  rw [← ht4_eq] at ht5_ok
  exact ⟨{
    hne_s2 := variant_s2_ne_s2
    coefficients := coefficients
    hcoeffs := hcoeffs
    scp := scp
    hscp := hscp
    we := we
    we1 := we1
    hwe := hwe
    hwe1 := hwe1
    y1 := y1
    hy1 := hy1
    semStateBytes := sem.transcript.state
    hsemState := sem_transcript_state_eq oracleDigest sem
    t0 := t0
    ht0_ok := ht0_ok
    gamma := gamma
    t1 := t1
    ht1_ok := ht1_ok
    gp := gp
    hgp := hgp
    q := q
    hq := hq
    w := w
    hw := hw
    inactive := inactive
    hinactive := hinactive
    a1 := a1
    ha1 := ha1
    kappa := kappa
    t2 := t2
    ht2_ok := ht2_ok
    val1 := val1
    hval1 := hval1
    c0 := c0
    hc0 := hc0
    c0bytes := c0bytes
    hc0bytes := hc0bytes
    alpha0 := alpha0
    t3 := t3
    ht3_ok := ht3_ok
    q1 := q1
    w1 := w1
    hq1 := hq1
    hw1 := hw1
    val2 := val2
    hval2 := hval2
    val3 := val3
    hsalts72_ok := hsalts72_ok
    leaves := leaves
    hleaves_ok := hleaves_ok
    val4 := val4
    htree_ok := htree_ok
    hsome_or := some_or_some_eq val4 verifier.Error.Allocation
    root := root
    hroot := hroot
    c1 := c1
    hc1 := hc1
    c1bytes := c1bytes
    hc1bytes := hc1bytes
    payload := payload
    hpayload := hpayload
    payload1 := payload1
    hpayload1 := hpayload1
    alpha1 := alpha1
    t4 := t4
    ht4_ok := ht4_ok
    final_message := final_message
    hfinal := hfinal
    fbytes := fbytes
    hfbytes := hfbytes
    qres := qres
    t5 := t5
    ht5_ok := ht5_ok
  }⟩

#print axioms stage8_exits_settled

end PTOP.R2L.X8
end
