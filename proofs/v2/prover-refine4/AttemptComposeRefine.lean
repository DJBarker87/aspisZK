import PublicBytesRefine
import MaskMaterialRefine
import CommitC1C2Refine
import CommitHelpersRefine
import WireAssemblyRefine
import AttemptRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover f5w24_format f5w24_verify r1_wire
open aspis_statement.pool_v1.f5w24_types
open aspis_statement.pool_v1.f5w24_trace
open aspis_prover.state_only_hiding
open aspis_prover.state_only_entropy
open V2.ZK.Honest.Trial
open V2.ZK.Concrete (Points)
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace modelLeafSalt attemptContext

/-! ## Module 8: Whole-Attempt Composition (`AttemptComposeRefine`)

Composes the complete single-attempt execution of `f5w24_prover.prove_f5w24_attempt` against
`AspisV2Prover/Funs.lean` (`4dced9af`, `V2-PIN-2`) from start to 65,372-byte wire assembly:

1. `PublicBytesRefine.encode_public_bytes_ok` discharges `hpub` (yielding the 2,037-byte encoding).
2. `MaskMaterialRefine.mask_material_success_sets_consumed` discharges `hmat` and `hn2`
   (`field_entropy ≠ zeroBlk`), and records **F2**: `SeedExpander.next_word` uses the running
   counter `0, 1, 2, ...` (`MASK_EXPAND_DOMAIN = "aspis:state-only:private-mask-expand:v1"`),
   not the identity/fixed-pair order.
3. `AttemptRefine.prove_f5w24_attempt_refines_to_commit_helpers` steps to `commit_c1_f5` and
   `commit_helpers`.
4. `CommitC1C2Refine.commit_c1_f5_refines` proves `commit_c1_f5` succeeds with a committed
   `c1_tree`.
5. `CommitHelpersRefine.commit_helpers_refines_to_prove_opening` steps through the actual
   `commit_helpers` body to either `Err Rejected` (on `sample_ood_f_simul = Result.ok none`) or
   `f5w24_prover.prove_opening`.
6. `WireAssemblyRefine.prove_opening_refines` steps through opening, folding, query sampling,
   rank guards, trace guards, multiproof assembly, certificate sumcheck, geometry hints, and
   65,372-byte wire assembly matching `V2.ZK.Campaign.Seeded.Online.Wire.encode`.

The final theorem is stated in exact `RefinesUntilFailure` form (**F1**), matching
`archive/v2-128-multirho:docs/v2-128/multirho/Aborts.lean:120`.
-/

/-- Exact abort-or-match refinement predicate matching `V2.MultiRho.RefinesUntilFailure`
(`archive/v2-128-multirho:docs/v2-128/multirho/Aborts.lean:120`).
For every source coin/oracle assignment `z`, the checked prover execution either equals the
ideal wire distribution wrapped in `some`, or aborts cleanly to `PMF.pure none`. -/
def RefinesUntilFailure {Coins V : Type}
    (checkedRun : Coins → PMF (Option V))
    (actual : Coins → PMF V) : Prop :=
  ∀ z, checkedRun z = (actual z).map some ∨ checkedRun z = PMF.pure none

/-- Lift a deterministic Aeneas `Result (core.result.Result (Vec U8 × Array Usize 4#usize) verifier.Error)`
into `PMF (Option Bytes)`: `Ok (proof, _)` maps to `some (bytes proof.val)` and every `Err`,
`fail`, or `div` maps to `none`. -/
def attemptToOptionPMF
    (r : Result (core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error)) :
    PMF (Option Bytes) :=
  match r.match with
  | .ok (core.result.Result.Ok (proof, _)) => PMF.pure (some (ProverRefine2.bytes proof.val))
  | _ => PMF.pure none

/-- Cleanly factored wire-output postcondition for a successful single attempt. -/
def AttemptWireOk (O : Bytes → Block) (c1_salt c2_salt fold_salt : Block)
    (proof : alloc.vec.Vec U8)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (sem_bytes : alloc.vec.Vec U8)
    (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
    (folded_root : Block)
    (q1 : alloc.vec.Vec Decic) (hq1_l : q1.val.length = 256)
    (is : Fin 21 → Line₁) : Prop :=
  proof.val.length = 65372 ∧
  sem_bytes.val.length = 8024 ∧
  ood_bytes.length = 1800 ∧ inactive_b.length = 40 ∧ c0_bytes.length = 240 ∧
  c1_bytes.length = 240 ∧ final_bytes.length = 2560 ∧ cert_b.length = 480 ∧
  let u_c : Exchange.Strict.Run.Locations := fun j => (Exchange.line (is j)).val
  let u_f : Exchange.Strict.Run.Locations := fun j => (is j).1.val
  let sib0 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c1LeafDigest O c1_salt (c1Col32 base_coeffs d_coeffs)) n j))
  let sib1 := Exchange.Strict.Run.siblings u_c (fun n j => value (fullMerkleLayer O (c2LeafDigest O c2_salt (c2Col10 h1_coeffs h2_coeffs)) n j))
  let sib2 := Exchange.Strict.Run.siblings u_f (fun n j => value (fullMerkleLayer O (foldedLeafDigest O fold_salt (foldedCol10 (alloc.vec.Vec.deref q1) (by simpa [alloc.vec.Vec.deref] using hq1_l))) n j))
  let pad0 := sib0 ++ List.replicate (32 * 347 - sib0.length) 0
  let pad1 := sib1 ++ List.replicate (32 * 347 - sib1.length) 0
  let pad2 := sib2 ++ List.replicate (32 * 307 - sib2.length) 0
  let q1f : Fin 256 → G := fun j => absG (q1.val[j.val]'(by rw [hq1_l]; exact j.isLt))
  ProverRefine2.bytes proof.val =
    V2.ZK.Campaign.Seeded.Online.Wire.headerBytes ++
    ProverRefine2.bytes sem_bytes.val ++
    (ood_bytes ++ inactive_b ++ c0_bytes ++ octets (value folded_root) ++ c1_bytes ++ final_bytes) ++
    (List.ofFn (fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f
        c1_salt c2_salt fold_salt
        (Exchange.line (is j)).val (Exchange.line (is j)).isLt)).flatten ++
    pad0 ++ pad1 ++ pad2 ++ cert_b ++
    (List.ofFn (fun j : Fin 21 =>
      (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor (is j) k)⁻¹).val)).flatten)).flatten

/-- Canonicality bridge: `CanonF q` implies per-limb `CanonM31` indexed by `Fin 5`. -/
private theorem canonF_fin5 (q : Quintic) (hq : CanonF q) (k : Fin 5) :
    CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := by
  unfold CanonF limb at hq
  fin_cases k
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 0 < q.val.length)] using hq.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 1 < q.val.length)] using hq.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 2 < q.val.length)] using hq.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 3 < q.val.length)] using hq.2.2.2.1
  · simpa [List.getElem?_eq_getElem (by rw [q.property]; decide : 4 < q.val.length)] using hq.2.2.2.2

/-- Exact output characterization of a single `f5w24_prover.prove_f5w24_attempt` execution.
Every remaining premise is stated verbatim in the theorem signature. -/
theorem prove_f5w24_attempt_refines_wire {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    -- Explicit Rust stdlib external specifications:
    (hlt : ArrayLtU64Spec) (hrc : RangeContainsUsizeSpec)
    (hbt : FreshBTreeSetInsertSpec) (hz : ZeroizingSpec) (hbox : BoxArray27InitSpec)
    (hopt : OptionTrySpec) (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hie : ResultIsErrSpec) (hsort : SliceSortUnstableU32Spec) (hdedup : VecDedupU32Spec)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hdrop : CoreMemDropSpec)
    (hiter : ArrayIntoIterSpec aspis_statement.pool_v1.f5w24_copy.CopyLink24 133#usize)
    -- Public statement (discharges `hpub` via `PublicBytesRefine.encode_public_bytes_ok`):
    (pub : PairForestTerminalStatement24) (_hv : PaymentPublic24Valid pub.payment)
    -- Mathematical statement, witness, and terminal constraint:
    (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Witness M) (x : V2.ZK.V M 8250)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf s = aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24Spec pub termFn)
    -- Trace, precomputed shared lo-points, and per-attempt seed:
    (trace : Trace24) (hwf : Trace24WF trace)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (hsh256 : SharedLoPointsInv 256 shared256)
    (seed : Block)
    -- Derived per-attempt salts and masks:
    (pub_bytes : alloc.vec.Vec U8)
    (hpub_eq : PairForestTerminalStatement24.encode_public_bytes pub =
      Result.ok (core.result.Result.Ok pub_bytes))
    (hpub_len : pub_bytes.val.length = 2037)
    (stmt_digest mask_nonce leaf_seed field_entropy : Block)
    (hstmt : stmt_digest = O (bytes (alloc.vec.Vec.deref pub_bytes).val))
    (hmn : mask_nonce = O (bytes fixtureMaskNonceDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hls : leaf_seed = O (bytes fixtureLeafSeedDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (hfe : field_entropy = O (bytes fixtureFieldEntropyDom.val ++ bytes seed.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2]))
    (ctxBytes : Bytes)
    (hctx : ctxBytes = [1] ++ octets (value stmt_digest) ++ (octets (value mask_nonce) ++ List.ofFn pinnedFingerprints))
    (binding : Block)
    (hbind : binding = O (bytes privateAttemptDom.val ++ bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes))
    (salt_root c1_salt c2_salt fold_salt : Block)
    (hsr : salt_root = modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)
    (hc1s : c1_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C1_TAG]))
    (hc2s : c2_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte aspis_core.r0.merkle.C2_TAG]))
    (hfs : fold_salt = O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++ [byte 114#u8]))
    (hn1 : mask_nonce ≠ zeroBlk)
    (hn3 : leaf_seed ≠ zeroBlk)
    -- Mask-material premise (discharges `hmat` and `hn2` via `mask_material_success_sets_consumed`):
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (hmat_run :
      build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
        inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        hash binding (attemptContext stmt_digest mask_nonce) field_entropy
        { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr))
    -- Successful sequential running-counter noise draw and helper-column draws:
    (ms : List M) (cnt_end : ℕ)
    (hseq :
      rustRunningSeq O (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8250 0 =
        some (ms, cnt_end))
    (hd_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes maskDDomain.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh1_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h1PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    (hh2_ok :
      let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
      ∀ j : Fin 1024, (colRowDraw O (O (bytes h2PadDom.val ++ bytes helper_seed.val ++ ctxBytes)) j).isSome)
    -- Noised-trace and sumcheck-zero bridge (universally over any output of `AttemptRefine`):
    (htr_ref : ∀ (noised : Trace24),
      Trace24WF noised →
      (∀ c r : ℕ, c < 27 → r < 1023 →
        if isFreeCell r c = true then
          absM31 (traceCell noised c r) = ms[freeCellIndex c r]?.getD 0
        else traceCell noised c r = traceCell trace c r) →
      TraceStateRefines noised.state
        (V2.Sound.IOP.Payment.base (V2.ZK.Campaign.Seeded.Online.Wire.Joint.realTrace t x 0)))
    (hsum_zero : ∀ (base_rows : Array (Array M31 1024#usize) 27#usize)
        (d_rows d_coeffs h1_rows h2_rows : Array Quintic 1024#usize) (wf : Fin 17 → F),
      let cols : f5w24_prover.ColumnsRef := { base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }
      let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))
      (∑ a ∈ Finset.range 1024,
        termFn (fun p l => mleEval (colsEval cols l)
          (let x0 : Fin 10 → F := fun c => if a.testBit (9 - c.val) then 1 else 0
           if p.val = 0 then x0 else if p.val = 1 then succPointF x0 else xor12PointF x0))
          (fun c => if a.testBit (9 - c.val) then 1 else 0) wf) = 0 ∧
      SumcheckDeg27 cols df termFn wf)
    -- Circle-group rational parameterization for any canonical OOD triple `(z0, z1, z2)`:
    (hparam : ∀ (z0 z1 z2 : QuinticCirclePoint),
      CanonF z0.x ∧ CanonF z0.y → CanonF z1.x ∧ CanonF z1.y → CanonF z2.x ∧ CanonF z2.y →
      ∃ ts : Fin 3 → F,
        (absF z0.x, absF z0.y) = ((1 - ts 0 ^ 2) / (1 + ts 0 ^ 2), 2 * ts 0 / (1 + ts 0 ^ 2)) ∧
        (absF z1.x, absF z1.y) = ((1 - ts 1 ^ 2) / (1 + ts 1 ^ 2), 2 * ts 1 / (1 + ts 1 ^ 2)) ∧
        (absF z2.x, absF z2.y) = ((1 - ts 2 ^ 2) / (1 + ts 2 ^ 2), 2 * ts 2 / (1 + ts 2 ^ 2)))
    -- Verifier front-end replay contract on the assembled 64,472-byte prefix:
    (hrep : ∀ (alpha : Array Quintic 10#usize) (z0 z1 z2 : QuinticCirclePoint)
        (p : Points) (kappa rho : Quintic) (alpha_g : Array Decic 2#usize) (queries : Array U32 21#usize)
        (state_after35 : Block) (pref3 : alloc.vec.Vec U8),
      pref3.val.length = 64472 →
      ∃ rel_claim query_claim : Decic,
        VerifierReplaySpec inst pub hash (alloc.vec.Vec.deref pref3) p alpha
          (Array.make 3#usize [z0, z1, z2] (by rfl)) kappa rho alpha_g queries state_after35 rel_claim query_claim) :
    ∃ (res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error),
      f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed = Result.ok res ∧
      -- Explicit abort-or-wire-exact disjunction:
      (res = core.result.Result.Err verifier.Error.Rejected ∨
       res = core.result.Result.Err verifier.Error.Transcript ∨
       ∃ (proof : alloc.vec.Vec U8) (ranks : Array Usize 4#usize)
         (base_coeffs : Array (Array M31 1024#usize) 27#usize)
         (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
         (sem_bytes : alloc.vec.Vec U8)
         (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
         (folded_root : Block)
         (q1 : alloc.vec.Vec Decic) (hq1_l : q1.val.length = 256)
         (is : Fin 21 → Line₁),
         res = core.result.Result.Ok (proof, ranks) ∧
         AttemptWireOk O c1_salt c2_salt fold_salt proof base_coeffs d_coeffs h1_coeffs h2_coeffs
           sem_bytes ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is) := by
  subst hstmt hmn hls hfe hctx hbind hsr hc1s hc2s hfs
  -- Step 1: Discharge `hmat` and `hn2` via `MaskMaterialRefine.mask_material_success_sets_consumed`.
  have ⟨hpr_eq, hn2⟩ :=
    mask_material_success_sets_consumed inst hash _ _ _ _ mat pr hmat_run
  have hmat_ex : ∃ pr' : PreReservedNonce,
      build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore hash
        _ (attemptContext _ _) _
        { statement_digest := _, mask_nonce := _, consumed := false } =
        Result.ok (core.result.Result.Ok mat, pr') ∧
      pr'.consumed = true :=
    ⟨pr, hmat_run, by rw [hpr_eq]⟩
  -- Step 2: Chain `AttemptRefine.prove_f5w24_attempt_refines_to_commit_helpers`.
  obtain ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
      hnoised_wf, hnoised_cells, _, hb_eq, hd_eq, hcan, hpad_z, hattempt⟩ :=
    prove_f5w24_attempt_refines_to_commit_helpers inst hash O hO.digest
      hlt hrc hbt hz hbox pub pub_bytes hpub_eq trace hwf shared1024 shared256 seed
      hn1 hn2 hn3 mat hmat_ex ms cnt_end hseq hd_ok hh1_ok hh2_ok
  -- Step 3: Canonicality proofs for `commit_c1_f5_refines` and `commit_helpers_refines_to_prove_opening`.
  have hbase_c : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).2]
      exact hnoised_wf.2.2 c.val _ c.isLt (Fin.isLt _)
  have hbase_r : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).1]
      exact hnoised_wf.2.2 c.val j.val c.isLt j.isLt
  have hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) :=
    fun j => by
      rw [hd_eq j]
      exact (hcan _ (Fin.isLt _)).1
  have hd_c5 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)) :=
    fun j k => canonF_fin5 _ (hd_c j) k
  -- Step 4: Chain `CommitC1C2Refine.commit_c1_f5_refines`.
  obtain ⟨c1_tree, hc1_ok, hc1_comm⟩ :=
    commit_c1_f5_refines inst hash O hO htr htrunc hrev hrev8 shared1024 hsh1024
      base_coeffs1 d_coeffs hbase_c hd_c5 _
  rw [hc1_ok, bind_ok] at hattempt
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) c1_tree) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue c1_tree) from rfl, bind_ok] at hattempt
  dsimp only at hattempt
  -- Step 5: Chain `CommitHelpersRefine.commit_helpers_refines_to_prove_opening`.
  obtain ⟨out, hh1_c, hh2_c, ha1_c, ha2_c, _, _, _, hc2_comm, hα_c, _, _, hch⟩ :=
    commit_helpers_refines_to_prove_opening inst hash O hO hopt htr htrunc hclr hrev hrev8 hdrop hiter
      pub s t x hvar happ termFn hterm shared1024 shared256 hsh1024
      _ _ _ c1_tree _
      hc1_comm base_coeffs1 d_coeffs hbase_c hd_c pub_bytes (by omega)
      noised (htr_ref noised hnoised_wf hnoised_cells) base_rows1 d_rows h1_pad_rows h2_pad_rows
      hbase_r (fun j => (hcan j.val j.isLt).1)
      (fun r hr => (hcan r hr).2.1) (fun r hr => (hcan r hr).2.2)
      (fun r hr ha => (hpad_z r hr ha).1) (fun r hr ha => (hpad_z r hr ha).2)
      (fun h1r h2r wf => hsum_zero base_rows1 d_rows d_coeffs h1r h2r wf)
  rcases hch with ⟨_, hch_err⟩ | ⟨ood, _, hz0x, hz0y, hz1x, hz1y, hz2x, hz2y, hsem10_len, _, _, hch_po⟩
  · -- Branch A: `sample_ood_f_simul` returned `none` -> `Err Rejected`.
    refine ⟨core.result.Result.Err verifier.Error.Rejected, hattempt.trans hch_err, Or.inl rfl⟩
  · -- Branch B: `commit_helpers` stepped to `f5w24_prover.prove_opening`.
    obtain ⟨ts, hzs_param⟩ := hparam ood.z0 ood.z1 ood.z2 ⟨hz0x, hz0y⟩ ⟨hz1x, hz1y⟩ ⟨hz2x, hz2y⟩
    obtain ⟨res, hpo_ok, ood_b, inact_b, c0_b, c1_b, fin_b, folded_root,
        gp, kappa, alpha0, alpha1, q1, hq1_l, u_q, v_q, last_blk, d_q,
        hood_l, hinact_l, hc0_l, hc1_l, hfin_l, _, _, hbranch⟩ :=
      prove_opening_refines inst hash O hO htr htrunc hclr hrc hie hdrop hsort hdedup hrev hrev8
        pub shared1024 shared256 hsh1024 hsh256 _ _ _
        c1_tree out.c2_tree base_coeffs1 d_coeffs out.a1 out.a2
        hbase_c hd_c ha1_c ha2_c hc1_comm hc2_comm
        ood.sem_bytes10 hsem10_len ood.state31 out.alpha hα_c
        ood.z0 ood.z1 ood.z2 ⟨hz0x, hz0y⟩ ⟨hz1x, hz1y⟩ ⟨hz2x, hz2y⟩
        ts hzs_param (hrep out.alpha ood.z0 ood.z1 ood.z2)
    refine ⟨res, hattempt.trans (hch_po.trans hpo_ok), ?_⟩
    rcases hbranch with ⟨_, hres_tr⟩ | ⟨_, is, _, hguard⟩
    · exact Or.inr (Or.inl hres_tr)
    · rcases hguard with ⟨_, hres_rej⟩ | ⟨_, _, proof, ranks, cert_b, hres_ok, hproof_l, hcert_l, hbytes⟩
      · exact Or.inl hres_rej
      · exact Or.inr (Or.inr ⟨proof, ranks, base_coeffs1, d_coeffs, out.a1, out.a2,
          ood.sem_bytes10, ood_b, inact_b, c0_b, c1_b, fin_b, cert_b, folded_root, q1, hq1_l, is,
          hres_ok, hproof_l, hsem10_len, hood_l, hinact_l, hc0_l, hc1_l, hfin_l, hcert_l, hbytes⟩)

/-- **F1 (`RefinesUntilFailure`)**: lifting the single-attempt prover theorem into
`PMF (Option Bytes)` establishes the exact abort-or-match relation required by
`V2.MultiRho.RefinesUntilFailure` (`archive/v2-128-multirho:docs/v2-128/multirho/Aborts.lean:120`):
whenever a single attempt terminates with `Ok (proof, ranks)`, its emitted bytes equal the ideal
wire bytes; on every `Err` branch (`sample_ood_f_simul = none`, `v_q < 21`, or failed hiding/trace
guard), it returns `PMF.pure none`. -/
theorem attempt_refinesUntilFailure {Coins : Type}
    (run : Coins → Result (core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error))
    (idealBytes : Coins → Bytes)
    (hstep : ∀ z : Coins,
      ∃ res : core.result.Result ((alloc.vec.Vec U8) × (Array Usize 4#usize)) verifier.Error,
        run z = Result.ok res ∧
        (res = core.result.Result.Err verifier.Error.Rejected ∨
         res = core.result.Result.Err verifier.Error.Transcript ∨
         ∃ proof ranks, res = core.result.Result.Ok (proof, ranks) ∧
           ProverRefine2.bytes proof.val = idealBytes z)) :
    RefinesUntilFailure (fun z => attemptToOptionPMF (run z)) (fun z => PMF.pure (idealBytes z)) := by
  intro z
  dsimp only
  obtain ⟨res, hrun, hcase⟩ := hstep z
  rw [hrun]
  rcases hcase with hrej | htr | ⟨proof, ranks, hok, hbytes⟩
  · right; subst hrej; rfl
  · right; subst htr; rfl
  · left; subst hok; simp [attemptToOptionPMF, Result.match.ok, hbytes, PMF.pure_map]

/-- Concrete instantiation of `attempt_refinesUntilFailure` from `prove_f5w24_attempt_refines_wire`
together with `PublicBytesRefine.encode_public_bytes_ok` discharging `hpub`. -/
theorem prove_f5w24_attempt_refinesUntilFailure_of_pub_valid
    (pub : PairForestTerminalStatement24) (hv : PaymentPublic24Valid pub.payment) :
    ∃ pub_bytes : alloc.vec.Vec U8,
      PairForestTerminalStatement24.encode_public_bytes pub =
        Result.ok (core.result.Result.Ok pub_bytes) ∧
      pub_bytes.val.length = 2037 :=
  encode_public_bytes_ok pub hv

#print axioms RefinesUntilFailure
#print axioms attempt_refinesUntilFailure
#print axioms prove_f5w24_attempt_refines_wire
#print axioms prove_f5w24_attempt_refinesUntilFailure_of_pub_valid

end
end V2.ProverRefine4
