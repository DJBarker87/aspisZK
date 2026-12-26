import ArithGeneralise
import ArithMaskBridge
import ArithModelBalance
import ArithNoise
import ArithTerminal
noncomputable section

namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open aspis_core.state_only_hiding f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

local notation "e₀" => Cost2.v2EquivF_comp

/-! ### 1. Salt, context, and column-draw identities under `R3.FieldOrder.layout` -/

def stmtBlk (H : MultiRho3.Hash) (p : Forest.Derivation.Public) : Block :=
  block (H (List.ofFn p.bytes))

def rowBlk (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) (j : Fin 10) : Block :=
  block (MultiRho3.row H p (H (List.ofFn p.bytes)) s i j)

def ctxBytesOf (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) : Bytes :=
  [1] ++ octets (value (stmtBlk H p)) ++
    (octets (value (rowBlk H p s i 1)) ++ List.ofFn pinnedFingerprints)

def saltBlk (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) (tag : U8) : Block :=
  modelLeafSalt (block ∘ H) (rowBlk H p s i 4) (stmtBlk H p) (rowBlk H p s i 1)
    (rowBlk H p s i 3) tag 0#u32

def colSeedBlk (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8) (d : Slice U8) : Block :=
  block (H (ProverRefine2.bytes d.val ++ ProverRefine2.bytes (saltBlk H p s i 127#u8).val ++
    ctxBytesOf H p s i))

private theorem tagNonce_eq : ProverRefine2.bytes fixtureMaskNonceDom.val = Forest.Derivation.nonce := by
  unfold Forest.Derivation.nonce Forest.Derivation.text; decide
private theorem tagLeaf_eq : ProverRefine2.bytes fixtureLeafSeedDom.val = Forest.Derivation.secret := by
  unfold Forest.Derivation.secret Forest.Derivation.text; decide
private theorem tagField_eq : ProverRefine2.bytes fixtureFieldEntropyDom.val = Forest.Derivation.entropy := by
  unfold Forest.Derivation.entropy Forest.Derivation.text; decide
private theorem tagPre_eq : ProverRefine2.bytes privateAttemptDom.val = Forest.Derivation.pre := by
  unfold Forest.Derivation.pre Forest.Derivation.text; decide

theorem derived_blks (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (v : Bytes) (hv : v = List.ofFn p.bytes) :
    stmtBlk H p = block (H v) ∧
    rowBlk H p s i 1 = block (H (ProverRefine2.bytes fixtureMaskNonceDom.val ++
      ProverRefine2.bytes (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) ∧
    rowBlk H p s i 3 = block (H (ProverRefine2.bytes fixtureLeafSeedDom.val ++
      ProverRefine2.bytes (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) ∧
    rowBlk H p s i 2 = block (H (ProverRefine2.bytes fixtureFieldEntropyDom.val ++
      ProverRefine2.bytes (block (MultiRho3.attemptSeed H s i)).val ++ v ++ [2])) := by
  rw [hv, tagNonce_eq, tagLeaf_eq, tagField_eq, ← octets_value, roundtrip]
  simp only [List.append_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem binding_blk (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints) (v : Bytes) (hv : v = List.ofFn p.bytes) :
    rowBlk H p s i 4 = block (H (ProverRefine2.bytes privateAttemptDom.val ++ v ++ [2] ++ ctxBytesOf H p s i)) := by
  rw [hv, tagPre_eq, ctxBytesOf, ← fp]
  simp only [stmtBlk, rowBlk, roundtrip]
  rfl

theorem nonzero_blks (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : (MultiRho3.permSeed R3.FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    rowBlk H p s i 1 ≠ zeroBlk ∧ rowBlk H p s i 2 ≠ zeroBlk ∧ rowBlk H p s i 3 ≠ zeroBlk := by
  have nz (j : Fin 10) (h : MultiRho3.row H p (H (List.ofFn p.bytes)) s i j ≠ 0) :
      rowBlk H p s i j ≠ zeroBlk := by
    intro eq
    have z : value zeroBlk = 0 := by decide +kernel
    apply h
    rw [← roundtrip (MultiRho3.row H p (H (List.ofFn p.bytes)) s i j)]
    exact (congrArg value eq).trans z
  simp only [MultiRho3.permSeed] at ok
  split at ok
  next yes => exact ⟨nz 1 yes.1, nz 2 yes.2.1, nz 3 yes.2.2.1⟩
  next => contradiction

theorem rootSalt_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints) :
    saltBlk H p s i 125#u8 = rowBlk H p s i 6 := by
  unfold saltBlk modelLeafSalt
  simp only [Function.comp_apply, stmtBlk, rowBlk, roundtrip, ← fp, List.append_assoc]
  rfl

theorem treeSalts_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints) :
    let key := fun tag => block (H (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++
      octets (value (saltBlk H p s i 125#u8)) ++ ctxBytesOf H p s i ++ [tag]))
    rowBlk H p s i 7 = key (byte aspis_core.r0.merkle.C1_TAG) ∧
    rowBlk H p s i 8 = key (byte aspis_core.r0.merkle.C2_TAG) ∧
    rowBlk H p s i 9 = key (byte 114#u8) := by
  simp only [rootSalt_eq H p s i fp, ctxBytesOf, rowBlk, stmtBlk, roundtrip, ← fp]
  unfold aspis_core.r0.merkle.C1_TAG aspis_core.r0.merkle.C2_TAG
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem taggedSalt_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints) (k : Fin 2) :
    saltBlk H p s i (if k = 0 then 126#u8 else 127#u8) =
      block (tagWord H p (H (List.ofFn p.bytes)) s (i, k)) := by
  unfold saltBlk modelLeafSalt tagWord
  simp only [Forest.Derivation.Extended.extra, Forest.Derivation.Extended.tagged,
    Forest.Derivation.values, MultiRho3.rowAt, Function.comp_apply, stmtBlk, rowBlk, roundtrip, ← fp,
    List.append_assoc]
  fin_cases k <;> rfl

theorem colSeedBlk_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints) (k : Fin 5) (hk : 2 ≤ k.val)
    (d : Slice U8) (hdom : ProverRefine2.bytes d.val = seedDomain k) :
    colSeedBlk H p s i d = block (expandSeed H p (H (List.ofFn p.bytes)) s (i, k)) := by
  have a : saltBlk H p s i 127#u8 = block (tagWord H p (H (List.ofFn p.bytes)) s (i, 1)) :=
    taggedSalt_eq H p s i fp 1
  rw [colSeedBlk, a, hdom, ← octets_value, roundtrip]
  simp only [expandSeed, ite_eq_right (not_lt.mpr hk),
    Forest.Derivation.values, MultiRho3.rowAt, ctxBytesOf, stmtBlk, rowBlk, roundtrip, ← fp]
  rfl

/-- Exact equality between Rust's `colRowDraw` and the balanced model's `drawAt`
on all three blocks: `c = 0` (`h1PadDom`), `c = 1` (`h2PadDom`), `c = 2` (`maskDDomain`). -/
theorem colRowDraw_eq_drawAt
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints)
    (c : Fin 3) (d : Slice U8) (hdom : ProverRefine2.bytes d.val = seedDomain ⟨2 + c.val, by omega⟩)
    (j : Fin 1024) :
    colRowDraw (block ∘ H) (colSeedBlk H p s i d) j =
      drawAt H p s i ⟨1024 * c.val + j.val, by omega⟩ := by
  let r : Fin 3072 := ⟨1024 * c.val + j.val, by omega⟩
  let k : Fin 5 := ⟨2 + c.val, by omega⟩
  have cEq : col r = k := by apply Fin.ext; unfold col; dsimp [r, k]; omega
  have rEq : (⟨r.val % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = j := Fin.ext (by dsimp [r]; omega)
  rw [colSeedBlk_eq H p s i fp k (by dsimp [k]; omega) d hdom]
  unfold drawAt
  change colRowDraw (block ∘ H) (block (expandSeed H p (H (List.ofFn p.bytes)) s (i, k))) j =
    colRowDraw (block ∘ H) (block (expandSeed H p (H (List.ofFn p.bytes)) s (i, col r)))
      ⟨r.val % 1024, Nat.mod_lt _ (by decide)⟩
  rw [cEq, rEq]

private theorem maskDDom_eq : ProverRefine2.bytes maskDDomain.val = seedDomain ⟨4, by decide⟩ := by
  unfold maskDDomain seedDomain Forest.Derivation.text; decide

private theorem h1PadDom_eq : ProverRefine2.bytes h1PadDom.val = seedDomain ⟨2, by decide⟩ := by
  unfold h1PadDom seedDomain Forest.Derivation.text; decide

private theorem h2PadDom_eq : ProverRefine2.bytes h2PadDom.val = seedDomain ⟨3, by decide⟩ := by
  unfold h2PadDom seedDomain Forest.Derivation.text; decide

attribute [local irreducible] colRowDraw drawAt

theorem colRowDraw_isSome_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (fp : p.fingerprints = pinnedFingerprints)
    (ok : (MultiRho3.permSeed R3.FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    (∀ j : Fin 1024, (colRowDraw (block ∘ H) (colSeedBlk H p s i maskDDomain) j).isSome) ∧
    (∀ j : Fin 1024, (colRowDraw (block ∘ H) (colSeedBlk H p s i h1PadDom) j).isSome) ∧
    (∀ j : Fin 1024, (colRowDraw (block ∘ H) (colSeedBlk H p s i h2PadDom) j).isSome) := by
  have husable : usable e₀ (R3.FieldOrder.layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))) := by
    simp only [MultiRho3.permSeed] at ok
    split at ok
    next h => exact h.2.2.2
    next => contradiction
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [colRowDraw_eq_drawAt H p s i fp 2 maskDDomain maskDDom_eq j]
    exact allRows H p s i husable _
  · rw [colRowDraw_eq_drawAt H p s i fp 0 h1PadDom h1PadDom_eq j]
    exact allRows H p s i husable _
  · rw [colRowDraw_eq_drawAt H p s i fp 1 h2PadDom h2PadDom_eq j]
    exact allRows H p s i husable _

/-! ### 2. Full prefix theorem (`beforeHelpers` + exact balanced `D`, `H1`, `H2` + `C1` tree) -/

attribute [local irreducible] OpenHash.AspisV2Prover.beforeHelpers
  OpenHash.AspisV2Prover.f5w24_prover.prove_f5w24_attempt
  OpenHash.AspisV2Prover.f5w24_prover.commit_helpers
  OpenHash.AspisV2Prover.f5w24_prover.commit_c1_f5
  rustRunningSeq
  aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  modelLeafSalt Wire.Joint.realTrace TraceStateRefines

/-- Under `R3.FieldOrder.layout`, `PinnedAt11 (block ∘ H)`, and `SharedLoPointsInv 1024 lo`,
for EVERY canonical `(pub, tr)` matching `p.bytes` with `p.fingerprints = pinnedFingerprints`
and `permSeed.ok i = true`:
1. `OpenHash.AspisV2Prover.beforeHelpers` succeeds with `.ok (.Ok u)`;
2. `u.noised` has exact cells `coeffWitness (logicalRows (cleanRows (rawRows tr))) + freeMap (Wire.Joint.X _)`;
3. `u.base`, `u.coeffs`, `u.d`, `u.dc`, `u.pad1`, `u.pad2` satisfy all canonicality, permutation, and active-zero invariants;
4. `u.c1` is committed to `c1LeafDigest (block ∘ H) (rowBlk H p s i 7) (c1Col32 u.coeffs u.dc)`;
5. `OpenHash.AspisV2Prover.prove_f5w24_attempt` reduces cleanly to `OpenHash.AspisV2Prover.commit_helpers`
   on those exact arguments. -/
theorem beforeHelpers_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (lib : V2.Prover11.PinnedAt11 (block ∘ H))
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn p.bytes)
    (fp : p.fingerprints = pinnedFingerprints)
    (tr : Trace24) (hwf : Trace24WF tr)
    (lo hi : SharedLoPoints) (hlo : SharedLoPointsInv 1024 lo)
    (ok : (MultiRho3.permSeed R3.FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let alg := pureDigest32 (block ∘ H)
    let seed := block (MultiRho3.attemptSeed H s i)
    ∃ u : HelpersIn,
      OpenHash.AspisV2Prover.beforeHelpers (host H) (fast H) alg pub tr lo hi () seed =
        Result.ok (.Ok u) ∧
      u.salt1 = rowBlk H p s i 7 ∧
      u.salt2 = rowBlk H p s i 8 ∧
      u.salt3 = rowBlk H p s i 9 ∧
      u.encoded = pub_bytes ∧
      Trace24WF u.noised ∧
      (∀ c r, rawRows u.noised c r =
        (Wire.Attempted.coeffWitness (logicalRows (cleanRows (rawRows tr))) +
          ZK3.Concrete.freeMap (Wire.Joint.X ((permSeed R3.FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).expansion i)))
          c (IOP.Payment.rowOrder r)) ∧
      (∀ c : ℕ, (hc : c < 27) → ∀ r : Fin 1024,
        (u.base.val[c]'(by rw [u.base.property]; exact hc)).val[r.val]'(by
          rw [(u.base.val[c]'(by rw [u.base.property]; exact hc)).property]; exact r.isLt) =
          traceCell u.noised c r.val ∧
        (u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).val[r.val]'(by
          rw [(u.coeffs.val[c]'(by rw [u.coeffs.property]; exact hc)).property]; exact r.isLt) =
          traceCell u.noised c (Payment.swapDigits r).val) ∧
      (∀ j : Fin 1024, u.dc.val[j.val]'(by rw [u.dc.property]; exact j.isLt) =
        u.d.val[(Payment.swapDigits j).val]'(by rw [u.d.property]; exact (Payment.swapDigits j).isLt)) ∧
      (∀ k : ℕ, (hk : k < 1024) →
        CanonF (u.d.val[k]'(by rw [u.d.property]; exact hk)) ∧
        CanonF (u.pad1.val[k]'(by rw [u.pad1.property]; exact hk)) ∧
        CanonF (u.pad2.val[k]'(by rw [u.pad2.property]; exact hk))) ∧
      (∀ k : ℕ, (hk : k < 1024) → isActiveMask24 k = true →
        absF (u.pad1.val[k]'(by rw [u.pad1.property]; exact hk)) = 0 ∧
        absF (u.pad2.val[k]'(by rw [u.pad2.property]; exact hk)) = 0) ∧
      TreeCommitted (block ∘ H) (c1LeafDigest (block ∘ H) (rowBlk H p s i 7) (c1Col32 u.coeffs u.dc)) u.c1 ∧
      OpenHash.AspisV2Prover.f5w24_prover.prove_f5w24_attempt (host H) (fast H) alg pub tr lo hi () seed =
        OpenHash.AspisV2Prover.f5w24_prover.commit_helpers (host H) (fast H) alg pub () true lo hi
          u.salt1 u.salt2 u.salt3 u.c1 u.coeffs u.dc u.encoded u.noised u.base u.d u.pad1 u.pad2 := by
  intro alg seed
  have hlib := V2.Prover11.old lib
  obtain ⟨hd, hn, hl, he⟩ := derived_blks H p s i _ hpub_bytes
  have hb := binding_blk H p s i fp _ hpub_bytes
  obtain ⟨hn1, hn2, hn3⟩ := nonzero_blks H p s i ok
  obtain ⟨m, hmat⟩ := build_mask_material_unconditional H p s i e₀ lib fp ok
  obtain ⟨cnt, hseq⟩ := noise_sequence_of_ok H p s i ok
  obtain ⟨hd_ok, hh1_ok, hh2_ok⟩ := colRowDraw_isSome_of_ok H p s i fp ok
  have hnoise_salt : saltBlk H p s i 126#u8 = block (tagWord H p (H (List.ofFn p.bytes)) s (i, 0)) :=
    taggedSalt_eq H p s i fp 0
  have htrees := treeSalts_eq H p s i fp
  have hbase_step := OpenHash.V2.ProverRefine3.prove_f5w24_attempt_refines_to_commit_helpers
    (host H) (fast H) alg () (block ∘ H) (pureDigest32_spec _)
    hlib.less_eq hlib.contains_eq hlib.fresh_eq hlib.wrapper_eq hlib.box_eq
    pub pub_bytes hpub tr hwf lo hi seed
  dsimp only at hbase_step
  simp only [Function.comp_apply] at hbase_step
  rw [← hd, ← hn, ← hl, ← he] at hbase_step
  have hctx_eq : ([1] ++ octets (value (stmtBlk H p)) ++
      (octets (value (rowBlk H p s i 1)) ++ List.ofFn pinnedFingerprints)) = ctxBytesOf H p s i := rfl
  rw [hctx_eq, ← hb] at hbase_step
  have hsalt126 : modelLeafSalt (block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 126#u8 0#u32 = saltBlk H p s i 126#u8 := rfl
  have hsalt127 : modelLeafSalt (block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 127#u8 0#u32 = saltBlk H p s i 127#u8 := rfl
  have hsalt125 : modelLeafSalt (block ∘ H) (rowBlk H p s i 4) (stmtBlk H p)
      (rowBlk H p s i 1) (rowBlk H p s i 3) 125#u8 0#u32 = saltBlk H p s i 125#u8 := rfl
  rw [hsalt126, hsalt127, hsalt125] at hbase_step
  obtain ⟨noised, base_rows1, base_coeffs1, d_rows, d_coeffs, h1_pad_rows, h2_pad_rows,
      hnoised_wf, hnoised_free, hnoised_bal, hbase_eq, hd_perm, hcan, hact_zero,
      hattempt_eq, hbefore_eq⟩ :=
    hbase_step hn1 hn2 hn3 m ⟨_, hmat, rfl⟩ _ cnt (by rw [hnoise_salt]; exact hseq)
      hd_ok hh1_ok hh2_ok
  -- Run `commit_c1_f5` via `OpenHash.V2.Prover9.Checked.commit_c1_f5_refines`
  have hbase_c : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs1.val[c.val]'(by rw [base_coeffs1.property]; exact c.isLt)).property]; exact j.isLt)) := by
    intro c j
    rw [(hbase_eq c.val c.isLt j).2]
    exact hnoised_wf.2.2 c.val (Payment.swapDigits j).val c.isLt (Payment.swapDigits j).isLt
  have hd_c : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)) := by
    intro j k
    have hcf : CanonF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) := by
      rw [hd_perm j]
      exact (hcan (Payment.swapDigits j).val (Payment.swapDigits j).isLt).1
    unfold CanonF ProverRefine2.limb at hcf
    fin_cases k
    · simpa using hcf.1
    · simpa using hcf.2.1
    · simpa using hcf.2.2.1
    · simpa using hcf.2.2.2.1
    · simpa using hcf.2.2.2.2
  obtain ⟨c1_tree, hc1_run, hc1_comm⟩ := OpenHash.V2.Prover9.Checked.commit_c1_f5_refines
    (host H) (fast H) alg () (block ∘ H) (V2.Prover9.openJoint H)
    hlib.reserve_eq hlib.truncate_eq hlib.rev32_eq hlib.rev8_eq
    lo hlo base_coeffs1 d_coeffs hbase_c hd_c (rowBlk H p s i 7)
  dsimp only at htrees
  rw [← htrees.1, ← htrees.2.1, ← htrees.2.2] at hattempt_eq hbefore_eq
  refine ⟨⟨c1_tree, base_coeffs1, d_coeffs, pub_bytes, noised, base_rows1, d_rows,
      h1_pad_rows, h2_pad_rows, rowBlk H p s i 7, rowBlk H p s i 8, rowBlk H p s i 9⟩,
    hbefore_eq c1_tree hc1_run, rfl, rfl, rfl, rfl, hnoised_wf, ?_, hbase_eq, hd_perm, hcan, hact_zero, hc1_comm, ?_⟩
  · -- Show `rawRows noised` equals `liveTrace_of_ok`'s output (same free cells + same inactive balance!)
    obtain ⟨u_live, hu_run, hu_wf, hu_eq⟩ := liveTrace_of_ok H p s i ok tr hwf
    obtain ⟨u_ref, hru_run, _, hru_free, _, hru_bal⟩ :=
      apply_hiding_noise_24_full_refines alg () (block ∘ H) (pureDigest32_spec _) _ tr hwf
        _ cnt hseq
    have heq_u : u_live = u_ref := Result.ok_injective (hu_run.symm.trans hru_run)
    subst u_ref
    intro c r
    rw [← hu_eq c r]
    -- Both `noised` and `u_live` agree on all `r < 1023` and both have zero inactive sum on column `c`!
    have hlt1023 : ∀ r' : Fin 1023, rawRows noised c r'.castSucc = rawRows u_live c r'.castSucc := by
      intro r'
      have h1 := hnoised_free c.val r'.val c.isLt r'.isLt
      have h2 := hru_free c.val r'.val c.isLt r'.isLt
      by_cases hf : isFreeCell r'.val c.val = true
      · rw [ite_eq_left hf] at h1 h2
        exact h1.trans h2.symm
      · rw [ite_eq_right hf] at h1 h2
        simp only [rawRows, Fin.val_castSucc, h1, h2]
    cases r using Fin.lastCases with
    | cast r' => exact hlt1023 r'
    | last =>
      have htot (t : Trace24)
          (hbal : (∑ j : Fin 1024, if inactivePhys j then rawRows t c j else 0) = 0) :
          rawRows t c (Fin.last 1023) =
            -(∑ j : Fin 1023, if inactivePhys j.castSucc then rawRows t c j.castSucc else 0) := by
        rw [Fin.sum_univ_castSucc, ite_eq_left (show inactivePhys (Fin.last 1023) = true by decide)] at hbal
        exact eq_neg_of_add_eq_zero_right hbal
      rw [htot noised (hnoised_bal c.val c.isLt), htot u_live (hru_bal c.val c.isLt)]
      simp only [hlt1023]
  · rw [hattempt_eq, hc1_run, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

#print axioms colRowDraw_eq_drawAt
#print axioms colRowDraw_isSome_of_ok
#print axioms beforeHelpers_of_ok
end V2.Coupling.Fifteen.Arith
