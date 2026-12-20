import QuinticArith
import CopyHelperRefine
import TraceNoiseFull
import ErrorSurface
import LazyCoinsAndSetup
import AttemptRefine
import SummaryAndNonVacuity

noncomputable section
namespace V2.ProverRefine3.Referee
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.P15
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000

/-! ## Independent Referee Probes for `docs/v2-128/PROVER-REFINE3.md`

Checks:
1. Check 1 (`QuinticArith`, `CopyHelperRefine`, `add_padding`, `rustActOf`):
   - Confirm the defining polynomial of `F` is `X^5 - X - 6` (not `u^5 - 2`, flagging the
     reporting error in `PROVER-REFINE3.md:9`).
   - Prove that all 133 `Payment.edges` endpoints lie on active rows (`isActiveMask24 = true`),
     so `build_copy_helper_f5w24` outputs `0` on every inactive row (disjoint support from
     `derive_balanced_h_padding`).
   - Instantiate `build_copy_helper_f5w24_computes_rustActOf` explicitly at a concrete
     denominator pole (`chi1 = p_ep` of link 0) and at `chi2 = 0`, against the translated
     `AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24`.
2. Check 2 (A2, A1, A3, A4):
   - A2: bridge `firstBlockDraw O seed k = first8Digest (value (O (traceNoiseKey seed k)))`
     and prove `rustRunningSeq O seed 8250 0` matches `rustRunningTape 8250 16500` on the
     oracle-block tape `fun k => value (O (traceNoiseKey seed k.val))`.
   - A1: exhaustively check `rustOutcomeToWire` on all 11 constructors of
     `AspisV2Prover.verifier.Error`.
   - A3: verify exact elaborated statements of `shared1024_ok`, `shared256_ok`, and
     `lazy_eq_eager_private_coins`.
   - A4: verify `prove_f5w24_attempt_refines_to_commit_helpers` directly targets
     `AspisV2Prover.f5w24_prover.prove_f5w24_attempt` and exposes its exact hypotheses
     (`hpub`, `hn1..hn3`, `hmat`).
3. Check 3 (`AttemptRefine.lean` boundary):
   - Confirm `commit_helpers_padded_helpers_eq_rustActOf` composes standalone
     `build_copy_helper_f5w24` and `add_padding` without unfolding `f5w24_prover.commit_helpers`.
4. Check 4 (Non-vacuity on real P15 withdrawal with non-constant clients):
   - Prove `ownerRealOutputClient` and `onePaymentClient` are genuinely non-constant
     (distinct payment responses yield distinct output `PMF Wire.Result` distributions),
     and confirm `wData` parameters (`amount = 100`, `fee = 37`, `asset = 1`, `transfer = false`).
-/

/-! ### Probe 1: Quintic modulus, disjoint inactive support, and explicit pole instantiation -/

/-- Confirms `V2.Sound.quintic = X^5 - X - 6` and `(AdjoinRoot.root V2.Sound.quintic)^5 = root + 6`
(flagging `PROVER-REFINE3.md:9`'s erroneous `M31[u]/(u^5 - 2)`). -/
theorem referee_quintic_poly_is_x5_sub_x_sub_6 :
    V2.Sound.quintic = Polynomial.X ^ 5 - Polynomial.X - 6 ∧
    (AdjoinRoot.root V2.Sound.quintic) ^ 5 = AdjoinRoot.root V2.Sound.quintic + 6 := by
  refine ⟨rfl, ?_⟩
  have h : Polynomial.aeval (AdjoinRoot.root V2.Sound.quintic) V2.Sound.quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : Polynomial.aeval (AdjoinRoot.root V2.Sound.quintic) V2.Sound.quintic =
      (AdjoinRoot.root V2.Sound.quintic) ^ 5 - AdjoinRoot.root V2.Sound.quintic - 6 := by
    change Polynomial.aeval (AdjoinRoot.root V2.Sound.quintic) (Polynomial.X ^ 5 - Polynomial.X - 6) = _
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
  rw [e] at h
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

/-- Every source and destination row across all 133 `Payment.edges` satisfies
`isActiveMask24 = true`. -/
theorem referee_all_copy_edge_rows_active :
    Payment.edges.all (fun e => isActiveMask24 e.src.r && isActiveMask24 e.dst.r) = true := by
  unfold isActiveMask24 ACTIVE_ROW_MASKS_24 Payment.edges
  decide

/-- Consequently, `build_copy_helper_f5w24` in `AspisV2Prover/Funs.lean` (`4dced9af`) outputs `0`
on every inactive row (`isActiveMask24 r = false`), so its support is disjoint from
`derive_balanced_h_padding`. -/
theorem referee_copy_helper_inactive_rows_zero
    (hiter : ArrayIntoIterSpec CopyLink24 133#usize)
    (s : Payment.Statement) (a : Payment.BaseTrace)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize) (htr : TraceStateRefines trace_state a)
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lambda chi : Quintic) (hlam : CanonF lambda) (hchi : CanonF chi) :
    ∃ helper : Array Quintic 1024#usize,
      AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
        trace_state append_index (rustVariantOf s) lambda chi = Result.ok helper ∧
      ∀ r : ℕ, (hr : r < 1024) → isActiveMask24 r = false →
        absF (helper.val[r]'(by rw [helper.property]; exact hr)) = 0 := by
  obtain ⟨helper, heq, hspec⟩ :=
    build_copy_helper_f5w24_refines hiter s a trace_state htr append_index happ lambda chi hlam hchi
  refine ⟨helper, heq, fun r hr hinact => ?_⟩
  rw [(hspec r hr).2]
  unfold rustHelperRow
  have hno_src : ∀ i : Link, (Payment.Edge.src (Payment.edge i)).r ≠ r := by
    intro i hreq
    have hm := List.all_eq_true.mp referee_all_copy_edge_rows_active (Payment.edge i) (List.getElem_mem _)
    have hact := (Bool.and_eq_true_iff.mp hm).1
    rw [hreq, hinact] at hact
    cases hact
  have hno_dst : ∀ i : Link, (Payment.Edge.dst (Payment.edge i)).r ≠ r := by
    intro i hreq
    have hm := List.all_eq_true.mp referee_all_copy_edge_rows_active (Payment.edge i) (List.getElem_mem _)
    have hact := (Bool.and_eq_true_iff.mp hm).2
    rw [hreq, hinact] at hact
    cases hact
  simp [hno_src, hno_dst]

/-- Direct pole instantiation against translated `build_copy_helper_f5w24`: setting `chi1` to
the exact link-0 source endpoint evaluation (forcing `pd = 0`) and `chi2 = Quintic.ZERO`
(forcing `chi2 = 0`), `build_copy_helper_f5w24` returns `Ok` and matches `rustActOf` on all
414 active entries. -/
theorem referee_copy_helper_pole_concrete_skip
    (hiter : ArrayIntoIterSpec CopyLink24 133#usize)
    (s : Payment.Statement) (t : IOP.Witness M) (x : V2.ZK.V M 8250)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (htr : TraceStateRefines trace_state (Payment.base (realTrace t x 0)))
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lam1 chi1 lam2 : Quintic)
    (hlam1 : CanonF lam1) (hchi1 : CanonF chi1) (hlam2 : CanonF lam2)
    (_hpole : absF chi1 = (Payment.pattern (Payment.base (realTrace t x 0)) ⟨0, by decide⟩
      (Payment.edge ⟨0, by decide⟩).src).eval (absF lam1)) :
    ∃ h1 h2 : Array Quintic 1024#usize,
      AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
        trace_state append_index (rustVariantOf s) lam1 chi1 = Result.ok h1 ∧
      AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
        trace_state append_index (rustVariantOf s) lam2 Quintic.ZERO = Result.ok h2 ∧
      (∀ k : Fin 414,
        let z : IOP.Challenges F := ((absF lam1, absF chi1), (absF lam2, 0))
        if h : k.val < 207 then
          let r := Payment.readRow (rustActiveRow ⟨k.val, h⟩)
          absF (h1.val[r]'(by rw [h1.property]; exact (Payment.number _).isLt)) = rustActOf s t x z k
        else
          let r := Payment.readRow (rustActiveRow ⟨k.val - 207, by omega⟩)
          absF (h2.val[r]'(by rw [h2.property]; exact (Payment.number _).isLt)) = rustActOf s t x z k) := by
  obtain ⟨h1, h2, eh1, eh2, _, hact⟩ :=
    build_copy_helper_f5w24_computes_rustActOf hiter s t x trace_state htr append_index happ
      lam1 chi1 lam2 Quintic.ZERO hlam1 hchi1 hlam2 quintic_zero_canon
  refine ⟨h1, h2, eh1, eh2, fun k => ?_⟩
  have hk := hact k
  simpa only [quintic_zero_abs] using hk

/-! ### Probe 2: A2 bridge between `rustRunningSeq` (Part A) and `rustRunningTape` (Part B) -/

private theorem referee_limbs32_val (b : Block) (j : Fin 8) :
    ((V2.ZK.Hybrid.Lazy.PrivateDraws.limbs32 (V2.ProverRefine2.value b)) j).val =
      Payload.word (bytes b.val) (4 * j.val) := by
  have h : (V2.ProverRefine2.value b).val =
      ∑ i : Fin 8, (Payload.word (bytes b.val) (4 * i.val)) * (2 ^ 32) ^ i.val := by
    have hv : (V2.ProverRefine2.value b).val =
        ∑ i : Fin 32, ((bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
      simp only [V2.ProverRefine2.value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
    rw [hv]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Payload.word, add_zero]
    ring
  have hlt (i : Fin 8) : Payload.word (bytes b.val) (4 * i.val) < 2 ^ 32 := by
    unfold Payload.word
    have h0 := UInt8.toNat_lt ((bytes b.val)[4 * i.val]?.getD 0)
    have h1 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 1]?.getD 0)
    have h2 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 2]?.getD 0)
    have h3 := UInt8.toNat_lt ((bytes b.val)[4 * i.val + 3]?.getD 0)
    omega
  let v : Fin 8 → Fin (2 ^ 32) := fun i => ⟨Payload.word (bytes b.val) (4 * i.val), hlt i⟩
  have heq : (finFunctionFinEquiv (m := 2 ^ 32) (n := 8) v : V2.Sound.RO.Digest) =
      V2.ProverRefine2.value b := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    exact h.symm
  have hsymm : V2.ZK.Hybrid.Lazy.PrivateDraws.limbs32 (V2.ProverRefine2.value b) = v := by
    unfold V2.ZK.Hybrid.Lazy.PrivateDraws.limbs32
    rw [← heq]
    exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)) v
  rw [hsymm]

/-- Bridges Part A's `firstBlockDraw` directly to Part B's `first8Digest`. -/
theorem referee_firstBlockDraw_eq_first8Digest (O : Bytes → Block) (seed : Block) (k : ℕ) :
    firstBlockDraw O seed k = first8Digest (V2.ProverRefine2.value (O (traceNoiseKey seed k))) := by
  unfold firstBlockDraw first8Digest blockLowWords
  congr 1
  funext j
  apply Fin.ext
  exact (congrArg (· % 2 ^ 31) (referee_limbs32_val (O (traceNoiseKey seed k)) j)).symm

private theorem referee_rustRunningTape_eq_seq_gen (O : Bytes → Block) (seed : Block) (dflt : M) :
    ∀ (n L cnt : ℕ) (hL : 2 * n ≤ L) (B : Fin L → RDigest),
      (∀ i : Fin L, first8Digest (B i) = firstBlockDraw O seed (cnt + i.val)) →
      rustRunningTape n L hL B =
        (rustRunningSeq O seed n cnt).map (fun p j => p.1[j.val]?.getD dflt) := by
  intro n
  induction n with
  | zero =>
    intro L cnt hL B _
    simp only [rustRunningTape, rustRunningSeq, Option.map_some]
    congr 1; funext j; exact Fin.elim0 j
  | succ n ih =>
    intro L cnt hL B hB
    have hd0 : first8Digest (B ⟨0, by omega⟩) = firstBlockDraw O seed cnt := by
      simpa only [Nat.add_zero] using hB ⟨0, by omega⟩
    have hd1 : first8Digest (B ⟨1, by omega⟩) = firstBlockDraw O seed (cnt + 1) :=
      hB ⟨1, by omega⟩
    have hcons (m : M) (ms : List M) :
        Fin.cons (α := fun _ => M) m (fun j : Fin n => ms[j.val]?.getD dflt) =
          (fun j : Fin (n + 1) => (m :: ms)[j.val]?.getD dflt) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => rfl
    have hopt_map (m : M) (opt : Option (List M × ℕ)) :
        (Option.map (Fin.cons (α := fun _ => M) m)
          (opt.map (fun (p : List M × ℕ) (j : Fin n) => p.1[j.val]?.getD dflt))) =
          (match opt with
           | none => none
           | some (ms, cnt_end) => some (m :: ms, cnt_end)).map
            (fun (p : List M × ℕ) (j : Fin (n + 1)) => p.1[j.val]?.getD dflt) := by
      cases opt with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        exact congrArg some (hcons m p.1)
    have hstep_tape :
        rustRunningTape (n + 1) L hL B =
          match first8Digest (B ⟨0, by omega⟩) with
          | some m =>
              Option.map (Fin.cons (α := fun _ => M) m)
                (rustRunningTape n (L - 1) (by omega) (fun i => B ⟨i.val + 1, by omega⟩))
          | none =>
              match first8Digest (B ⟨1, by omega⟩) with
              | some m =>
                  Option.map (Fin.cons (α := fun _ => M) m)
                    (rustRunningTape n (L - 2) (by omega) (fun i => B ⟨i.val + 2, by omega⟩))
              | none => none := rfl
    have hstep_seq :
        rustRunningSeq O seed (n + 1) cnt =
          match firstBlockDraw O seed cnt with
          | some m =>
              match rustRunningSeq O seed n (cnt + 1) with
              | none => none
              | some (ms, cnt_end) => some (m :: ms, cnt_end)
          | none =>
              match firstBlockDraw O seed (cnt + 1) with
              | some m =>
                  match rustRunningSeq O seed n (cnt + 2) with
                  | none => none
                  | some (ms, cnt_end) => some (m :: ms, cnt_end)
              | none => none := by
      rw [rustRunningSeq, rustRunningStep]
      cases firstBlockDraw O seed cnt with
      | some m => rfl
      | none =>
        cases firstBlockDraw O seed (cnt + 1) with
        | some m => rfl
        | none => rfl
    rw [hstep_tape, hstep_seq, hd0, hd1]
    cases firstBlockDraw O seed cnt with
    | some m =>
      have hB1 : ∀ i : Fin (L - 1),
          first8Digest (B ⟨i.val + 1, by omega⟩) = firstBlockDraw O seed ((cnt + 1) + i.val) := by
        intro i
        have h := hB ⟨i.val + 1, by omega⟩
        rw [show cnt + (i.val + 1) = (cnt + 1) + i.val by omega] at h
        exact h
      rw [ih (L - 1) (cnt + 1) (by omega) (fun i => B ⟨i.val + 1, by omega⟩) hB1]
      exact hopt_map m (rustRunningSeq O seed n (cnt + 1))
    | none =>
      cases firstBlockDraw O seed (cnt + 1) with
      | none => rfl
      | some m =>
        have hB2 : ∀ i : Fin (L - 2),
            first8Digest (B ⟨i.val + 2, by omega⟩) = firstBlockDraw O seed ((cnt + 2) + i.val) := by
          intro i
          have h := hB ⟨i.val + 2, by omega⟩
          rw [show cnt + (i.val + 2) = (cnt + 2) + i.val by omega] at h
          exact h
        rw [ih (L - 2) (cnt + 2) (by omega) (fun i => B ⟨i.val + 2, by omega⟩) hB2]
        exact hopt_map m (rustRunningSeq O seed n (cnt + 2))

/-- Bridges Part A's `rustRunningSeq O seed 8250 0` directly to Part B's
`rustRunningTape 8250 16500` on the oracle block tape `fun k => value (O (traceNoiseKey seed k.val))`. -/
theorem referee_rustRunningSeq_eq_rustRunningTape (O : Bytes → Block) (seed : Block) :
    rustRunningTape 8250 16500 (by omega)
      (fun i => V2.ProverRefine2.value (O (traceNoiseKey seed i.val))) =
      (rustRunningSeq O seed 8250 0).map (fun p j => p.1[j.val]?.getD 0) :=
  referee_rustRunningTape_eq_seq_gen O seed 0 8250 16500 0 (by omega)
    (fun i => V2.ProverRefine2.value (O (traceNoiseKey seed i.val)))
    (fun i => by rw [Nat.zero_add]; exact (referee_firstBlockDraw_eq_first8Digest O seed i.val).symm)

/-! ### Probe 3: Exhaustive 11-constructor check on `AspisV2Prover.verifier.Error` -/

/-- Exhaustively verifies the mapping of all 11 constructors of `AspisV2Prover.verifier.Error`
under `rustOutcomeToWire`. -/
theorem referee_error_surface_11_constructors :
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Parse) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Semantic) = some Wire.Result.failedSeed ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Transcript) = some Wire.Result.failedScan ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Relation) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Merkle) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Query) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Checkpoint) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Allocation) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Rejected) = none ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.AttemptsExhausted) = some Wire.Result.exhausted ∧
    rustOutcomeToWire (core.result.Result.Err verifier.Error.Entropy) = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Probe 4: Non-vacuity and genuine non-constancy of `ownerRealOutputClient` and `onePaymentClient` -/

/-- Interpreter feeding a fixed `Wire.Result` to every payment request (and `0` to every RO query)
to test whether a `Client` actually depends on the returned `Wire.Result`. -/
private def evalConstClient {I V : Type} : {n r : ℕ} → Client I V n r → Wire.Result → PMF V
  | _, _, .done v, _ => v
  | _, _, .ask _ k, res => evalConstClient (k 0) res
  | _, _, .pay _ k, res => evalConstClient (k res) res

private theorem evalConst_realOutputRepeatClient_succ (k : ℕ) (init res : Wire.Result) :
    evalConstClient (realOutputRepeatClient (k + 1) init) res = PMF.pure res := by
  induction k generalizing init with
  | zero => rfl
  | succ k ih => exact ih res

private theorem evalConst_realOutputRepeatClient (n : ℕ) (hn : 0 < n) (init res : Wire.Result) :
    evalConstClient (realOutputRepeatClient n init) res = PMF.pure res := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k => exact evalConst_realOutputRepeatClient_succ k init res

/-- Proves that `ownerRealOutputClient` is genuinely non-constant (unlike Pass 2's
`repeatPayClient`, which always output `PMF.pure true`), AND `onePaymentClient` is genuinely
non-constant and issues 1 external RO query, while `wData` is a non-degenerate withdrawal
(`amount = 100`, `fee = 37`, `asset = 1`, `transfer = false`). -/
theorem referee_nonvacuity_clients_nonconstant (e : Fin Sound.RO.orderF ≃ F) :
    evalConstClient ownerRealOutputClient Wire.Result.exhausted ≠
      evalConstClient ownerRealOutputClient Wire.Result.failedSeed ∧
    evalConstClient onePaymentClient Wire.Result.exhausted ≠
      evalConstClient onePaymentClient Wire.Result.failedSeed ∧
    wData.transfer = false ∧ wData.amount = 100 ∧ wData.fee = 37 ∧ wData.asset = 1 ∧
    V2.ZK.Close (real e wFamily (wRustWitness e) onePaymentClient)
      (interact e wFamily onePaymentClient start) (campaignBound 1 1 0 0) ∧
    V2.ZK.Close (real e wFamily (wRustWitness e) ownerRealOutputClient)
      (interact e wFamily ownerRealOutputClient start) (dy 130) := by
  have hpos : (0 : ℕ) < 2 ^ 20 := by positivity
  have h1 : evalConstClient ownerRealOutputClient Wire.Result.exhausted = PMF.pure Wire.Result.exhausted :=
    evalConst_realOutputRepeatClient (2 ^ 20) hpos Wire.Result.exhausted Wire.Result.exhausted
  have h2 : evalConstClient ownerRealOutputClient Wire.Result.failedSeed = PMF.pure Wire.Result.failedSeed :=
    evalConst_realOutputRepeatClient (2 ^ 20) hpos Wire.Result.exhausted Wire.Result.failedSeed
  have hne1 : evalConstClient ownerRealOutputClient Wire.Result.exhausted ≠
      evalConstClient ownerRealOutputClient Wire.Result.failedSeed := by
    rw [h1, h2]
    intro heq
    have hpt := congrArg (fun p => p Wire.Result.exhausted) heq
    simp [PMF.pure_apply] at hpt
  have hne2 : evalConstClient onePaymentClient Wire.Result.exhausted ≠
      evalConstClient onePaymentClient Wire.Result.failedSeed := by
    intro heq
    have hpt := congrArg (fun p => p Wire.Result.exhausted) heq
    simp [evalConstClient, onePaymentClient, PMF.pure_apply] at hpt
  exact ⟨hne1, hne2, rfl, rfl, rfl, rfl,
    nonvacuous_onePayment_rustSkipOnPole e,
    nonvacuous_ownerPrivacy130_realOutput e⟩

/-! ### Probe 5: Exact type verification against `AspisV2Prover/Funs.lean` & `#print axioms` -/

#check @V2.ProverRefine3.build_copy_helper_f5w24_computes_rustActOf
#check @V2.ProverRefine3.add_padding_refines
#check @V2.ProverRefine3.apply_hiding_noise_24_full_refines
#check @V2.ProverRefine3.apply_hiding_noise_24_eq_freeMap
#check @V2.ProverRefine3.rustRunning2Block_pmf_eq_modelPairs
#check @V2.ProverRefine3.lazy_eq_eager_private_coins
#check @V2.ProverRefine3.shared1024_ok
#check @V2.ProverRefine3.shared256_ok
#check @V2.ProverRefine3.prove_f5w24_with_ranks_never_rejected_or_entropy
#check @V2.ProverRefine3.error_surface_total_on_model_outcomes
#check @V2.ProverRefine3.reserve_and_build_fresh_store_ok
#check @V2.ProverRefine3.prove_f5w24_attempt_refines_to_commit_helpers
#check @V2.ProverRefine3.commit_helpers_padded_helpers_eq_rustActOf
#check @V2.ProverRefine3.prover_refine3_integrated_soundness_bridge

#print axioms referee_quintic_poly_is_x5_sub_x_sub_6
#print axioms referee_all_copy_edge_rows_active
#print axioms referee_copy_helper_inactive_rows_zero
#print axioms referee_copy_helper_pole_concrete_skip
#print axioms referee_firstBlockDraw_eq_first8Digest
#print axioms referee_rustRunningSeq_eq_rustRunningTape
#print axioms referee_error_surface_11_constructors
#print axioms referee_nonvacuity_clients_nonconstant

end V2.ProverRefine3.Referee
