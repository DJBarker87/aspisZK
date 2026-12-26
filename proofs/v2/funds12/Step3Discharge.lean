import funds12.ComposedSoundness
import funds11.NonVacuity
import compose5.Withdrawal

/-!
# Witness-Only Discharge of `TwoSliceAgreement` / `OtherCalls` on `COMPOSE5`/`COMPOSE6` and Non-Degenerate Adaptive Variable-Payment Non-Vacuity (`V2-PIN-6`)

Isolated witness-only file (NEVER imported by `funds12/ComposedSoundness.lean` or
`funds12/Isolation.lean`, enforcing the owner's 16 December 2026 isolation rule):

1. **`signedInvocationOn` & `invokedOn_eq_signed`**: exposes the concrete executed verifier
   CPI `(keyAt s 9, forwarded s h)` on the real `V2-PIN-6` ELF-digest capture (`48502802`,
   `72256713`) and proves `∀ c, InvokedOn (keyAt s 9) (forwarded s h) (withdrawal (keys s)) c →
   c = signedCall` unconditionally from `invokedOn_unique` (derived directly from
   `AspisV2/Funs.lean` `6449e344`).
2. **`jointWithdrawal_no_twoSlice`**: upgrades `V2.Compose.Step3.Capture.jointWithdrawal`
   so that `AcceptedW24On`, BOTH `PhysicalRuntimeOn`'s replay obligation AND
   `VisibleRuntimeOn`'s replay obligation, `authorisedOn`, `F.authorised a (withdrawal k) 0`,
   and the 23 Dec adopted `Asq2VerifierCpiRow24` hold **unconditionally without
   `TwoSliceAgreement k`, `OtherCalls k`, or `Agreement k`**.
3. **`nonvacuity_v2_theoremA5_pin5_funds12`**: non-degenerate 3-event native SOL witness
   (`AS2D` deposit `+1,000,000,000` lamports -> `AS2C` checkpoint -> `ASQ2` payout of
   `250,000,000` nonzero lamports + `37,000,000` fee, `Spent p s3 (ident q)`, concrete
   replayed-instruction `W.ixWd` rejection and universal duplicate-nullifier rejection,
   tightened `AuthenticatedHistoryW24`, unconditional `Poseidon2OptionB3Bound` via
   `poseidon2OptionB3Bound_of_nonempty_trace` with ZERO `hP2` and ZERO `TwoSliceAgreement`),
   directly invoking `V2.Funds12.v2_theoremA5_pin5`.
4. **`nonvacuity_v2_theoremB6_pin5_adaptive_variable`**: non-degenerate 3-event native SOL +
   adaptive variable-payment witness whose constructed `F.build = adaptiveBuild ...` varies
   payment kind (`transfer`), withdrawn `amount`, `fee`, and `recipient` non-constantly with
   the public challenge `publish F.schedule x`, executes the real 3-event deposit/checkpoint/
   nonzero-payout history with `Spent` occupancy and concrete `W.ixWd` + universal replay
   rejection, discharges `Poseidon2OptionB3Bound` unconditionally with ZERO `hP2`/`hP2B3`,
   and directly invokes `V2.Funds12.v2_theoremB6_pin5` and `V2.Funds12.v2_theoremB6_pin5_level`
   WITHOUT `E.SerialReduction`, WITHOUT `E.Reduction`, WITHOUT `TwoSliceAgreement`, and
   WITHOUT `CheckpointLanesRootMatch24` as a premise.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace V2.Funds12.Step3Discharge

open Aeneas Aeneas.Std
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds5 V2.Funds5P V2.Funds5P.Pin5VerifierCpi V2.Funds10 V2.Funds10.Sample
open V2.Compose V2.Compose.Step3 V2.Compose.Step3.Capture V2.Compose.Step3.Linked.Withdrawal
open V2.Funds11 V2.Funds11.NonVacuity V2.Funds12 V2.Campaign V2Model V2Model.Bridge V2.SimSound3 V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Redirect2 V2.Cost2
open V2.Refine V2.Refine.Fwd8 V2.Refine.Rev V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.IOP
open V2.Sound.RO.Exchange.Strict.Run

/-! ## 1. Unconditional Discharge of `TwoSliceAgreement` / `OtherCalls` (`48502802` / `72256713`) -/

section Compose6Discharge

open AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types

variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "v" => readonlyInfo s h

/-- Concrete executed-CPI invocation witness on the `V2-PIN-6` Step-3 withdrawal capture,
retaining the actual `(keyAt s 9, forwarded s h)` passed by Pool to the verifier adapter. -/
theorem signedInvocationOn {clk} (x : VerifierInputs s h clk)
    (run : adapter s h) (acceptedProof : signedCall.actual) :
    InvokedOn (keyAt s 9) (forwarded s h) (withdrawal (keys s)) signedCall := by
  refine ⟨responseVec, run, deref _, ?_⟩
  obtain ⟨r0, b0, t0, d0⟩ := x.proof
  obtain ⟨r2, b2, t2, d2⟩ := x.lane
  have key : solana_pubkey.Pubkey.new_from_array program = .ok (pk s program) := mk s _
  have len : (forwarded s h).len = 7#usize := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change (seven s h).to_slice.val.length = _
    rw [Array.val_to_slice, Array.property]
  refine ⟨len, v 10, v 0, v 1, v 2, v 7, v 8, v 17, req, program, pk s program, clk, Capture.domain,
    r0, r2, b0, b2, data2.to_slice, staged.to_slice, fixturePub, 1#u64, payBytes.to_slice, payBytes,
    848#usize, 65372#usize, fixtureSlices.live_tree_bytes, candidate.to_slice, fixtureProof,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, x.decoded, ?_, ?_, x.pool, equal32 _, key, x.auth,
    x.checkpoint, t0, t2, d2, d0, x.build, ?_, array316 _, live848, tree, first848,
    V2.Refine.proof_size, ?_, ?_, encoded x.hash, ?_⟩
  · rw [← profile_eq]; exact equal32 _
  · rw [← release_eq]; exact equal32 _
  · unfold PAYMENT_STATEMENT_24_BYTES
    rw [plus 113#usize 316#usize 429#usize rfl]
    exact suffix316
  · rw [plus 848#usize 65372#usize 66220#usize rfl]
    exact suffix65372
  · rw [payment_input, after_input]
    exact acceptedProof
  · rw [payment_input, after_input]; rfl

/-- Unconditional uniqueness on the concrete executed CPI `(keyAt s 9, forwarded s h)`:
every `InvokedOn` call equals `signedCall` verbatim (including both `live_tree_bytes` and
`proof`) WITHOUT `TwoSliceAgreement`, `OtherCalls`, or `Agreement`. -/
theorem invokedOn_eq_signed {clk} (x : VerifierInputs s h clk)
    (run : adapter s h) (acceptedProof : signedCall.actual)
    {c : Call} (hc : InvokedOn (keyAt s 9) (forwarded s h) (withdrawal (keys s)) c) :
    c = signedCall :=
  invokedOn_unique hc (signedInvocationOn s h x run acceptedProof)

/-- Direct construction of `AcceptedW24On (pk s program) (withdrawal (keys s)) (keyAt s 9)
(forwarded s h)` on the real `V2-PIN-6` Step-3 withdrawal capture (`48502802` / `72256713`). -/
private theorem acceptedOn_step3 {rb clk rent}
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h) :
    AcceptedW24On (pk s program) (withdrawal (keys s)) (keyAt s 9) (forwarded s h) := by
  have tag := tagged s h o.cpi
  have pp := parts s h o.spl.copies
  rw [← lay] at tag
  have mm := Result.ok_injective (x.masterAt.symm.trans (position s h 0 _ rfl))
  have marker := x.markerAt
  rw [lay] at marker
  have mk4 := Result.ok_injective (marker.symm.trans (position s h 4 _ rfl))
  have tr := transfers s h sdk.pubkeyEq o.spl
  rw [← mm] at tr
  have start : x.layout.token_start = 11#usize := by rw [lay]; rfl
  rw [← start] at pp
  have l := lengthAt s h sdk.borrowCarried 2 o.lane
  have p := lengthAt s h sdk.borrowCarried 3 o.page
  have size {n : Usize} (b : Array U8 n) : b.to_slice.len = n := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change b.to_slice.val.length = _
    rw [Array.val_to_slice, Array.property]
  rw [show Capture.contents 2 = data2.to_slice from rfl, size] at l
  rw [show Capture.contents 3 = data3.to_slice from rfl, size] at p
  have pick : AspisV2Pool.pair_forest_w24.terminal_page_write_24 x.layout.page (info s h 2).key
      x.lane.tree.root next_root 2#u64 =
      .ok (.Ok (3#usize, appendRoot, AspisV2Pool.error.PoolV1ProgramError.InvalidAccountType)) := by
    rw [show x.layout.page = .SamePage (pageHeader s) from by rw [lay]; rfl]
    exact select_append _ _ _ rfl root_encoding
  have hMarkLen : AspisV2Pool.pair_forest_w24.created_or_account_data_len_24 x.len x.mark =
      .ok (.Ok 48#usize) := by
    rw [len]; rfl
  have calls := write_calls (layout := x.layout)
    (position s h 2 _ rfl) (position s h 3 _ rfl) x.markerAt pick l p
    hMarkLen o.lw o.rw1 o.rw2 (by rw [mk4]; exact o.mw)
  have hSettle := settlement pp tr.1 tr.2
  have hTerminal := handler x sdk.pubkeyEq tag hSettle calls o.publish
  have hTop := dispatch clock hTerminal
  have hEntry := withdrawal_entry o.height o.clear instruction_prefix.1 hTop
  have hVerAt : Slice.index_usize (inputs s h) x.layout.verifier_index = .ok (info s h 9) := by
    rw [lay]; exact position s h 9 _ rfl
  have hFwd : Forwarded (inputs s h) x.layout (forwarded s h) := by
    rw [lay]; exact projection s h
  have hSetRet : AspisV2.set_return_data_v1 (alloc.vec.Vec.deref responseVec) = .ok () := by
    rw [responseVec, deref]; exact o.verifier
  refine ⟨inputs s h, instruction, 429#usize, _, _, _, _, x.m, x.layout, info s h 9,
    responseVec, _, _, _, _,
    hEntry, V2.Funds2.MarkerUniqueness24.terminal_request_24_bytes_eq,
    prefix429, x.decoded, x.inputs, x.serial,
    serial_encoding, x.masterAt, by rw [x.masterKey]; rfl, tag.cpi,
    hVerAt, rfl, hFwd, run, hSetRet,
    pin5_process_w24_sound _ _ _ _ run, deref _,
    by change AspisV2Pool.pair_forest_w24.verify_return_data_w24 x.req (keys s).master x.lane
         Sample.response.to_slice = _; rw [← x.masterKey]; exact x.verified,
    x.wd, ⟨_, _, _, x.planned⟩, hSettle⟩

private theorem trial_out_sublist {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)
    (full z : Trace) (k : V2.Funds10.Sample.Keys) (s t : V2.Funds5P.State) (b : Sample R 1 Qpriv) :
    ((Capture.trial E full z k s t).out b).1.Sublist ((Capture.trial E full z k s t).trace b) :=
  List.take_sublist _ _

/-- **Closed Pool-side joint withdrawal witness on `V2-PIN-6` (`48502802` / `72256713`) WITHOUT
`TwoSliceAgreement` / `OtherCalls` / `Agreement`**:
reproduces every conclusion of `COMPOSE5`/`COMPOSE6`'s `jointWithdrawal` while unconditionally
discharging `AcceptedW24On`, the `PhysicalRuntimeOn` and `VisibleRuntimeOn` replay obligations,
`authorisedOn`, `F.authorised a (withdrawal k) 0`, and the 23 Dec adopted `Asq2VerifierCpiRow24`
directly from `invokedOn_unique` and `step3_asq2_verifier_cpi` (no `OtherCalls k`,
no `TwoSliceAgreement k`, no `Agreement k`). -/
theorem jointWithdrawal_no_twoSlice {H rb clk rent}
    (spec : SHA (extendLog H)) (alloc : VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (env : Environment s h) (token : TokenCalls s h)
    (page : PageCalls s h) (carrierHash : CarrierHash) (seedHash : SeedHash)
    {seed} (creation : Creation s h rent seed)
    (calls : VerifierCalls s h (verifierClock clk))
    (remaining : Capture.Remaining s h clk) :
    ∃ t full r w,
      let k := keys s
      let F := trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace k (initial s) t
      let cpi : CpiMap R 1 Qpriv := fun _ _ => (keyAt s 9, forwarded s h)
      let a : Sample R 1 Qpriv := (r, fun _ => V2.Compose.Step3.key, w)
      a ∈ F.law.support ∧ F.trace a = full ∧ (F.out a).1 = frozenTrace ∧
      F.run a = ⟨initial s, t, [.spend (withdrawal k)]⟩ ∧ Matches k ∧
      HistoryW24 F.pool.pid F.pool.sys F.pool.vault F.pool.cb F.pool.cl
        (F.run a).initial (F.run a).final (F.run a).events ∧
      cash F.pool.vault (F.run a).initial = 970000 ∧
      cash F.pool.vault (F.run a).final = 683000 ∧
      F.matchesCall a signedCall 0 ∧ signedCall.actual ∧ signedCall.recorded frozenTrace ∧
      (F.offer a 0).pay.nullifier = (publish F.schedule a.2.1).serial F.target ∧
      InvokedOn (keyAt s 9) (forwarded s h) (withdrawal k) signedCall ∧
      (∀ c, InvokedOn (keyAt s 9) (forwarded s h) (withdrawal k) c → c = signedCall) ∧
      AcceptedW24On F.pool.pid (withdrawal k) (keyAt s 9) (forwarded s h) ∧
      (∀ s' q, q ∈ F.spends s' → ∀ c, InvokedOn (cpi s' q).1 (cpi s' q).2 q c → c.actual →
        ∃ i, F.matchesCall s' c i ∧ c.logged (F.out s').1) ∧
      (∀ s' q, q ∈ F.spends s' → ∀ c, InvokedOn (cpi s' q).1 (cpi s' q).2 q c → c.actual →
        ∃ i, F.matchesCall s' c i ∧ c.logged (F.trace s')) ∧
      authorisedOn F cpi a (withdrawal k) 0 ∧
      F.authorised a (withdrawal k) 0 ∧
      adapter s h ∧ AcceptedW24 (pk s program) (withdrawal k) ∧
      cash F.pool.vault (physical s (middle s)) = 720000 ∧
      Asq2VerifierCpiRow24 (inputs s h) (layout s) request.to_slice response.to_slice := by
  have hpending : Pending s h clk rent :=
    ⟨remaining.codecs, pageData s h sdk.pubkeyEq page, carrierBytes carrierHash,
      remaining.registry,
      custody s h sdk env token rent, prepare s h sdk env creation (markerData s h env.ops seedHash),
      remaining.live⟩
  have hcpi := verifierInputs s h sdk.pubkeyEq env.ops calls remaining.verifier
  have hdisp := adapter_run s h sdk.pubkeyEq hcpi (acceptedCall spec alloc).1
  have hAccOn : AcceptedW24On (pk s program) (withdrawal (keys s)) (keyAt s 9) (forwarded s h) :=
    acceptedOn_step3 s h sdk clock (checkedInputs s h sdk env hpending hcpi.hash) rfl rfl hdisp env.ops
  obtain ⟨t, full, r, w, hSupp, hTr, hOut, hRun, hMatch, hHist, hBefore, hAfter,
    hMatchCall, hAct, hRec, hSer, _, _, _, _, hAdapt, hAcc, hMid⟩ :=
    jointWithdrawal E s h spec alloc sdk clock env token page carrierHash seedHash
      creation calls remaining
  let k := keys s
  let F := trial (placed (cb := cb) (cl := cl) E s rb) full frozenTrace k (initial s) t
  let cpi : CpiMap R 1 Qpriv := fun _ _ => (keyAt s 9, forwarded s h)
  let a : Sample R 1 Qpriv := (r, fun _ => V2.Compose.Step3.key, w)
  have hInvOn : InvokedOn (keyAt s 9) (forwarded s h) (withdrawal k) signedCall :=
    signedInvocationOn s h hcpi hdisp hAct
  have hUniq : ∀ c, InvokedOn (keyAt s 9) (forwarded s h) (withdrawal k) c → c = signedCall :=
    fun _ hc => invokedOn_unique hc hInvOn
  -- `signedCall.logged frozenTrace` via `Capture.acceptance` (instant, zero `whnf`).
  obtain ⟨_, _, hSeen⟩ := Capture.acceptance spec alloc (agrees H) Capture.clean (accepted alloc)
  have hSub : ∀ b : Sample R 1 Qpriv, (F.out b).1.Sublist (F.trace b) :=
    trial_out_sublist (placed (cb := cb) (cl := cl) E s rb) full frozenTrace k (initial s) t
  have hSubA : frozenTrace.Sublist (F.trace a) := hOut ▸ hSub a
  have hConsFrozen : ∀ k₀ d₁ d₂, (k₀, d₁) ∈ frozenTrace → (k₀, d₂) ∈ frozenTrace → d₁ = d₂ :=
    fun _ _ _ h1 h2 => byteRun_consistent _ _ _ (hSubA.subset h1) (hSubA.subset h2)
  have hLogFrozen : signedCall.logged frozenTrace := by
    refine ⟨extendLog H, spec, fun p hp => ?_⟩
    have hmem : (keyBytes p, value (extendLog H (keyBytes p))) ∈ frozenTrace := hSeen _ hp
    have same : frozenTrace.lookup (keyBytes p) = some (value (extendLog H (keyBytes p))) :=
      lookup_eq_some_of_mem_consistent (fun h1 h2 => hConsFrozen _ _ _ h1 h2) hmem
    have back : fromDigest (value (extendLog H (keyBytes p))) = extendLog H (keyBytes p) :=
      value_inj (fromDigest_value _)
    rw [recordedHandler, same, show syscall p = Aeneas.Std.Result.ok (extendLog H (keyBytes p)) from spec p]
    simp only [back]
  -- For EVERY sample `s'` with `q ∈ F.spends s'`, `(F.out s').1 = frozenTrace` and `q = withdrawal k`:
  have hReplayVis : ∀ s' q, q ∈ F.spends s' →
      ∀ c, InvokedOn (cpi s' q).1 (cpi s' q).2 q c → c.actual →
      ∃ i, F.matchesCall s' c i ∧ c.logged (F.out s').1 := by
    intro s' q hq c hc _
    have hCond : (F.out s').1 = frozenTrace ∧ q = withdrawal k := by
      change q ∈ logOf (if (F.out s').1 = frozenTrace then
        (⟨initial s, t, [.spend (withdrawal k)]⟩ : Execution) else ⟨initial s, initial s, []⟩).events at hq
      split at hq
      · exact ⟨by assumption, List.mem_singleton.mp hq⟩
      · exact False.elim (List.not_mem_nil hq)
    obtain ⟨hOutEq, rfl⟩ := hCond
    have hEqSigned : c = signedCall := hUniq c hc
    subst hEqSigned
    refine ⟨0, ⟨fixture_commonCaller, fixtureProof_bytes, fixture_payment_validate⟩, ?_⟩
    rw [hOutEq]
    exact hLogFrozen
  have hReplayFull : ∀ s' q, q ∈ F.spends s' →
      ∀ c, InvokedOn (cpi s' q).1 (cpi s' q).2 q c → c.actual →
      ∃ i, F.matchesCall s' c i ∧ c.logged (F.trace s') := by
    intro s' q hq c hc hact
    obtain ⟨i, hmc, hlv⟩ := hReplayVis s' q hq c hc hact
    refine ⟨i, hmc, call_logged_of_sublist (hSub s') (byteRun_consistent _ _ _) hlv⟩
  have hMemA : withdrawal k ∈ F.spends a := by
    unfold Experiment.spends
    rw [hRun]
    exact List.mem_singleton_self _
  have hAuthOn : authorisedOn F cpi a (withdrawal k) 0 :=
    ⟨hMemA, hAccOn, signedCall, hInvOn, hAct, hMatchCall,
      Call.recorded_of_actual hAct
        (call_logged_of_sublist hSubA (byteRun_consistent _ _ _) hLogFrozen)⟩
  have hAuth : F.authorised a (withdrawal k) 0 := authorised_of_authorisedOn hAuthOn
  have hCpiRow : Asq2VerifierCpiRow24 (inputs s h) (layout s) request.to_slice response.to_slice :=
    step3_asq2_verifier_cpi s h sdk.borrowCarried env.ops hdisp hcpi.lane
  exact ⟨t, full, r, w, hSupp, hTr, hOut, hRun, hMatch, hHist, hBefore, hAfter,
    hMatchCall, hAct, hRec, hSer, hInvOn, hUniq, hAccOn, hReplayVis, hReplayFull,
    hAuthOn, hAuth, hAdapt, hAcc, hMid, hCpiRow⟩

end Compose6Discharge

/-! ## 2. Adaptive Variable-Payment Non-Vacuity Witnesses for `v2_theoremA5_pin5` & `v2_theoremB6_pin5` -/

section AdaptiveVariableWitness

/-- Construct a variable `Payment.Public` whose payment kind (`transfer : Bool`),
withdrawn `amount`, `fee`, and `recipient` all vary adaptively with the public challenge
`p : Public 1 1` (specifically the first limb of the published target serial). -/
def adaptivePay (p : Public 1 1) : Payment.Public :=
  let s0 : ℕ := (p.serial 0 0).val
  { fixturePay with
    transfer := decide (s0 % 2 = 1)
    nullifier := p.serial 0
    amount := ((if s0 % 2 = 0 then 100 + s0 % 500 else 0 : ℕ) : V2.Sound.M)
    fee := ((1 + s0 % 25 : ℕ) : V2.Sound.M)
    recipient := fun i => if i = 0 then ((s0 + 1 : ℕ) : V2.Sound.M) else 0 }

/-- Prove explicitly that `adaptivePay` is genuinely non-constant in payment kind (`transfer`),
withdrawn `amount`, `fee`, and `recipient` (outside any fixed-payment `Extract10` vector). -/
theorem adaptivePay_nonconstant :
    ∃ p₁ p₂ : Public 1 1,
      (adaptivePay p₁).transfer ≠ (adaptivePay p₂).transfer ∧
      (adaptivePay p₁).amount ≠ (adaptivePay p₂).amount ∧
      (adaptivePay p₁).fee ≠ (adaptivePay p₂).fee ∧
      (adaptivePay p₁).recipient ≠ (adaptivePay p₂).recipient := by
  let p₁ : Public 1 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
  let p₂ : Public 1 1 := ⟨fun _ _ => 0, fun _ _ => 1⟩
  have hv0 : (p₁.serial 0 0).val = 0 := rfl
  have hv1 : (p₂.serial 0 0).val = 1 := by decide
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_⟩
  · unfold adaptivePay; dsimp only; rw [hv0, hv1]; decide
  · unfold adaptivePay; dsimp only; rw [hv0, hv1]
    intro h; have hv := congrArg ZMod.val h; revert hv; decide
  · unfold adaptivePay; dsimp only; rw [hv0, hv1]
    intro h; have hv := congrArg ZMod.val h; revert hv; decide
  · intro h
    have h0 := congrFun h 0
    unfold adaptivePay at h0
    dsimp only at h0
    rw [hv0, hv1] at h0
    simp only [↓reduceIte] at h0
    have hv := congrArg ZMod.val h0
    revert hv
    decide

/-- Adaptive variable-payment submission wrapper: on the committed trace `trVis` it submits
the committed payment `(payOffer, envOffer, proofOffer)`, while on every other view (such as
the empty view `([], [])` when `trVis ≠ []`) it varies `transfer`, `amount`, `fee`, and
`recipient` adaptively and non-constantly via `adaptivePay pub`. Preserves `plan.family` and
`plan.client` identically, so any `E0.Coupling` transfers verbatim. -/
def adaptiveBuild {I V : Type}
    (build0 : Public 1 1 → Live.Plan I V Npriv Qpriv 1)
    (trVis : Trace)
    (payOffer : Payment.Public) (envOffer : Envelope) (proofOffer : V2.Sound.RO.Exchange.Bytes) :
    Public 1 1 → Live.Plan I V Npriv Qpriv 1 :=
  fun pub =>
    let pl := build0 pub
    { pl with submit := fun view i =>
        if view.1 = trVis then
          { pl.submit view i with pay := payOffer, env := envOffer, proof := proofOffer }
        else
          { pl.submit view i with pay := adaptivePay pub, env := envOffer, proof := proofOffer } }

/-- Witness-only execution bundle for a nonempty 3-event native SOL Pool history
(`AS2D` deposit `+1,000,000,000` lamports -> `AS2C` checkpoint -> `ASQ2` withdrawal paying
`250,000,000` nonzero lamports to `recipientKey` + `37,000,000` fee to `feeKey`) executing
through `processor.process_instruction` with executed-CPI attribution `(verKey, verAccounts)`
(ZERO `TwoSliceAgreement`, ZERO `OtherCalls`, ZERO `Agreement`, ZERO `hP2`).
Isolated strictly inside `funds12/Step3Discharge.lean` (verified by `funds12/Isolation.lean`). -/
structure NativeThreeStepOnWitness
    (p sys vaultKey recipientKey feeKey masterKey : PK)
    (cb : PoolCellBytes24) (rb : PoolRefBytes24) (cl : PoolCellLamports24)
    (clk : AspisV2Pool.solana_clock.Clock) (rent : solana_rent.Rent)
    (s0 s1 s2 s3 : V2.Funds5P.State) (q : Query)
    (payOffer : Payment.Public) (envOffer : Envelope) (proofOffer : V2.Sound.RO.Exchange.Bytes)
    (trFull trVis : Trace) : Type where
  noCk0 : NoPoolCheckpointsAt24 p s0
  emptyLanes0 : EmptyPoolLanesAt24 p masterKey s0
  owner0 : (s0 vaultKey).copied_owner = p
  cash0 : cash ⟨vaultKey, true⟩ s0 = 890880
  cash1 : cash ⟨vaultKey, true⟩ s1 = 1000890880
  cash2 : cash ⟨vaultKey, true⟩ s2 = 1000890880
  cash3 : cash ⟨vaultKey, true⟩ s3 = 713890880
  recipientPaid : (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000
  feePaid : (s3 feeKey).copied_lamports.val = (s2 feeKey).copied_lamports.val + 37000000
  aDep : Slice AspisV2Pool.solana_account_info.AccountInfo
  ixDep : Slice U8
  depLen : 4 ≤ ixDep.val.length
  depMagic : V2.Funds3.WholeDispatch24.classifyPoolMagic ixDep = .as2d
  depCall : AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24
    AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aDep ixDep rent () = .ok (.Ok (), ())
  depEntry : AccountsMatchState24 cb cl s0 aDep
  depLink : NativeDepositLink24 p ⟨vaultKey, true⟩ s0 s1 aDep ixDep rent (.deposit 1000000000)
  aCk : Slice AspisV2Pool.solana_account_info.AccountInfo
  ixCk : Slice U8
  ckLen : 4 ≤ ixCk.val.length
  ckMagic : V2.Funds3.WholeDispatch24.classifyPoolMagic ixCk = .as2c
  ckCall : AspisV2Pool.pair_forest_w24.process_pair_forest_checkpoint_w24
    AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aCk ixCk rent () = .ok (.Ok (), ())
  ckEntry : AccountsMatchState24 cb cl s1 aCk
  ckLink : NativeCheckpointLink24 p ⟨vaultKey, true⟩ s1 s2 aCk ixCk rent .checkpoint
  aWd : Slice AspisV2Pool.solana_account_info.AccountInfo
  ixWd : Slice U8
  wdLen : 4 ≤ ixWd.val.length
  wdMagic : V2.Funds3.WholeDispatch24.classifyPoolMagic ixWd = .asq2
  wdCall : AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24
    AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    p aWd ixWd clk.slot rent () = .ok (.Ok (), ())
  wdEntry : AccountsMatchState24 cb cl s2 aWd
  wdLink : NativeTerminalW24Link24 p ⟨vaultKey, true⟩ s2 s3 aWd ixWd rent (.spend q)
  qMaster : q.master = masterKey
  qWdNative : ∃ wdPlan : AspisV2Pool.vault.NativeWithdrawalTransferPlanV1,
    q.withdrawal = some (.Native wdPlan) ∧
    wdPlan.destination = recipientKey ∧
    wdPlan.amount = 250000000#u64
  qFeeNative : ∃ feePlan : AspisV2Pool.vault.NativeWithdrawalTransferPlanV1,
    q.fee = some (.Native feePlan) ∧
    feePlan.destination = feeKey ∧
    feePlan.amount = 37000000#u64
  depOwner : Digest24
  depAsset : M24
  depSalt : Digest24
  payValid : Payment.validate payOffer = some payOffer.toStatement
  depMatch : ∀ exec : As2dExecution24 p cb cl s0 s1 1000000000,
    exec.masterAI.key = masterKey ∧
    exec.dep.lane_id.val = 0 ∧
    exec.dep.amount.val = depositAmt1000.val ∧
    Poseidon24Ref.digest24OfArray exec.dep.owner_key = depOwner ∧
    (exec.inputs.master.identity.asset_id.val : M24) = depAsset ∧
    v2FaerieSaltSpec.depositSalt 0 exec.inputs.lane.tree.next_leaf_index.val = depSalt
  ckMatch : ∀ exec : As2cExecution24 p cb cl s1 s2,
    exec.mAI.key = masterKey
  wdMatch : ∀ exec : Asq2Execution24 p cb cl s2 s3 q,
    exec.lane.lane_id.val = 0
  /-- Executed verifier CPI `(verKey, verAccounts)` directly on `q` (zero `TwoSliceAgreement`). -/
  verKey : PK
  verAccounts : Slice AspisV2.solana_account_info.AccountInfo
  acceptedOn : AcceptedW24On p q verKey verAccounts
  wdForward : ∀ (exec : Asq2Execution24 p cb cl s2 s3 q)
      (ver : AspisV2Pool.solana_account_info.AccountInfo)
      (acc : Slice AspisV2.solana_account_info.AccountInfo)
      (vec : alloc.vec.Vec U8),
    Slice.index_usize exec.a exec.layout.verifier_index = .ok ver →
    Forwarded exec.a exec.layout acc →
    AspisV2.r1_pool_adapter_w24.process_w24 ver.key acc q.data = .ok (.Ok vec) →
    ver.key = verKey ∧ acc = verAccounts
  replayVisibleOn : ∀ c, InvokedOn verKey verAccounts q c → c.actual →
    V2.Refine.Iff.CommonCaller c.pub (some c.slices) payOffer envOffer ∧
    V2.Refine.bytes c.proof.val = proofOffer ∧
    c.logged trVis
  /-- Nonempty committed visible trace `trVis` and supported witness tape `wTape`. -/
  trVisNe : trVis ≠ []
  wTape : Words Qpriv
  traceRun : byteRun (Step3.requests trFull) Qpriv [] wTape = trFull
  traceCut : trFull.take trVis.length = trVis

/-- **Non-Degenerate Native SOL 3-Event Non-Vacuity Witness for `V2.Funds12.v2_theoremA5_pin5`**
(deposit `+1,000,000,000` lamports -> checkpoint -> nonzero payout `250,000,000` + fee `37,000,000`,
`Spent p s3 (ident q)`, concrete `W.ixWd` + universal duplicate-nullifier rejection, ZERO
`TwoSliceAgreement`, ZERO `hP2`, ZERO `E.Coupling`, ZERO `E.SerialReduction`, ZERO
`CheckpointLanesRootMatch24` premise). -/
theorem nonvacuity_v2_theoremA5_pin5_funds12
    {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    {s0 s1 s2 s3 : V2.Funds5P.State} {q : Query}
    {payOffer : Payment.Public} {envOffer : Envelope} {proofOffer : V2.Sound.RO.Exchange.Bytes}
    {trFull trVis : Trace}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : sysvarLivenessRow clk rent)
    (sched : Schedule 1 1)
    (bld : Public 1 1 → Live.Plan Unit Unit Npriv Qpriv 1)
    (W : NativeThreeStepOnWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer trFull trVis) :
    ∃ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
      (cpi : CpiMap Unit 1 Qpriv)
      (events : Sample Unit 1 Qpriv → List LedgerEvent24)
      (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1))
      (aSample : Sample Unit 1 Qpriv),
      E.pool.pid = p ∧
      E.pool.vault = ⟨vaultKey, true⟩ ∧
      PhysicalRuntimeOn E (.native vaultKey) cpi ∧
      aSample ∈ E.law.support ∧
      (E.run aSample).events = [.deposit 1000000000, .checkpoint, .spend q] ∧
      AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) ∧
      AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) ∧
      AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) ∧
      cash ⟨vaultKey, true⟩ s0 = 890880 ∧
      cash ⟨vaultKey, true⟩ s1 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s3 = 713890880 ∧
      (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000 ∧
      0 < paid q.withdrawal ∧
      0 < paid q.fee ∧
      Spent p s3 (ident q) ∧
      -- Concrete replayed-instruction rejection (replaying executed `W.ixWd` against `s3`):
      (∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (m : AspisV2Pool.solana_account_info.AccountInfo),
        AccountsMatchState24 cb cl s3 aReplay →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        AspisV2Pool.processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ())) ∧
      -- Universal duplicate-nullifier rejection through translated Pool entrypoint:
      (∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (ixReplay : Slice U8) (n : Usize) (reqBytes : Slice U8)
          (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AspisV2Pool.solana_account_info.AccountInfo),
        AccountsMatchState24 cb cl s3 aReplay →
        V2.Funds3.WholeDispatch24.classifyPoolMagic ixReplay = .asq2 →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        AspisV2Pool.aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        AspisV2Pool.processor.process_instruction p aReplay ixReplay ≠ .ok (.Ok ())) ∧
      (∀ (s4 : V2.Funds5P.State) (qReplay : Query),
        ident qReplay = ident q →
        ¬ processAtW24 p ⟨vaultKey, true⟩ cb cl s3 s4 (.spend qReplay)) ∧
      TheoremA5Result E (.native vaultKey) events offers (2 ^ 96 - 4096) 4096 ∧
      V2.Campaign.mass E.law (chronoFailure E (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37 := by
  have hProcDep : AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) :=
    process_instruction_as2d height clear sysvar W.depLen W.depMagic W.depCall
  have hProcCk : AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) :=
    process_instruction_as2c height clear sysvar W.ckLen W.ckMagic W.ckCall
  have hProcWd : AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) :=
    process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall
  have hStepDep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s0 s1 (.deposit 1000000000) := by
    refine ⟨W.aDep, W.ixDep, hProcDep, W.depEntry, ?_⟩
    rw [W.depMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.depLink
  have hStepCk : processAtPhysicalW24 p sys (.native vaultKey) cb cl s1 s2 .checkpoint := by
    refine ⟨W.aCk, W.ixCk, hProcCk, W.ckEntry, ?_⟩
    rw [W.ckMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.ckLink
  have hStepWd : processAtPhysicalW24 p sys (.native vaultKey) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd, hProcWd, W.wdEntry, ?_⟩
    rw [W.wdMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  have hPhys3 : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s3
      [.deposit 1000000000, .checkpoint, .spend q] :=
    .poolRoot hStepDep (.poolRoot hStepCk (.poolRoot hStepWd (.nil s3)))
  let E : Experiment Unit Unit Unit 1 1 Qpriv 1 :=
    { coins := PMF.pure ()
      schedule := sched
      build := fun pub =>
        let pl := bld pub
        { pl with submit := fun view i =>
            { pl.submit view i with pay := payOffer, env := envOffer, proof := proofOffer } }
      queries := fun _ _ => Step3.requests trFull
      observe := fun _ _ tr => (tr.take trVis.length, [], ())
      pool := ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩
      execution := fun out =>
        if out.1 = trVis then ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩
        else ⟨s0, s0, []⟩
      target := 0 }
  let cpi : CpiMap Unit 1 Qpriv := fun _ _ => (W.verKey, W.verAccounts)
  have hSelSpend : ∀ b q', q' ∈ E.spends b → (E.out b).1 = trVis ∧ q' = q := by
    intro b q' hMem
    unfold Experiment.spends Experiment.run at hMem
    change q' ∈ V2.Funds10.logOf (if (E.out b).1 = trVis then
      (⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ : Execution)
      else ⟨s0, s0, []⟩).events at hMem
    split_ifs at hMem with hOn
    · exact ⟨hOn, by simpa [V2.Funds10.logOf, V2.Funds10.queries] using hMem⟩
    · simp [V2.Funds10.logOf] at hMem
  have rt : PhysicalRuntimeOn E (.native vaultKey) cpi :=
    { vaultEq := rfl
      valid := trivial
      inv0 := fun b => by
        change ((if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          vaultKey).copied_owner = p
        split_ifs <;> exact W.owner0
      sdk := sdk
      alloc := valloc
      history := fun b => by
        change PhysicalHistoryW24 p sys (.native vaultKey) cb cl
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).final
          (if (E.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).events
        split_ifs
        · exact hPhys3
        · exact .nil s0
      acceptedOn := fun b q' hMem => by
        obtain ⟨_, rfl⟩ := hSelSpend b q' hMem
        exact W.acceptedOn
      replayOn := fun b q' hMem c hInv hAct => by
        obtain ⟨hOn, rfl⟩ := hSelSpend b q' hMem
        obtain ⟨hCaller, hBytes, hLogVis⟩ := W.replayVisibleOn c hInv hAct
        have hSub : trVis.Sublist (E.trace b) := hOn ▸ List.take_sublist _ _
        exact ⟨0, ⟨hCaller, hBytes, W.payValid⟩,
          call_logged_of_sublist hSub (byteRun_consistent _ _ _) hLogVis⟩ }
  let laneLeaves : Fin 8 → List Digest24 :=
    singleDepositLanes24 W.depOwner depositAmt1000 W.depAsset W.depSalt
  let pub : PublicPayment24 := publicPaymentOfValidated payOffer _ W.payValid
  let evsCommitted : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pub]
  let events : Sample Unit 1 Qpriv → List LedgerEvent24 :=
    fun b => if (E.out b).1 = trVis then evsCommitted else []
  let offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1) :=
    fun b idx => if (E.out b).1 = trVis ∧ idx = 2 then some 0 else none
  have hStepDepExec := as2d_execution_of_processAtPhysicalW24 hStepDep
  have hStepCkExec := as2c_execution_of_processAtPhysicalW24 hStepCk
  have hStepWdExec := asq2_execution_of_processAtPhysicalW24 sdk hStepWd
  have hAuthHist : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryW24 E (.native vaultKey) masterKey b (E.run b).initial (E.run b).final
        lanes cks (E.run b).events (events b) (offers b) := by
    intro b
    by_cases hOn : (E.out b).1 = trVis
    · have hRunB : E.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
        ite_eq_left hOn
      have hEvB : events b = evsCommitted := ite_eq_left hOn
      have hOffB : offers b = (fun idx => if idx = 2 then some 0 else none) := by
        funext idx; simp [offers, hOn]
      have hQMem : q ∈ E.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, V2.Funds10.queries]
      obtain ⟨i, hAuthOnI⟩ := rt.authorisedOn_of_spend b q hQMem
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hAuth0 : E.authorised b q 0 := authorised_of_authorisedOn (hi0 ▸ hAuthOnI)
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l
        by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := hStepDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        have hAmt : 1000000000 = depositAmt1000.val * (VaultCustodySpec.native (p := p) vaultKey).unitScale := by
          change 1000000000 = 1000 * 1000000; omega
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, hAmt⟩
      have hStep1 : AuthenticatedHistoryW24 E (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryW24.deposit (E := E) (spec := .native vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          (.nil W.noCk0 W.emptyLanes0) hStepDep hDepLink
        rw [hLanes0] at h0
        exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := hStepCkExec
        exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryW24 E (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := hStepWdExec
        exact ⟨exec, W.wdMatch exec⟩
      have hExecAuth : Asq2ExecutedCallAuth24 E b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun exec ver acc vec c hVerIdx hFwd _ hRun hDeref hVerAt hAct => ?_⟩
        obtain ⟨hK, hA⟩ := W.wdForward exec ver acc vec hVerIdx hFwd hRun
        have hInvOn : InvokedOn W.verKey W.verAccounts q c :=
          ⟨vec, hK ▸ hA ▸ hRun, hDeref, hK ▸ hA ▸ hVerAt⟩
        obtain ⟨hCaller, hBytes, hLogVis⟩ := W.replayVisibleOn c hInvOn hAct
        have hSub : trVis.Sublist (E.trace b) := hOn ▸ List.take_sublist _ _
        exact ⟨⟨hCaller, hBytes, W.payValid⟩,
          Call.recorded_of_actual hAct (call_logged_of_sublist hSub (byteRun_consistent _ _ _) hLogVis)⟩
      have hStep3 := AuthenticatedHistoryW24.spend hStep2 hStepWd hSpendLink hExecAuth
        (show Payment.validate (E.offer b 0).pay = some (E.offer b 0).pay.toStatement from
          W.payValid)
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hStep3⟩
    · have hRunB : E.run b = ⟨s0, s0, []⟩ := ite_eq_right hOn
      have hEvB : events b = [] := ite_eq_right hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOn]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil W.noCk0 W.emptyLanes0⟩
  have hSmall : ∀ l : Fin 8, laneLeaves l = [] ∨ ∃ lf, laneLeaves l = [lf] := by
    intro l
    by_cases hl : l = 0
    · exact Or.inr ⟨pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
        zeroDigest24 false, by simp [laneLeaves, singleDepositLanes24, hl]⟩
    · exact Or.inl (by simp [laneLeaves, singleDepositLanes24, hl])
  have ctx : OrderedNoteContext sparseLedgerMeter E (.native vaultKey) masterKey events offers (2 ^ 96 - 4096) 4096 :=
    { authHistory := hAuthHist
      chargeLe := fun b => by
        by_cases hOn : (E.out b).1 = trVis
        · rw [show events b = evsCommitted from ite_eq_left hOn]
          exact charge24_le_of_3event modelPoseidon24Ops 0 W.depOwner depositAmt1000 W.depAsset W.depSalt
            laneLeaves hSmall 0 pub (derivedExtW E b (offers b))
        · rw [show events b = [] from ite_eq_right hOn, charge24_empty]
          omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid E trVis W.trVisNe (fun _ => List.take_sublist _ _) events (fun b => derivedExtW E b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  have hA5 := V2.Funds12.v2_theoremA5_pin5_compat E rt ctx
  let k0 : Keys 1 := fun _ _ => 0
  let aSample : Sample Unit 1 Qpriv := ((), k0, W.wTape)
  have hSupp : aSample ∈ E.law.support := by
    unfold Experiment.law
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨(), by simp [E], ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨k0, V2.ZK.mem_support_uniformOfFintype k0, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨W.wTape, V2.ZK.mem_support_uniformOfFintype W.wTape, rfl⟩
  have hOutA : (E.out aSample).1 = trVis := by
    change (byteRun (Step3.requests trFull) Qpriv [] W.wTape).take trVis.length = trVis
    rw [W.traceRun, W.traceCut]
  have hRunA : E.run aSample = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
    ite_eq_left hOutA
  have hSpentS3 : Spent p s3 (ident q) := by
    have hNd := hA5.noDoubleSpend aSample
    have hQMem : q ∈ E.spends aSample := by
      unfold Experiment.spends; rw [hRunA]; simp [V2.Funds10.logOf, V2.Funds10.queries]
    have hOcc := (hNd.2.2 q hQMem).2
    rw [hRunA] at hOcc
    exact hOcc
  have hPaidPos : 0 < paid q.withdrawal := by
    obtain ⟨wdPlan, hWdEq, _, hAmtEq⟩ := W.qWdNative
    simp [paid, hWdEq, hAmtEq]
  have hFeePos : 0 < paid q.fee := by
    obtain ⟨feePlan, hFeeEq, _, hAmtEq⟩ := W.qFeeNative
    simp [paid, hFeeEq, hAmtEq]
  have hChronoLt : V2.Campaign.mass E.law (chronoFailure E (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37 := by
    have hB := hA5.chronoConservation
    rw [Nat.sub_add_cancel (by omega : 4096 ≤ 2 ^ 96)] at hB
    exact hB.trans_lt chrono_bound_q96_k1_lt
  have hConcreteReplay : ∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (m : AspisV2Pool.solana_account_info.AccountInfo),
      AccountsMatchState24 cb cl s3 aReplay →
      Slice.index_usize aReplay 0#usize = .ok m →
      m.key = q.master →
      AspisV2Pool.processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ()) := by
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m0, marker, payer, system, w', f', nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact (by
        have hDisp := V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ hProcWd
        have hRoute := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ hDisp.2.1 hDisp.2.2
        rw [W.wdMagic] at hRoute
        obtain ⟨clk', r', ⟨⟩, hClk', hR', hTerm⟩ := hRoute
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.1.symm.trans hClk'))
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hR'))
        exact hTerm)
    obtain ⟨he, _⟩ := W.wdLink n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
      m0 marker payer system w' f' nf serial len ret bytes root idx calls
    cases he
    obtain ⟨hN, hReqB, _, _, _, _, _, hDecReq, _, _, _, _, _, _, _, _, _, _, _, hNf, hSer, _, _, _, _, _⟩ := calls
    intro aReplay m hEntR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR W.wdMagic hN hReqB hDecReq hNf hSer hMR hMasterR
  refine ⟨E, cpi, events, offers, aSample, rfl, rfl, rt, hSupp, by rw [hRunA], hProcDep, hProcCk, hProcWd,
    W.cash0, W.cash1, W.cash3, W.recipientPaid, hPaidPos, hFeePos, hSpentS3, hConcreteReplay, ?_, ?_, hA5, hChronoLt⟩
  · intro aReplay ixReplay n reqBytes req nf m hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
  · intro s4 qReplay hIdentEq
    exact duplicate_nullifier_rejected_by_processAtW24 sdk (hIdentEq.symm ▸ hSpentS3)

/-- **Non-Degenerate Adaptive Variable-Payment Non-Vacuity Witness for `V2.Funds12.v2_theoremB6_pin5`
and `v2_theoremB6_pin5_level`**:
constructs a real 3-event native SOL experiment `F` (`AS2D` deposit `+1,000,000,000` lamports ->
`AS2C` checkpoint -> `ASQ2` nonzero payout `250,000,000` + fee `37,000,000`, `Spent p s3 (ident q)`,
concrete replayed-instruction `W.ixWd` + universal duplicate-nullifier rejection) whose adversarial
builder `F.build = adaptiveBuild E0.build trVis payOffer envOffer proofOffer` varies payment kind
(`transfer`), withdrawn `amount`, `fee`, and `recipient` non-constantly across public challenges
on `view = ([], [])`, with:
- ZERO `E.SerialReduction`, ZERO `E.Reduction`, ZERO `TwoSliceAgreement`, ZERO `hP2`/`hP2B3`,
  and ZERO `CheckpointLanesRootMatch24` premise;
- constructed `CF : F.Coupling` (from `C0 : E0.Coupling`), constructed `VisibleRuntimeOn F`,
  constructed `OrderedNoteContext F` (with tightened `AuthenticatedHistoryW24`, `chargeLe ≤ 4096`,
  and unconditional `poseidon2OptionB3Bound_of_nonempty_trace`);
- invoking BOTH `V2.Funds12.v2_theoremB6_pin5` and `V2.Funds12.v2_theoremB6_pin5_level` directly. -/
theorem nonvacuity_v2_theoremB6_pin5_adaptive_variable
    {R I V : Type}
    {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    {s0 s1 s2 s3 : V2.Funds5P.State} {q : Query}
    {payOffer : Payment.Public} {envOffer : Envelope} {proofOffer : V2.Sound.RO.Exchange.Bytes}
    {trFull trVis : Trace}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : sysvarLivenessRow clk rent)
    (E0 : Experiment R I V 1 1 Qpriv 1)
    (C0 : E0.Coupling)
    (r0 : R) (hr0 : r0 ∈ E0.coins.support) (x0 : Keys 1) (w0 : Words Qpriv)
    (hOut0 : (E0.out (r0, x0, w0)).1 = trVis)
    (W : NativeThreeStepOnWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer trFull trVis)
    (meter : Meter 1 1 1 (Live.Tape Npriv Qpriv))
    (U : ℕ)
    (hPaid : wireAccounted E0.schedule (adaptiveBuild E0.build trVis payOffer envOffer proofOffer) meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter)
    (preL : OwnerNfPreLevel meter) (crL : NullifierCRLevel meter) :
    ∃ (F : Experiment R I V 1 1 Qpriv 1)
      (cpi : CpiMap R 1 Qpriv)
      (events : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 1))
      (hPid : F.pool.pid = p),
      let spec : VaultCustodySpec F.pool.pid := hPid ▸ VaultCustodySpec.native vaultKey
      let aSample : Sample R 1 Qpriv := (r0, x0, w0)
      (∃ p₁ p₂ view,
        ((F.build p₁).submit view 0).pay.transfer ≠ ((F.build p₂).submit view 0).pay.transfer ∧
        ((F.build p₁).submit view 0).pay.amount ≠ ((F.build p₂).submit view 0).pay.amount ∧
        ((F.build p₁).submit view 0).pay.fee ≠ ((F.build p₂).submit view 0).pay.fee ∧
        ((F.build p₁).submit view 0).pay.recipient ≠ ((F.build p₂).submit view 0).pay.recipient) ∧
      aSample ∈ F.law.support ∧
      (F.run aSample).events = [.deposit 1000000000, .checkpoint, .spend q] ∧
      AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) ∧
      AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) ∧
      AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) ∧
      cash ⟨vaultKey, true⟩ s0 = 890880 ∧
      cash ⟨vaultKey, true⟩ s1 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s3 = 713890880 ∧
      (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000 ∧
      0 < paid q.withdrawal ∧
      0 < paid q.fee ∧
      Spent p s3 (ident q) ∧
      (∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (m : AspisV2Pool.solana_account_info.AccountInfo),
        AccountsMatchState24 cb cl s3 aReplay →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        AspisV2Pool.processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ())) ∧
      (∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (ixReplay : Slice U8) (n : Usize) (reqBytes : Slice U8)
          (req : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AspisV2Pool.solana_account_info.AccountInfo),
        AccountsMatchState24 cb cl s3 aReplay →
        V2.Funds3.WholeDispatch24.classifyPoolMagic ixReplay = .asq2 →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        AspisV2Pool.aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        AspisV2Pool.processor.process_instruction p aReplay ixReplay ≠ .ok (.Ok ())) ∧
      (∀ (s4 : V2.Funds5P.State) (qReplay : Query),
        ident qReplay = ident q →
        ¬ processAtW24 p ⟨vaultKey, true⟩ cb cl s3 s4 (.spend qReplay)) ∧
      TheoremB6Result12 F spec cpi events offers (2 ^ 96 - 4096) 4096 U ∧
      TheoremB6LevelResult12 F spec cpi events offers (2 ^ 96 - 4096) 4096 U ∧
      V2.Campaign.mass F.law (chronoFailure F spec events offers) < 1 / (2 : ℝ) ^ 37 ∧
      TheoremA5CallResult (executedOfVisible F cpi).toExperiment spec cpi ∧
      (∃ eventsG,
        TheoremB6Result12 (executedOfVisible F cpi).toExperiment spec cpi eventsG offers (2 ^ 96 - 4096) 4096 U ∧
        TheoremB6LevelResult12 (executedOfVisible F cpi).toExperiment spec cpi eventsG offers (2 ^ 96 - 4096) 4096 U) := by
  have hProcDep : AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) :=
    process_instruction_as2d height clear sysvar W.depLen W.depMagic W.depCall
  have hProcCk : AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) :=
    process_instruction_as2c height clear sysvar W.ckLen W.ckMagic W.ckCall
  have hProcWd : AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) :=
    process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall
  have hStepDep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s0 s1 (.deposit 1000000000) := by
    refine ⟨W.aDep, W.ixDep, hProcDep, W.depEntry, ?_⟩
    rw [W.depMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.depLink
  have hStepCk : processAtPhysicalW24 p sys (.native vaultKey) cb cl s1 s2 .checkpoint := by
    refine ⟨W.aCk, W.ixCk, hProcCk, W.ckEntry, ?_⟩
    rw [W.ckMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.ckLink
  have hStepWd : processAtPhysicalW24 p sys (.native vaultKey) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd, hProcWd, W.wdEntry, ?_⟩
    rw [W.wdMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  have hPhys3 : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s3
      [.deposit 1000000000, .checkpoint, .spend q] :=
    .poolRoot hStepDep (.poolRoot hStepCk (.poolRoot hStepWd (.nil s3)))
  let F : Experiment R I V 1 1 Qpriv 1 :=
    { E0 with
      pool := ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩
      build := adaptiveBuild E0.build trVis payOffer envOffer proofOffer
      execution := fun out =>
        if out.1 = trVis then ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩
        else ⟨s0, s0, []⟩ }
  have CF : F.Coupling :=
    ⟨C0.honest, ⟨rfl, C0.model.seedLaw, C0.model.seedEntropy, C0.model.rustMasked⟩, C0.marginal, C0.asks⟩
  let cpi : CpiMap R 1 Qpriv := fun _ _ => (W.verKey, W.verAccounts)
  have hSelSpend : ∀ b q', q' ∈ F.spends b → (F.out b).1 = trVis ∧ q' = q := by
    intro b q' hMem
    unfold Experiment.spends Experiment.run at hMem
    change q' ∈ V2.Funds10.logOf (if (F.out b).1 = trVis then
      (⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ : Execution)
      else ⟨s0, s0, []⟩).events at hMem
    split_ifs at hMem with hOn
    · exact ⟨hOn, by simpa [V2.Funds10.logOf, V2.Funds10.queries] using hMem⟩
    · simp [V2.Funds10.logOf] at hMem
  have hOfferOn : ∀ b, (F.out b).1 = trVis →
      (F.offer b 0).pay = payOffer ∧ (F.offer b 0).env = envOffer ∧ (F.offer b 0).proof = proofOffer := by
    intro b hOn
    have hProj : (projectView (F.out b)).1 = trVis := hOn
    simp [Experiment.offer, Experiment.plan, F, adaptiveBuild, hProj]
  have rt : VisibleRuntimeOn F (.native vaultKey) cpi :=
    { vaultEq := rfl
      valid := trivial
      inv0 := fun b => by
        change ((if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          vaultKey).copied_owner = p
        split_ifs <;> exact W.owner0
      sdk := sdk
      alloc := valloc
      history := fun b => by
        change PhysicalHistoryW24 p sys (.native vaultKey) cb cl
          (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).final
          (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).events
        split_ifs
        · exact hPhys3
        · exact .nil s0
      acceptedOn := fun b q' hMem => by
        obtain ⟨_, rfl⟩ := hSelSpend b q' hMem
        exact W.acceptedOn
      replayVisible := fun b q' hMem c hInv hAct => by
        obtain ⟨hOn, rfl⟩ := hSelSpend b q' hMem
        obtain ⟨hCaller, hBytes, hLogVis⟩ := W.replayVisibleOn c hInv hAct
        obtain ⟨hPayEq, hEnvEq, hProofEq⟩ := hOfferOn b hOn
        refine ⟨0, ?_, hOn.symm ▸ hLogVis⟩
        unfold Experiment.matchesCall
        dsimp only
        rw [hPayEq, hEnvEq, hProofEq]
        exact ⟨hCaller, hBytes, W.payValid⟩ }
  let laneLeaves : Fin 8 → List Digest24 :=
    singleDepositLanes24 W.depOwner depositAmt1000 W.depAsset W.depSalt
  let pub : PublicPayment24 := publicPaymentOfValidated payOffer _ W.payValid
  let evsCommitted : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pub]
  let events : Sample R 1 Qpriv → List LedgerEvent24 :=
    fun b => if (F.out b).1 = trVis then evsCommitted else []
  let offers : Sample R 1 Qpriv → Nat → Option (Fin 1) :=
    fun b idx => if (F.out b).1 = trVis ∧ idx = 2 then some 0 else none
  have hStepDepExec := as2d_execution_of_processAtPhysicalW24 hStepDep
  have hStepCkExec := as2c_execution_of_processAtPhysicalW24 hStepCk
  have hStepWdExec := asq2_execution_of_processAtPhysicalW24 sdk hStepWd
  have hPhysRt := rt.toPhysicalRuntimeOn CF.asks
  have hAuthHist : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryW24 F (.native vaultKey) masterKey b (F.run b).initial (F.run b).final
        lanes cks (F.run b).events (events b) (offers b) := by
    intro b
    by_cases hOn : (F.out b).1 = trVis
    · have hRunB : F.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
        ite_eq_left hOn
      have hEvB : events b = evsCommitted := ite_eq_left hOn
      have hOnF : (F.out b).1 = trVis := hOn
      have hOffB : offers b = (fun idx => if idx = 2 then some 0 else none) := by
        funext idx; simp [offers, hOnF]
      have hQMem : q ∈ F.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, V2.Funds10.queries]
      obtain ⟨i, hAuthOnI⟩ := hPhysRt.authorisedOn_of_spend b q hQMem
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hAuth0 : F.authorised b q 0 := authorised_of_authorisedOn (hi0 ▸ hAuthOnI)
      obtain ⟨hPayEq, _, _⟩ := hOfferOn b hOn
      have hValB : Payment.validate (F.offer b 0).pay = some (F.offer b 0).pay.toStatement := by
        rw [hPayEq]; exact W.payValid
      have hPubEq : publicPaymentOfValidated (F.offer b 0).pay _ hValB = pub := by
        unfold pub
        revert hValB
        rw [hPayEq]
        intro hValB
        rfl
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l
        by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := hStepDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        have hAmt : 1000000000 = depositAmt1000.val * (VaultCustodySpec.native (p := p) vaultKey).unitScale := by
          change 1000000000 = 1000 * 1000000; omega
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, hAmt⟩
      have hStep1 : AuthenticatedHistoryW24 F (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryW24.deposit (E := F) (spec := .native vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          (.nil W.noCk0 W.emptyLanes0) hStepDep hDepLink
        rw [hLanes0] at h0
        exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := hStepCkExec
        exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryW24 F (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := hStepWdExec
        exact ⟨exec, W.wdMatch exec⟩
      have hExecAuthF : Asq2ExecutedCallAuth24 F b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun exec ver acc vec c hVerIdx hFwd _ hRun hDeref hVerAt hAct => ?_⟩
        obtain ⟨hK, hA⟩ := W.wdForward exec ver acc vec hVerIdx hFwd hRun
        have hInvOn : InvokedOn W.verKey W.verAccounts q c :=
          ⟨vec, hK ▸ hA ▸ hRun, hDeref, hK ▸ hA ▸ hVerAt⟩
        obtain ⟨hCaller, hBytes, hLogVis⟩ := W.replayVisibleOn c hInvOn hAct
        obtain ⟨hPayEq', hEnvEq', hProofEq'⟩ := hOfferOn b hOn
        have hMt : F.matchesCall b c 0 := by
          unfold Experiment.matchesCall; dsimp only
          rw [hPayEq', hEnvEq', hProofEq']
          exact ⟨hCaller, hBytes, W.payValid⟩
        have hSub : trVis.Sublist (F.trace b) := hOn ▸ CF.asks b
        exact ⟨hMt, Call.recorded_of_actual hAct
          (call_logged_of_sublist hSub (byteRun_consistent _ _ _) hLogVis)⟩
      have hStep3 := AuthenticatedHistoryW24.spend hStep2 hStepWd hSpendLink
        hExecAuthF hValB
      rw [hPubEq] at hStep3
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hStep3⟩
    · have hRunB : F.run b = ⟨s0, s0, []⟩ := ite_eq_right hOn
      have hEvB : events b = [] := ite_eq_right hOn
      have hOnF : (F.out b).1 ≠ trVis := hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOnF]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil W.noCk0 W.emptyLanes0⟩
  have hSmall : ∀ l : Fin 8, laneLeaves l = [] ∨ ∃ lf, laneLeaves l = [lf] := by
    intro l
    by_cases hl : l = 0
    · exact Or.inr ⟨pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
        zeroDigest24 false, by simp [laneLeaves, singleDepositLanes24, hl]⟩
    · exact Or.inl (by simp [laneLeaves, singleDepositLanes24, hl])
  have ctx : OrderedNoteContext sparseLedgerMeter F (.native vaultKey) masterKey events offers (2 ^ 96 - 4096) 4096 :=
    { authHistory := hAuthHist
      chargeLe := fun b => by
        by_cases hOn : (F.out b).1 = trVis
        · rw [show events b = evsCommitted from ite_eq_left hOn]
          exact charge24_le_of_3event modelPoseidon24Ops 0 W.depOwner depositAmt1000 W.depAsset W.depSalt
            laneLeaves hSmall 0 pub (derivedExtW F b (offers b))
        · rw [show events b = [] from ite_eq_right hOn, charge24_empty]
          omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid F trVis W.trVisNe CF.asks events (fun b => derivedExtW F b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  have hB6 := V2.Funds12.v2_theoremB6_pin5_compat F rt ctx CF hPaid pre cr
  have hB6L := V2.Funds12.v2_theoremB6_pin5_level_compat F rt ctx CF hPaid preL crL
  -- Instantiate the replay-free executed-game HEADLINE theorems on `G := executedOfVisible F cpi`:
  obtain ⟨rtExec, _, _, _, _, hOfferAgree, _⟩ := executedGame_of_visibleRuntimeOn rt CF
  let G := executedOfVisible F cpi
  let CG : G.toExperiment.Coupling := executedOfVisible_coupling F cpi CF
  have hA5Exec : TheoremA5CallResult G.toExperiment (.native vaultKey) cpi :=
    V2.Funds12.v2_theoremA5_pin5_call_postGenesis G.toExperiment (rtExec.toExecutedPhysicalRuntime CG.asks)
  have hPaidG : wireAccounted G.schedule G.build meter U :=
    wireAccounted_of_offerAgree (build₁ := F.build) (build₂ := G.build) (fun _ => rfl) (fun _ => rfl)
      (fun pub v i => ⟨(hOfferAgree pub v i).1.symm, (hOfferAgree pub v i).2.2.symm⟩) hPaid
  obtain ⟨cStar, hInvStar, hActStar⟩ := invokedOn_of_acceptedOn W.acceptedOn
  have hGValStar : Payment.validate (offerOfCall cStar).pay =
      some (offerOfCall cStar).pay.toStatement := by
    have hRun0 : G.toExperiment.run (r0, x0, w0) = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
      ite_eq_left hOut0
    have hMem0 : q ∈ G.toExperiment.spends (r0, x0, w0) := by
      unfold Experiment.spends; rw [hRun0]; simp [V2.Funds10.logOf, V2.Funds10.queries]
    obtain ⟨_, hmt0, _, _⟩ := rtExec.matchesCall_and_recorded_of_spend CG.asks hMem0 hInvStar
    have hSub0 : G.submittedCalls (publish G.schedule x0) (projectView (G.toExperiment.out (r0, x0, w0))) 0 = some cStar := by
      obtain ⟨i0, c0, hinv0, hs0⟩ := rtExec.submittedOfSpend (r0, x0, w0) q hMem0
      have hi0 : i0 = 0 := Subsingleton.elim i0 0
      have hc0 : c0 = cStar := invokedOn_unique hinv0 hInvStar
      subst hi0; subst hc0; exact hs0
    have hOff0 : G.toExperiment.offer (r0, x0, w0) 0 = offerOfCall cStar := by
      change (match G.submittedCalls (publish G.schedule x0) (projectView (G.toExperiment.out (r0, x0, w0))) 0 with
        | some c => offerOfCall c | none => _) = _
      rw [hSub0]
    have hi0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
    obtain ⟨i', hmt', _, _⟩ := rtExec.matchesCall_and_recorded_of_spend CG.asks hMem0 hInvStar
    rw [hi0 i'] at hmt'
    unfold Experiment.matchesCall at hmt'
    rw [hOff0] at hmt'
    exact hmt'.2.2
  let pubG : PublicPayment24 := publicPaymentOfValidated (offerOfCall cStar).pay _ hGValStar
  let evsGCommitted : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pubG]
  let eventsG : Sample R 1 Qpriv → List LedgerEvent24 :=
    fun b => if (G.toExperiment.out b).1 = trVis then evsGCommitted else []
  have hAuthHistG : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryW24 G.toExperiment (.native vaultKey) masterKey b
        (G.toExperiment.run b).initial (G.toExperiment.run b).final
        lanes cks (G.toExperiment.run b).events (eventsG b) (offers b) := by
    intro b
    by_cases hOn : (G.toExperiment.out b).1 = trVis
    · have hRunB : G.toExperiment.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
        ite_eq_left hOn
      have hEvB : eventsG b = evsGCommitted := ite_eq_left hOn
      have hOnF : (F.out b).1 = trVis := hOn
      have hOffB : offers b = (fun idx => if idx = 2 then some 0 else none) := by
        funext idx; simp [offers, hOnF]
      have hQMem : q ∈ G.toExperiment.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, V2.Funds10.queries]
      obtain ⟨i, hAuthI⟩ := rtExec.authorised_of_spend CG.asks b q hQMem
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hAuth0 : G.toExperiment.authorised b q 0 := hi0 ▸ hAuthI
      have hSubB : G.submittedCalls (publish G.schedule b.2.1) (projectView (G.toExperiment.out b)) 0 = some cStar := by
        obtain ⟨i0, c0, hinv0, hs0⟩ := rtExec.submittedOfSpend b q hQMem
        have hi0' : i0 = 0 := Subsingleton.elim i0 0
        have hc0 : c0 = cStar := invokedOn_unique hinv0 hInvStar
        subst hi0'; subst hc0; exact hs0
      have hOffB0 : G.toExperiment.offer b 0 = offerOfCall cStar := by
        change (match G.submittedCalls (publish G.schedule b.2.1) (projectView (G.toExperiment.out b)) 0 with
          | some c => offerOfCall c | none => _) = _
        rw [hSubB]
      have hValBG : Payment.validate (G.toExperiment.offer b 0).pay =
          some (G.toExperiment.offer b 0).pay.toStatement := by
        rw [hOffB0]; exact hGValStar
      have hPubGEq : publicPaymentOfValidated (G.toExperiment.offer b 0).pay _ hValBG = pubG := by
        unfold pubG
        revert hValBG
        rw [hOffB0]
        intro hValBG
        rfl
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l
        by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := hStepDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        have hAmt : 1000000000 = depositAmt1000.val * (VaultCustodySpec.native (p := p) vaultKey).unitScale := by
          change 1000000000 = 1000 * 1000000; omega
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, hAmt⟩
      have hStep1 : AuthenticatedHistoryW24 G.toExperiment (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryW24.deposit (E := G.toExperiment) (spec := .native vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          (.nil W.noCk0 W.emptyLanes0) hStepDep hDepLink
        rw [hLanes0] at h0
        exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := hStepCkExec
        exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryW24 G.toExperiment (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := hStepWdExec
        exact ⟨exec, W.wdMatch exec⟩
      have hExecAuthG : Asq2ExecutedCallAuth24 G.toExperiment b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun exec ver acc vec c hVerIdx hFwd _ hRun hDeref hVerAt _ => ?_⟩
        obtain ⟨hK, hA⟩ := W.wdForward exec ver acc vec hVerIdx hFwd hRun
        have hInvOn : InvokedOn (cpi b q).1 (cpi b q).2 q c := by
          change InvokedOn W.verKey W.verAccounts q c
          exact ⟨vec, hK ▸ hA ▸ hRun, hDeref, hK ▸ hA ▸ hVerAt⟩
        obtain ⟨i', hMt, _, hRecTr⟩ := rtExec.matchesCall_and_recorded_of_spend CG.asks hQMem hInvOn
        have hi' : i' = 0 := Subsingleton.elim i' 0
        subst hi'
        exact ⟨hMt, hRecTr⟩
      have hStep3 := AuthenticatedHistoryW24.spend hStep2 hStepWd hSpendLink hExecAuthG hValBG
      rw [hPubGEq] at hStep3
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hStep3⟩
    · have hRunB : G.toExperiment.run b = ⟨s0, s0, []⟩ := ite_eq_right hOn
      have hEvB : eventsG b = [] := ite_eq_right hOn
      have hOnF : (F.out b).1 ≠ trVis := hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOnF]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil W.noCk0 W.emptyLanes0⟩
  have ctxG : OrderedNoteContext sparseLedgerMeter G.toExperiment (.native vaultKey) masterKey eventsG offers (2 ^ 96 - 4096) 4096 :=
    { authHistory := hAuthHistG
      chargeLe := fun b => by
        by_cases hOn : (G.toExperiment.out b).1 = trVis
        · rw [show eventsG b = evsGCommitted from ite_eq_left hOn]
          exact charge24_le_of_3event modelPoseidon24Ops 0 W.depOwner depositAmt1000 W.depAsset W.depSalt
            laneLeaves hSmall 0 pubG (derivedExtW G.toExperiment b (offers b))
        · rw [show eventsG b = [] from ite_eq_right hOn, charge24_empty]
          omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid G.toExperiment trVis W.trVisNe CG.asks eventsG (fun b => derivedExtW G.toExperiment b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  have hB6Exec := V2.Funds12.v2_theoremB6_pin5_postGenesis G rtExec ctxG CG hPaidG pre cr
  have hB6ExecL := V2.Funds12.v2_theoremB6_pin5_level_postGenesis G rtExec ctxG CG hPaidG preL crL
  have hNonConst : ∃ p₁ p₂ view,
      ((F.build p₁).submit view 0).pay.transfer ≠ ((F.build p₂).submit view 0).pay.transfer ∧
      ((F.build p₁).submit view 0).pay.amount ≠ ((F.build p₂).submit view 0).pay.amount ∧
      ((F.build p₁).submit view 0).pay.fee ≠ ((F.build p₂).submit view 0).pay.fee ∧
      ((F.build p₁).submit view 0).pay.recipient ≠ ((F.build p₂).submit view 0).pay.recipient := by
    obtain ⟨p₁, p₂, hk, ha, hf, hr⟩ := adaptivePay_nonconstant
    have hNilNe : ([] : Trace) ≠ trVis := W.trVisNe.symm
    refine ⟨p₁, p₂, ([], []), ?_, ?_, ?_, ?_⟩
    · simp only [F, adaptiveBuild, hNilNe, ↓reduceIte]; exact hk
    · simp only [F, adaptiveBuild, hNilNe, ↓reduceIte]; exact ha
    · simp only [F, adaptiveBuild, hNilNe, ↓reduceIte]; exact hf
    · simp only [F, adaptiveBuild, hNilNe, ↓reduceIte]; exact hr
  let aSample : Sample R 1 Qpriv := (r0, x0, w0)
  have hSupp : aSample ∈ F.law.support := by
    unfold Experiment.law
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨r0, hr0, ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨x0, V2.ZK.mem_support_uniformOfFintype x0, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w0, V2.ZK.mem_support_uniformOfFintype w0, rfl⟩
  have hRunA : F.run aSample = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
    ite_eq_left hOut0
  have hSpentS3 : Spent p s3 (ident q) := by
    have hNd := hB6.a5.noDoubleSpend aSample
    have hQMem : q ∈ F.spends aSample := by
      unfold Experiment.spends; rw [hRunA]; simp [V2.Funds10.logOf, V2.Funds10.queries]
    have hOcc := (hNd.2.2 q hQMem).2
    rw [hRunA] at hOcc
    exact hOcc
  have hPaidPos : 0 < paid q.withdrawal := by
    obtain ⟨wdPlan, hWdEq, _, hAmtEq⟩ := W.qWdNative
    simp [paid, hWdEq, hAmtEq]
  have hFeePos : 0 < paid q.fee := by
    obtain ⟨feePlan, hFeeEq, _, hAmtEq⟩ := W.qFeeNative
    simp [paid, hFeeEq, hAmtEq]
  have hChronoLt : V2.Campaign.mass F.law (chronoFailure F (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37 := by
    have hB := hB6.a5.chronoConservation
    rw [Nat.sub_add_cancel (by omega : 4096 ≤ 2 ^ 96)] at hB
    exact hB.trans_lt chrono_bound_q96_k1_lt
  have hConcreteReplay : ∀ (aReplay : Slice AspisV2Pool.solana_account_info.AccountInfo) (m : AspisV2Pool.solana_account_info.AccountInfo),
      AccountsMatchState24 cb cl s3 aReplay →
      Slice.index_usize aReplay 0#usize = .ok m →
      m.key = q.master →
      AspisV2Pool.processor.process_instruction p aReplay W.ixWd ≠ .ok (.Ok ()) := by
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m0, marker, payer, system, w', f', nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact (by
        have hDisp := V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ hProcWd
        have hRoute := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ hDisp.2.1 hDisp.2.2
        rw [W.wdMagic] at hRoute
        obtain ⟨clk', r', ⟨⟩, hClk', hR', hTerm⟩ := hRoute
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.1.symm.trans hClk'))
        cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hR'))
        exact hTerm)
    obtain ⟨he, _⟩ := W.wdLink n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
      m0 marker payer system w' f' nf serial len ret bytes root idx calls
    cases he
    obtain ⟨hN, hReqB, _, _, _, _, _, hDecReq, _, _, _, _, _, _, _, _, _, _, _, hNf, hSer, _, _, _, _, _⟩ := calls
    intro aReplay m hEntR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR W.wdMagic hN hReqB hDecReq hNf hSer hMR hMasterR
  refine ⟨F, cpi, events, offers, rfl, hNonConst, hSupp, by rw [hRunA], hProcDep, hProcCk, hProcWd,
    W.cash0, W.cash1, W.cash3, W.recipientPaid, hPaidPos, hFeePos, hSpentS3, hConcreteReplay, ?_, ?_,
    hB6, hB6L, hChronoLt, hA5Exec, ⟨eventsG, hB6Exec, hB6ExecL⟩⟩
  · intro aReplay ixReplay n reqBytes req nf m hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
    exact duplicate_nullifier_rejected_by_process_instruction sdk hSpentS3
      hEntR hMagR hNR hSliceR hDecR hNfR hEncR hMR hMasterR
  · intro s4 qReplay hIdentEq
    exact duplicate_nullifier_rejected_by_processAtW24 sdk (hIdentEq.symm ▸ hSpentS3)

/-- **Genesis-initialised non-vacuity instantiation of all four `FUNDS17` headline theorems
(`v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`)**:
reuses the same native-SOL three-step witness structure `W` (backed by the signed devnet and
LiteSVM payouts under the owner's 18 Dec 2026 decision) prepended with a real `As2iGenesis24`
step `sPre → s0`, deriving `vaultEq`, `valid`, `inv0`, `NoPoolCheckpointsAt24`,
`EmptyPoolLanesAt24`, canonical `cpi`, and `AcceptedW24On` rather than passing them to the
four headline theorems. -/
theorem nonvacuity_v2_theoremB6_pin5_genesis
    {R I V : Type}
    {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent : solana_rent.Rent}
    {sPre s0 s1 s2 s3 : V2.Funds5P.State} {q : Query}
    {payOffer : Payment.Public} {envOffer : Envelope} {proofOffer : V2.Sound.RO.Exchange.Bytes}
    {trFull trVis : Trace}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (valloc : VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : sysvarLivenessRow clk rent)
    (E0 : Experiment R I V 1 1 Qpriv 1)
    (C0 : E0.Coupling)
    (r0 : R) (x0 : Keys 1) (w0 : Words Qpriv)
    (hOut0 : (E0.out (r0, x0, w0)).1 = trVis)
    (g : As2iGenesis24 p sys (.native vaultKey) ⟨vaultKey, true⟩ cb cl sPre s0)
    (W : NativeThreeStepOnWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer trFull trVis)
    (hUniqueCpi : ∀ id acc, AcceptedW24On p q id acc → id = W.verKey ∧ acc = W.verAccounts)
    (meter : Meter 1 1 1 (Live.Tape Npriv Qpriv))
    (U : ℕ)
    (hPaid : wireAccounted E0.schedule (adaptiveBuild E0.build trVis payOffer envOffer proofOffer) meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter)
    (preL : OwnerNfPreLevel meter) (crL : NullifierCRLevel meter) :
    ∃ (G : ExecutedExperiment R I V 1 1 Qpriv 1)
      (hPid : G.pool.pid = p)
      (rtGen : GenesisExecutedVisibleRuntime G (hPid ▸ VaultCustodySpec.native vaultKey))
      (eventsG : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 1)),
      let spec : VaultCustodySpec G.pool.pid := hPid ▸ VaultCustodySpec.native vaultKey
      0 < paid q.withdrawal ∧
      0 < paid q.fee ∧
      TheoremA5Result G.toExperiment spec eventsG offers (2 ^ 96 - 4096) 4096 ∧
      TheoremA5CallResult G.toExperiment spec rtGen.cpi ∧
      TheoremB6Result12 G.toExperiment spec rtGen.cpi eventsG offers (2 ^ 96 - 4096) 4096 U ∧
      TheoremB6LevelResult12 G.toExperiment spec rtGen.cpi eventsG offers (2 ^ 96 - 4096) 4096 U := by
  have hProcDep : AspisV2Pool.processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) :=
    process_instruction_as2d height clear sysvar W.depLen W.depMagic W.depCall
  have hProcCk : AspisV2Pool.processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) :=
    process_instruction_as2c height clear sysvar W.ckLen W.ckMagic W.ckCall
  have hProcWd : AspisV2Pool.processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) :=
    process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall
  have hStepDep : processAtPhysicalW24 p sys (.native vaultKey) cb cl s0 s1 (.deposit 1000000000) := by
    refine ⟨W.aDep, W.ixDep, hProcDep, W.depEntry, ?_⟩
    rw [W.depMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.depLink
  have hStepCk : processAtPhysicalW24 p sys (.native vaultKey) cb cl s1 s2 .checkpoint := by
    refine ⟨W.aCk, W.ixCk, hProcCk, W.ckEntry, ?_⟩
    rw [W.ckMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.ckLink
  have hStepWd : processAtPhysicalW24 p sys (.native vaultKey) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd, hProcWd, W.wdEntry, ?_⟩
    rw [W.wdMagic]; intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  have hPhys3 : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s3
      [.deposit 1000000000, .checkpoint, .spend q] :=
    .poolRoot hStepDep (.poolRoot hStepCk (.poolRoot hStepWd (.nil s3)))
  let F : Experiment R I V 1 1 Qpriv 1 :=
    { E0 with
      pool := ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩
      build := adaptiveBuild E0.build trVis payOffer envOffer proofOffer
      execution := fun out =>
        if out.1 = trVis then ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩
        else ⟨s0, s0, []⟩ }
  have CF : F.Coupling :=
    ⟨C0.honest, ⟨rfl, C0.model.seedLaw, C0.model.seedEntropy, C0.model.rustMasked⟩, C0.marginal, C0.asks⟩
  let cpi : CpiMap R 1 Qpriv := fun _ _ => (W.verKey, W.verAccounts)
  have hSpendF : ∀ b q', q' ∈ F.spends b → (F.out b).1 = trVis ∧ q' = q := by
    intro b q' hMem
    unfold Experiment.spends Experiment.run at hMem
    change q' ∈ V2.Funds10.logOf (if (F.out b).1 = trVis then
      (⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ : Execution)
      else ⟨s0, s0, []⟩).events at hMem
    split_ifs at hMem with hOn
    · exact ⟨hOn, by simpa [V2.Funds10.logOf, V2.Funds10.queries] using hMem⟩
    · simp [V2.Funds10.logOf] at hMem
  have hOfferOn : ∀ b, (F.out b).1 = trVis →
      (F.offer b 0).pay = payOffer ∧ (F.offer b 0).env = envOffer ∧ (F.offer b 0).proof = proofOffer := by
    intro b hOn
    have hProj : (projectView (F.out b)).1 = trVis := hOn
    simp [Experiment.offer, Experiment.plan, F, adaptiveBuild, hProj]
  have hHistF : ∀ b, PhysicalHistoryW24 F.pool.pid F.pool.sys (.native vaultKey) F.pool.cb F.pool.cl
      (F.run b).initial (F.run b).final (F.run b).events := by
    intro b
    change PhysicalHistoryW24 p sys (.native vaultKey) cb cl
      (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
      (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).final
      (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).events
    split_ifs
    · exact hPhys3
    · exact .nil s0
  have rtVis : VisibleRuntimeOn F (.native vaultKey) cpi :=
    { vaultEq := rfl
      valid := trivial
      inv0 := fun b => by
        change ((if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial
          vaultKey).copied_owner = p
        split_ifs <;> exact as2i_genesis_derives_inv0 sdk g
      sdk := sdk
      alloc := valloc
      history := hHistF
      acceptedOn := fun b q' hq' => by
        obtain ⟨_, rfl⟩ := hSpendF b q' hq'; exact W.acceptedOn
      replayVisible := fun b q' hq' c hinv hact => by
        obtain ⟨hOn, rfl⟩ := hSpendF b q' hq'
        obtain ⟨hCaller, hBytes, hLogVis⟩ := W.replayVisibleOn c hinv hact
        obtain ⟨hPayEq, hEnvEq, hProofEq⟩ := hOfferOn b hOn
        refine ⟨0, ?_, hOn.symm ▸ hLogVis⟩
        unfold Experiment.matchesCall; dsimp only
        rw [hPayEq, hEnvEq, hProofEq]; exact ⟨hCaller, hBytes, W.payValid⟩ }
  obtain ⟨rtExec, _, _, _, _, hOfferAgree, _⟩ := executedGame_of_visibleRuntimeOn rtVis CF
  let G := executedOfVisible F cpi
  let CG : G.toExperiment.Coupling := executedOfVisible_coupling F cpi CF
  have hPaidG : wireAccounted G.schedule G.build meter U :=
    wireAccounted_of_offerAgree (build₁ := F.build) (build₂ := G.build) (fun _ => rfl) (fun _ => rfl)
      (fun pub v i => ⟨(hOfferAgree pub v i).1.symm, (hOfferAgree pub v i).2.2.symm⟩) hPaid
  have hGenG : ∀ b, ∃ sPre',
      As2iGenesis24 G.pool.pid G.pool.sys (.native vaultKey) G.pool.vault G.pool.cb G.pool.cl
        sPre' (G.toExperiment.run b).initial := by
    intro b
    refine ⟨sPre, ?_⟩
    have hInit : (G.toExperiment.run b).initial = s0 := by
      change (if (F.out b).1 = trVis then (⟨s0, s3, _⟩ : Execution) else ⟨s0, s0, []⟩).initial = s0
      split_ifs <;> rfl
    rw [hInit]; exact g
  have hCpiEq : ∀ b q', (hq' : q' ∈ G.toExperiment.spends b) →
      cpiOfGenesis G.toExperiment sdk hGenG hHistF b q' = (W.verKey, W.verAccounts) := by
    intro b q' hq'
    obtain ⟨_, hqEq⟩ := hSpendF b q' hq'
    subst q'
    have hAcc := acceptedW24On_of_genesis_history G.toExperiment sdk hGenG hHistF b q hq'
    obtain ⟨h1, h2⟩ := hUniqueCpi _ _ hAcc
    exact Prod.ext h1 h2
  have rtGen : GenesisExecutedVisibleRuntime G (.native vaultKey) :=
    { sdk := sdk
      alloc := valloc
      genesis := hGenG
      history := hHistF
      roLoggedVisible := fun b q' hq' c hc => by
        have hEq := hCpiEq b q' hq'
        rw [hEq] at hc
        exact (rtExec.acceptedVisibleRO b q' hq').2 c hc
      submittedOfSpend := fun b q' hq' => by
        have hEq := hCpiEq b q' hq'
        dsimp only
        rw [hEq]
        exact rtExec.submittedOfSpend b q' hq' }
  obtain ⟨cStar, hInvStar, _⟩ := invokedOn_of_acceptedOn W.acceptedOn
  have hGValStar : Payment.validate (offerOfCall cStar).pay =
      some (offerOfCall cStar).pay.toStatement := by
    have hRun0 : G.toExperiment.run (r0, x0, w0) = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
      ite_eq_left hOut0
    have hMem0 : q ∈ G.toExperiment.spends (r0, x0, w0) := by
      unfold Experiment.spends; rw [hRun0]; simp [V2.Funds10.logOf, V2.Funds10.queries]
    have hSub0 : G.submittedCalls (publish G.schedule x0) (projectView (G.toExperiment.out (r0, x0, w0))) 0 = some cStar := by
      obtain ⟨i0, c0, hinv0, hs0⟩ := rtExec.submittedOfSpend (r0, x0, w0) q hMem0
      have hi0 : i0 = 0 := Subsingleton.elim i0 0
      have hc0 : c0 = cStar := invokedOn_unique hinv0 hInvStar
      subst hi0; subst hc0; exact hs0
    have hOff0 : G.toExperiment.offer (r0, x0, w0) 0 = offerOfCall cStar := by
      change (match G.submittedCalls (publish G.schedule x0) (projectView (G.toExperiment.out (r0, x0, w0))) 0 with
        | some c => offerOfCall c | none => _) = _
      rw [hSub0]
    obtain ⟨i', hmt', _, _⟩ := rtExec.matchesCall_and_recorded_of_spend CG.asks hMem0 hInvStar
    have hi' : i' = 0 := Subsingleton.elim i' 0
    rw [hi'] at hmt'; unfold Experiment.matchesCall at hmt'; rw [hOff0] at hmt'
    exact hmt'.2.2
  let laneLeaves : Fin 8 → List Digest24 :=
    singleDepositLanes24 W.depOwner depositAmt1000 W.depAsset W.depSalt
  let pubG : PublicPayment24 := publicPaymentOfValidated (offerOfCall cStar).pay _ hGValStar
  let evsGCommitted : List LedgerEvent24 :=
    [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves, .terminal 0 pubG]
  let eventsG : Sample R 1 Qpriv → List LedgerEvent24 :=
    fun b => if (G.toExperiment.out b).1 = trVis then evsGCommitted else []
  let offers : Sample R 1 Qpriv → Nat → Option (Fin 1) :=
    fun b idx => if (F.out b).1 = trVis ∧ idx = 2 then some 0 else none
  have hStepDepExec := as2d_execution_of_processAtPhysicalW24 hStepDep
  have hStepCkExec := as2c_execution_of_processAtPhysicalW24 hStepCk
  have hStepWdExec := asq2_execution_of_processAtPhysicalW24 sdk hStepWd
  have hAuthHistPost : ∀ b, ∃ lanes cks,
      AuthenticatedHistoryPostW24 G.toExperiment (.native vaultKey) masterKey b
        (G.toExperiment.run b).initial (G.toExperiment.run b).final
        lanes cks (G.toExperiment.run b).events (eventsG b) (offers b) := by
    intro b
    by_cases hOn : (G.toExperiment.out b).1 = trVis
    · have hRunB : G.toExperiment.run b = ⟨s0, s3, [.deposit 1000000000, .checkpoint, .spend q]⟩ :=
        ite_eq_left hOn
      have hEvB : eventsG b = evsGCommitted := ite_eq_left hOn
      have hOnF : (F.out b).1 = trVis := hOn
      have hOffB : offers b = (fun idx => if idx = 2 then some 0 else none) := by
        funext idx; simp [offers, hOnF]
      have hQMem : q ∈ G.toExperiment.spends b := by
        unfold Experiment.spends; rw [hRunB]; simp [V2.Funds10.logOf, V2.Funds10.queries]
      obtain ⟨i, hAuthI⟩ := rtExec.authorised_of_spend CG.asks b q hQMem
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hAuth0 : G.toExperiment.authorised b q 0 := hi0 ▸ hAuthI
      have hSubB : G.submittedCalls (publish G.schedule b.2.1) (projectView (G.toExperiment.out b)) 0 = some cStar := by
        obtain ⟨i0, c0, hinv0, hs0⟩ := rtExec.submittedOfSpend b q hQMem
        have hi0' : i0 = 0 := Subsingleton.elim i0 0
        have hc0 : c0 = cStar := invokedOn_unique hinv0 hInvStar
        subst hi0'; subst hc0; exact hs0
      have hOffB0 : G.toExperiment.offer b 0 = offerOfCall cStar := by
        change (match G.submittedCalls (publish G.schedule b.2.1) (projectView (G.toExperiment.out b)) 0 with
          | some c => offerOfCall c | none => _) = _
        rw [hSubB]
      have hValBG : Payment.validate (G.toExperiment.offer b 0).pay =
          some (G.toExperiment.offer b 0).pay.toStatement := by
        rw [hOffB0]; exact hGValStar
      have hPubGEq : publicPaymentOfValidated (G.toExperiment.offer b 0).pay _ hValBG = pubG := by
        unfold pubG; revert hValBG; rw [hOffB0]; intro _; rfl
      have hLanes0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
          ([] ++ [pairLeafCompress24 modelPoseidon24Ops
            (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
            zeroDigest24 false]) = laneLeaves := by
        funext l; by_cases hl : l = 0
        · subst hl; simp [laneLeaves, singleDepositLanes24]
        · simp [laneLeaves, singleDepositLanes24, hl]
      have hDepLink : As2dDepositLink24 (p := p) (.native vaultKey) cb cl masterKey s0 s1 1000000000
          0 W.depOwner depositAmt1000 W.depAsset W.depSalt := by
        obtain ⟨exec⟩ := hStepDepExec
        obtain ⟨hMKey, hL, hA, hO, hAsset, hSalt⟩ := W.depMatch exec
        exact ⟨exec, hMKey, hL, hA, hO, hAsset, hSalt, by change 1000000000 = 1000 * 1000000; omega⟩
      have hStep1 : AuthenticatedHistoryPostW24 G.toExperiment (.native vaultKey) masterKey b s0 s1
          laneLeaves [] [.deposit 1000000000]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt] (fun _ => none) := by
        have h0 := AuthenticatedHistoryPostW24.deposit (E := G.toExperiment)
          (spec := VaultCustodySpec.native (p := G.toExperiment.pool.pid) vaultKey)
          (masterKey := masterKey) (sSample := b) (sInit := s0)
          (laneId := 0) (owner := W.depOwner) (val := depositAmt1000) (assetId := W.depAsset) (salt := W.depSalt)
          .nil hStepDep hDepLink
        rw [hLanes0] at h0; exact h0
      have hCkLink : As2cCheckpointLink24 p cb cl masterKey s1 s2 := by
        obtain ⟨exec⟩ := hStepCkExec; exact ⟨exec, W.ckMatch exec⟩
      have hStep2 : AuthenticatedHistoryPostW24 G.toExperiment (.native vaultKey) masterKey b s0 s2
          laneLeaves [laneLeaves] [.deposit 1000000000, .checkpoint]
          [.deposit 0 W.depOwner depositAmt1000 W.depAsset W.depSalt, .checkpoint laneLeaves] (fun _ => none) :=
        .checkpoint hStep1 hStepCk hCkLink
      have hSpendLink : Asq2SpendLink24 p cb cl s2 s3 q 0 := by
        obtain ⟨exec⟩ := hStepWdExec; exact ⟨exec, W.wdMatch exec⟩
      have hExecAuthG : Asq2ExecutedCallAuth24 G.toExperiment b s2 s3 q 0 := by
        refine ⟨hQMem, hAuth0.2.1, fun exec ver acc vec c hVerIdx hFwd _ hRun hDeref hVerAt _ => ?_⟩
        obtain ⟨hK, hA⟩ := W.wdForward exec ver acc vec hVerIdx hFwd hRun
        have hInvOn : InvokedOn (cpi b q).1 (cpi b q).2 q c := by
          change InvokedOn W.verKey W.verAccounts q c
          exact ⟨vec, hK ▸ hA ▸ hRun, hDeref, hK ▸ hA ▸ hVerAt⟩
        obtain ⟨i', hMt, _, hRecTr⟩ := rtExec.matchesCall_and_recorded_of_spend CG.asks hQMem hInvOn
        have hi' : i' = 0 := Subsingleton.elim i' 0; subst hi'; exact ⟨hMt, hRecTr⟩
      have hStep3 := AuthenticatedHistoryPostW24.spend hStep2 hStepWd hSpendLink hExecAuthG hValBG
      rw [hPubGEq] at hStep3
      exact ⟨_, _, by rw [hRunB, hEvB, hOffB]; exact hStep3⟩
    · have hRunB : G.toExperiment.run b = ⟨s0, s0, []⟩ := ite_eq_right hOn
      have hEvB : eventsG b = [] := ite_eq_right hOn
      have hOnF : (F.out b).1 ≠ trVis := hOn
      have hOffB : offers b = (fun _ => none) := by funext idx; simp [offers, hOnF]
      exact ⟨fun _ => [], [], by rw [hRunB, hEvB, hOffB]; exact .nil⟩
  have hSmall : ∀ l : Fin 8, laneLeaves l = [] ∨ ∃ lf, laneLeaves l = [lf] := by
    intro l; by_cases hl : l = 0
    · exact Or.inr ⟨pairLeafCompress24 modelPoseidon24Ops
        (modelPoseidon24Ops.noteCommitment W.depOwner (depositAmt1000.val : M24) W.depAsset W.depSalt)
        zeroDigest24 false, by simp [laneLeaves, singleDepositLanes24, hl]⟩
    · exact Or.inl (by simp [laneLeaves, singleDepositLanes24, hl])
  have ctxGen : GenesisOrderedNoteContext sparseLedgerMeter G.toExperiment (.native vaultKey) masterKey eventsG offers (2 ^ 96 - 4096) 4096 :=
    { postAuthHistory := hAuthHistPost
      chargeLe := fun b => by
        by_cases hOn : (G.toExperiment.out b).1 = trVis
        · rw [show eventsG b = evsGCommitted from ite_eq_left hOn]
          exact charge24_le_of_3event modelPoseidon24Ops 0 W.depOwner depositAmt1000 W.depAsset W.depSalt
            laneLeaves hSmall 0 pubG (derivedExtW G.toExperiment b (offers b))
        · rw [show eventsG b = [] from ite_eq_right hOn, charge24_empty]; omega
      poseidon2 := sparseLedgerMeter_game modelPoseidon24Ops
      paid := sparse_paid G.toExperiment trVis W.trVisNe CG.asks eventsG (fun b => derivedExtW G.toExperiment b (offers b))
          (fun b hNe => ite_eq_right hNe) (by omega) }
  have rtTrace : GenesisExecutedTraceRuntime G (.native vaultKey) :=
    rtGen.toGenesisExecutedTraceRuntime CG.asks
  have rtPhys : GenesisExecutedPhysicalRuntime G.toExperiment (.native vaultKey) :=
    { sdk := rtTrace.sdk
      alloc := rtTrace.alloc
      genesis := rtTrace.genesis
      history := rtTrace.history
      roLogged := rtTrace.roLogged }
  have hA5 := V2.Funds12.v2_theoremA5_pin5 G rtTrace ctxGen
  have hA5Call := V2.Funds12.v2_theoremA5_pin5_call G.toExperiment rtPhys
  have hB6 := V2.Funds12.v2_theoremB6_pin5 G rtGen ctxGen CG hPaidG pre cr
  have hB6L := V2.Funds12.v2_theoremB6_pin5_level G rtGen ctxGen CG hPaidG preL crL
  have hPaidPos : 0 < paid q.withdrawal := by
    obtain ⟨wdPlan, hWdEq, _, hAmtEq⟩ := W.qWdNative; simp [paid, hWdEq, hAmtEq]
  have hFeePos : 0 < paid q.fee := by
    obtain ⟨feePlan, hFeeEq, _, hAmtEq⟩ := W.qFeeNative; simp [paid, hFeeEq, hAmtEq]
  exact ⟨G, rfl, rtGen, eventsG, offers, hPaidPos, hFeePos, hA5, hA5Call, hB6, hB6L⟩

end AdaptiveVariableWitness

#print axioms signedInvocationOn
#print axioms invokedOn_eq_signed
#print axioms jointWithdrawal_no_twoSlice
#print axioms adaptivePay_nonconstant
#print axioms nonvacuity_v2_theoremA5_pin5_funds12
#print axioms nonvacuity_v2_theoremB6_pin5_adaptive_variable
#print axioms nonvacuity_v2_theoremB6_pin5_genesis

end V2.Funds12.Step3Discharge
