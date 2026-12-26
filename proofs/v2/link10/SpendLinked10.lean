import SatisfierSpend10
import compose6.Withdrawal
import funds12.CpiContext

/-! # CP10LINK: the two instance premises of `SatisfierSpend10.spend_security`

`spend_security` took `hist : HistoryW24 ... [spend (withdrawal acc)]` and
`vis : Linked.Withdrawal.VisibleAt` on the executed CPI context. This module derives both for the pinned Step 3 withdrawal from
`Capture.jointWithdrawalClosed` (compose6) and `Capture.all_requests` (compose5), in the one
environment that contains the cone (`SatisfierSpend10`) and the pre-unification COMPOSE5/6 records
(see `docs/v2-128/CP10LINK.md`, section 2, for provenance). -/

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace V2.ClientProof.SpendLinked10
open V2.Compose V2.Sound.IOP V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting
open Aeneas Aeneas.Std AspisV2 AspisV2.aspis_statement.pool_v1.f5w24_types
  AspisV2.aspis_statement.pool_v1.f5w24_terminal

/-! ### The payment and envelope of `Linked.Withdrawal.trial` against the Step 3 fixture

`Linked.pay` and `fixturePay` are two encodings of the recorded payment. They are not equal as
structures: `Linked.pay.frontier j = 0` for `j >= 20` while `fixturePay.frontier j` reads
`Payment.emptyRoots` there. `CommonCaller` reads the frontier and the afterstate only below 20
(`publicBytes` through `Fin (20*10)`, `StatementMatch` through `Fin 20`), so we prove that
`CommonCaller` transfers. -/

theorem pay_split : Linked.pay =
    { fixturePay with frontier := Linked.pay.frontier, after := Linked.pay.after } := by
  unfold Linked.pay fixturePay
  simp only [Payment.Public.mk.injEq, Prover7.Withdrawal.statement, Payment.Statement.mk.injEq, and_true]
  repeat' refine And.intro ?_ ?_
  all_goals first | rfl | trivial

theorem envelope_eq : Linked.envelope = fixtureEnv := by
  unfold Linked.envelope fixtureEnv
  simp only [V2.Sound.RO.Exchange.Strict.Run.Envelope.mk.injEq]
  refine ⟨rfl, ?_, trivial⟩
  funext i; fin_cases i <;> rfl


theorem front_agree : ∀ j, j < 20 → Linked.pay.frontier j = fixturePay.frontier j := by
  intro j hj
  interval_cases j <;> (funext i; fin_cases i <;> rfl)

theorem after_agree : ∀ j, j < 20 → Linked.pay.after j = fixturePay.after j := by
  intro j hj
  interval_cases j <;> (funext i; fin_cases i <;> rfl)

theorem state_congr (n : ℕ) (root : Payment.Digest) (g h : ℕ → Payment.Digest)
    (e : ∀ j, j < 20 → g j = h j) :
    V2.Sound.RO.Exchange.Strict.Run.state n root g = V2.Sound.RO.Exchange.Strict.Run.state n root h := by
  unfold V2.Sound.RO.Exchange.Strict.Run.state
  congr 2
  funext i
  simp only
  rw [e _ (Fin.isLt _)]

theorem publicBytes_fa (u : Payment.Public) (v : V2.Sound.RO.Exchange.Strict.Run.Envelope)
    (f a : ℕ → Payment.Digest)
    (hf : ∀ j, j < 20 → f j = u.frontier j) (ha : ∀ j, j < 20 → a j = u.after j) :
    V2.Sound.RO.Exchange.Strict.Run.publicBytes { u with frontier := f, after := a } v =
      V2.Sound.RO.Exchange.Strict.Run.publicBytes u v := by
  unfold V2.Sound.RO.Exchange.Strict.Run.publicBytes
  dsimp only
  rw [state_congr _ _ _ _ hf, state_congr _ _ _ _ ha]
  rfl


theorem match_fa (pub : PairForestTerminalStatement24)
    (u : Payment.Public) (f a : ℕ → Payment.Digest)
    (hf : ∀ j, j < 20 → f j = u.frontier j) (ha : ∀ j, j < 20 → a j = u.after j)
    (h : V2.Refine.OnlineProof.StatementMatch pub u.toStatement) :
    V2.Refine.OnlineProof.StatementMatch pub ({ u with frontier := f, after := a } : Payment.Public).toStatement := by
  obtain ⟨pv, ai, nr, fr, af⟩ := h
  refine ⟨pv, ai, nr, fun j => ?_, fun j => ?_⟩
  · obtain ⟨x, hx, hm⟩ := fr j
    refine ⟨x, hx, ?_⟩
    show V2.Refine.OnlineProof.DigestM31Match x (f j.val)
    rw [hf _ (by omega)]
    exact hm
  · obtain ⟨x, hx, hm⟩ := af j
    refine ⟨x, hx, ?_⟩
    show V2.Refine.OnlineProof.DigestM31Match x (a j.val)
    rw [ha _ (by omega)]
    exact hm

theorem commonCaller_link {pub : PairForestTerminalStatement24}
    {o : Option AspisV2.aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices}
    (h : V2.Refine.Iff.CommonCaller pub o fixturePay fixtureEnv) :
    V2.Refine.Iff.CommonCaller pub o Linked.pay Linked.envelope := by
  have hf := front_agree
  have ha := after_agree
  rw [envelope_eq, pay_split]
  obtain ⟨hb, hv, hm⟩ := h
  refine ⟨?_, hv, ?_⟩
  · rw [publicBytes_fa _ _ _ _ hf ha]
    exact hb
  · exact match_fa pub fixturePay _ _ hf ha hm


/-! ### The Step 3 record

The hypotheses of `jointWithdrawalClosed` are the named Step 3 liveness rows and the SDK rows.
UNIFY10: there is no `TwoSliceAgreement` premise. The executed-CPI context `(id, accounts)` of the
signed call is read off `jointWithdrawalClosed`, and `funds12.CpiContext.invokedOn_unique`
(two executed calls on the same accounts and request are equal, proved from the unified
`AspisV2/Funs.lean` translation) supplies the uniqueness that `TwoSliceAgreement` stated. -/

section Step3
open V2.Compose.Step3.Capture V2.Compose.Step3.Linked.Withdrawal
open V2.Funds10 V2.Funds10.Sample V2.Funds5P V2.Funds2.RuntimeRows24 V2.Sound.RO.Exchange
open V2.Redirect2 V2.Campaign V2.Funds2.RuntimeRows24 V2.Compose.Step3

/-- The Pool of the capture, with the vault of the recorded accounts. -/
def stepPool {cb : PoolCellBytes24} {cl : PoolCellLamports24} (s : PoolPubkeyBytesRow)
    (rb : PoolRefBytes24) : V2.Compose.Pool :=
  ⟨pk s program, keyAt s 6, cb, rb, cl, ⟨(V2.Compose.Step3.Capture.keys s).vault, false⟩⟩

theorem out_sublist {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1) (full z : Trace)
    (k : V2.Funds10.Sample.Keys) (s t : V2.Funds5P.State) (a : Sample R 1 Qpriv) :
    ((trial E full z k s t).out a).1.Sublist ((trial E full z k s t).trace a) :=
  List.take_sublist _ _

/-- What `spend_security` took as `hist` and `vis`, for the pinned withdrawal. -/
def LinkRecord {cb : PoolCellBytes24} {cl : PoolCellLamports24} (s : PoolPubkeyBytesRow)
    (rb : PoolRefBytes24) (sched : Schedule 1 1) (o0 : Offer)
    (t : V2.Funds5P.State) (full : Trace) : Prop :=
  HistoryW24 (stepPool (cb := cb) (cl := cl) s rb).pid (stepPool (cb := cb) (cl := cl) s rb).sys
      ⟨(V2.Compose.Step3.Capture.keys s).vault, false⟩ (stepPool (cb := cb) (cl := cl) s rb).cb
      (stepPool (cb := cb) (cl := cl) s rb).cl (V2.Compose.Step3.Capture.initial s) t
      [(SatisfierSpend10.D1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
        o0 full fixtureProofBytes).event] ∧
    ∃ (id : V2.Funds5.PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      V2.Compose.Linked.Withdrawal.VisibleAt
      (SatisfierSpend10.D1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
        o0 full fixtureProofBytes) id accounts fixtureProofBytes full

/-- The Step 3 record yields `hist` and `vis` for the pinned withdrawal, and the sample on
which the experiment `E1` settles it. -/
theorem link_record {cb : V2.Funds2.RuntimeRows24.PoolCellBytes24} {cl : V2.Funds2.RuntimeRows24.PoolCellLamports24}
    (s : V2.Funds2.RuntimeRows24.PoolPubkeyBytesRow) (h : V2.Compose.Step3.Capture.Handles cb cl) {rb : V2.Funds2.RuntimeRows24.PoolRefBytes24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent}
    (sched : Schedule 1 1) (o0 : Offer)
    (spec : V2.Refine.SHA (extendLog poolContinuation)) (alloc : V2.Refine.Rev.VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (env : Environment s h) (token : TokenCalls s h) (page : PageCalls s h) {seed}
    (creation : Creation s h rent seed) (calls : VerifierLiveness s h (verifierClock clk))
    (rc : RegistryAuthCalls s h)
    (live : clk.slot.val ≤ V2.Compose.Step3.Capture.payment.expiry_slot.val) :
    ∃ t full, LinkRecord (cb := cb) (cl := cl) s rb sched o0 t full ∧
      ∃ x ∈ (SatisfierSpend10.E1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
          o0 full fixtureProofBytes).law.support,
        (SatisfierSpend10.E1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
          o0 full fixtureProofBytes).run x =
          ⟨V2.Compose.Step3.Capture.initial s, t, [(SatisfierSpend10.D1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s)
            (V2.Compose.Step3.Capture.initial s) t o0 full fixtureProofBytes).event]⟩ := by
  obtain ⟨t, full, r, w, hsupp, htrace, hout, hrun, hm, hhist, hbef, haft, hmatch, hact, hrec,
    hnull, hinv, htwo, hexec, hauth, hadapt, hacc, hmid⟩ :=
    jointWithdrawalClosed (SatisfierSpend10.S1 (stepPool (cb := cb) (cl := cl) s rb) sched
      (V2.Compose.Step3.Capture.initial s) o0 [] fixtureProofBytes) s h spec alloc sdk clock env token page creation
      calls rc live
  have sub := out_sublist (placed (cb := cb) (cl := cl)
      (SatisfierSpend10.S1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.initial s) o0 []
        fixtureProofBytes) s rb) full frozenTrace (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
    (r, fun _ => V2.Compose.Step3.key, w)
  rw [hout, htrace] at sub
  have hist : HistoryW24 (pk s program) (keyAt s 6) ⟨(V2.Compose.Step3.Capture.keys s).vault, false⟩ cb cl (V2.Compose.Step3.Capture.initial s) t
      [Event.spend (withdrawal (V2.Compose.Step3.Capture.keys s))] := by
    have h2 := hhist
    rw [hrun] at h2
    exact h2
  obtain ⟨vid, vacc, hsigned, -⟩ := hexec
  have vis : ∃ (id : V2.Funds5.PK)
      (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo),
      V2.Compose.Linked.Withdrawal.VisibleAt
      (SatisfierSpend10.D1 (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t
        o0 full fixtureProofBytes) id accounts fixtureProofBytes full := by
    refine ⟨vid, vacc, extendLog poolContinuation, spec, ⟨signedCall, hsigned, hact⟩, fun c inv act => ?_⟩
    have same : c = signedCall := V2.Funds12.invokedOn_unique inv hsigned
    subst same
    have common : V2.Refine.Iff.CommonCaller signedCall.pub (some signedCall.slices) fixturePay
        fixtureEnv := fixture_commonCaller
    have proofEq : V2.Refine.bytes signedCall.proof.val = fixtureProofBytes := fixtureProof_bytes
    have seen := all_requests_at (c := signedCall) spec alloc
      (V2.Compose.Step3.Capture.agrees poolContinuation)
      V2.Compose.Step3.Capture.clean (V2.Compose.Step3.Capture.accepted alloc) common proofEq
    exact ⟨commonCaller_link common, proofEq,
      fun k hk => sub.subset (seen k hk)⟩
  refine ⟨t, full, ⟨hist, vis⟩, ?_⟩
  exact SatisfierSpend10.spend_reachable (stepPool (cb := cb) (cl := cl) s rb) sched (V2.Compose.Step3.Capture.keys s)
    (V2.Compose.Step3.Capture.initial s) t o0 full fixtureProofBytes w htrace

end Step3

/-! ### `spend_security` without `hist` and `vis`

The binder types are those of `SatisfierSpend10.spend_security`. -/

section Headline
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9 RealWallet10 RealWitness10
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open V2.Funds2.RuntimeRows24 (AdoptedV1SdkRows24)
open V2.Funds10 (HistoryW24)

/-- `spend_security` for the pinned Step 3 withdrawal. The pool history and the call-visibility
fact are derived from the Step 3 record; the wallet and runtime premises are those of
`spend_security`, and the Step 3 hypotheses are the rows of `jointWithdrawalClosed`; there is
no `TwoSliceAgreement` premise. `crypto` is required of the experiment at the final state and trace that the
record produces, whenever the record holds there. -/
theorem spend_security_linked {cb : V2.Funds2.RuntimeRows24.PoolCellBytes24} {cl : V2.Funds2.RuntimeRows24.PoolCellLamports24}
    (s : V2.Funds2.RuntimeRows24.PoolPubkeyBytesRow) (h : V2.Compose.Step3.Capture.Handles cb cl) {rb : V2.Funds2.RuntimeRows24.PoolRefBytes24}
    {clk : AspisV2Pool.solana_clock.Clock} {rent}
    (sched : Schedule 1 1) (o0 : Offer)
    (spec : V2.Refine.SHA (V2.Compose.Step3.Capture.extendLog V2.Compose.Step3.Capture.poolContinuation))
    (alloc : V2.Refine.Rev.VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (V2.Compose.Step3.Capture.pk s V2.Compose.Step3.Capture.program)
      (V2.Compose.Step3.Capture.keyAt s 6) cb rb cl)
    (clock : V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow clk rent)
    (env : V2.Compose.Step3.Capture.Environment s h)
    (token : V2.Compose.Step3.Capture.TokenCalls s h)
    (page : V2.Compose.Step3.Capture.PageCalls s h) {seed}
    (creation : V2.Compose.Step3.Capture.Creation s h rent seed)
    (calls : V2.Compose.Step3.Capture.VerifierLiveness s h
      (V2.Compose.Step3.Capture.verifierClock clk))
    (rc : V2.Compose.Step3.Capture.RegistryAuthCalls s h)
    (live : clk.slot.val ≤ V2.Compose.Step3.Capture.payment.expiry_slot.val)
    (crypto : ∀ t full, LinkRecord (cb := cb) (cl := cl) s rb sched o0 t full →
      (SatisfierSpend10.E1 (stepPool (cb := cb) (cl := cl) s rb) sched
        (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t o0 full
        fixtureProofBytes).GamesFor (SatisfierSpend10.D1 (stepPool (cb := cb) (cl := cl) s rb) sched
        (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t o0 full
        fixtureProofBytes).reduction)
    (lo hi : SharedLoPoints) (clo chi : AspisV2Client.f5w24_prover.SharedLoPoints)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (walloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (hash : AspisV2Client.f5w24_prover.Host) (otherOut : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected) :
    ∃ t full, LinkRecord (cb := cb) (cl := cl) s rb sched o0 t full ∧
      (SatisfierSpend10.E1 (stepPool (cb := cb) (cl := cl) s rb) sched
        (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t o0 full
        fixtureProofBytes).Security 256 := by
  obtain ⟨t, full, rec, -⟩ := link_record s h sched o0 spec alloc sdk clock env token page
    creation calls rc live
  exact ⟨t, full, rec, SatisfierSpend10.spend_security (stepPool (cb := cb) (cl := cl) s rb)
    sched (V2.Compose.Step3.Capture.keys s) (V2.Compose.Step3.Capture.initial s) t o0 full
    fixtureProofBytes sdk alloc rec.1 rec.2 (crypto t full rec) lo hi clo chi w walloc hash
    otherOut io mode⟩

end Headline

#print axioms pay_split
#print axioms envelope_eq
#print axioms commonCaller_link
#print axioms link_record
#print axioms spend_security_linked
end V2.ClientProof.SpendLinked10
