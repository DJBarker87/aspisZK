import fwd8.TopForward8

/-!
# Forward refinement composed with the scan-ordered scaled soundness bound (`fwd8.Compose8`)

`emitted_accepts_v8_library4` (in `TopForward8.lean`) proves that acceptance by the translated
verifier, together with a clean lifted log for an oracle trace that contains the verifier's calls,
yields scan-ordered scaled acceptance `orderedScaledOnlineAccepted` at the real geometry
`(v2Geometry, v2EquivFDec, v2PackingDec, v2ScaledLayout)`.  `orderedScaledOnlineExtractable` (in
`OrderedScaled.lean`) proves that scan-ordered scaled acceptance on a trace that is not
`uncovered` for the ordered book yields a valid witness.  This file joins the two.

1. `forward_extracts`: for every oracle answer sequence `y`, if the translated verifier accepts,
   `Payment.validate` accepts the public payment, the trace `byteRun u Q [] y` contains every
   verifier call with the digest the verifier read, and the trace is not `uncovered` for the
   ordered book, then a valid witness is extracted from the verifier's own scan-ordered attempt.
2. `forward_failure_uncovered`: the verifier-side failure event (acceptance without a valid
   witness) is contained in `uncovered`.
3. `forward_failure_bound`: the probability over `y` of that failure event is at most
   `Q * (factor * readLimit) + J Q`, the bound of `Exchange.reduction` for the ordered book.

The digest function `H` is linked to the opaque Aeneas `hashv` by the hypothesis `SHA H`, which
fixes `H`; the event in `forward_failure_bound` therefore contains the condition that the trace
answers agree with `H` on the verifier's keys.  See `REFINE8.md` for what this does and does not
establish.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

local notation "m" => Record.excluded

/-- The ordered book of `orderedScaledOnlineByteOracle` at the real V2 parameters. -/
abbrev orderedBook8 (pay : Payment.Public) :=
  Exchange.book v2Geometry v2Codes
    (scaledReadPrefix v2Geometry v2ScaledLayout
      (grouped (v2 v2EquivFDec) (Game v2Geometry m) (inRounds v2EquivFDec v2Geometry v2PackingDec))
      Exchange.Payload.decode
      (orderedScaledAux v2Geometry v2EquivFDec v2ScaledLayout pay.toStatement v2Codes
        (inRounds v2EquivFDec v2Geometry v2PackingDec)))

/-- Bad event of the byte-oracle reduction for the ordered book: no lifted log of the trace is
clean for the ordered book's fault predicate. -/
abbrev Uncovered8 (pay : Payment.Public) (u : Exchange.User) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Exchange.uncovered v2EquivFDec u v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
    (orderedBook8 pay) Q z

/-- A valid witness extracted from a scan-ordered scaled accepting attempt on trace `z` whose
query order is the verifier's line tuple `lines`. -/
def ExtractsAt (pay : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace)
    (x claims : Bytes) (lines : Fin 21 → Line₁) : Prop :=
  ∃ (l : List (Fin Q)) (log : Recorded z v2EquivFDec l)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec z log i).isSome)
    (leaves : Leaves Bytes) (stops : Stops),
    orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
      z log success leaves pay env x claims stops lines ∧
    let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec z log success leaves
    ∃ wit, extract v2Geometry m (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout z a).messages
      (allLeaves v2Geometry v2ScaledLayout.pathsLayout z (scaledClaim v2Geometry v2ScaledLayout z a))) a.w v2Scan
      Payment.perm (Payment.relation pay.toStatement v2Geometry) = some wit ∧
      Valid (Payment.relation pay.toStatement v2Geometry) wit

/-- Composition, deterministic form.  For every answer sequence `y`: verifier acceptance,
`Payment.validate`, and containment of the verifier calls in `byteRun u Q [] y` give, unless the
trace is `Uncovered8`, an accepted scan-ordered attempt on that trace whose query order is the
verifier's own line tuple `r.lines`, and a valid witness extracted from it. -/
theorem forward_extracts {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations)
    (hval : Payment.validate pay = some pay.toStatement)
    (u : Exchange.User) (y : Words Q)
    (hsub : TraceContains (Exchange.byteRun u Q [] y) (value ∘ H) (Requests pub o b s H))
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()))
    (good : ¬ Uncovered8 pay u Q (Exchange.byteRun u Q [] y)) :
    ∃ ps r,
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      ps.map keyBytes = Requests pub o b s H ∧ Source H pub o b s (ps.map keyBytes) r ∧
      ExtractsAt pay env Q (Exchange.byteRun u Q [] y) (bytes b.val) r.claims r.lines := by
  have hc : ∃ l, Nonempty (Exchange.Lift v2EquivFDec u Q (Exchange.byteRun u Q [] y) l) ∧
      Clean (fault (Game v2Geometry m)
        (grouped (v2 v2EquivFDec) (Game v2Geometry m) (inRounds v2EquivFDec v2Geometry v2PackingDec))
        (orderedBook8 pay)) l := by
    by_contra hn
    exact good hn
  obtain ⟨logL, ⟨v⟩, okBook⟩ := hc
  obtain ⟨ps, r, ev, _, eq, src, _, l_t, log_t, stops, _, _, _, success, leaves, _, _, _, acc⟩ :=
    emitted_accepts_v8_library4 h pay env inputs hStmt hRes v (RO.unmarked okBook) hsub ok
  refine ⟨ps, r, ev, eq, src, l_t, log_t, success, leaves, stops, acc, ?_⟩
  have hnot := orderedScaledOnlineExtractable v2Geometry (env := env) (scan := v2Scan)
    v2ScaledLayout_paths v2Codes v2PackingDec_queries v okBook
  by_contra hn
  exact hnot ⟨hval, l_t, log_t, success, leaves, bytes b.val, r.claims, stops, r.lines, acc, hn⟩

/-- Verifier-side failure event over the answer sequence `y`: the translated verifier accepts
proof `b`, `Payment.validate` accepts, the trace contains every verifier call with the digest the
verifier read, and no valid witness is extracted from the verifier's scan-ordered attempt. -/
def VerifierFailure8 {Q : ℕ} (H : Bytes → Block)
    (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (pay : Payment.Public) (env : Envelope)
    (u : Exchange.User) (y : Words Q) : Prop :=
  verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
  Payment.validate pay = some pay.toStatement ∧
  TraceContains (Exchange.byteRun u Q [] y) (value ∘ H) (Requests pub o b s H) ∧
  ∀ (ps : List Parts) (r : Values), ps.map keyBytes = Requests pub o b s H → Source H pub o b s (ps.map keyBytes) r →
    ¬ ExtractsAt pay env Q (Exchange.byteRun u Q [] y) (bytes b.val) r.claims r.lines

theorem forward_failure_uncovered {Q : ℕ} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations) (u : Exchange.User) (y : Words Q)
    (bad : VerifierFailure8 H pub o b s pay env u y) :
    Uncovered8 pay u Q (Exchange.byteRun u Q [] y) := by
  obtain ⟨ok, hval, hsub, none⟩ := bad
  by_contra good
  obtain ⟨ps, r, _, eq, src, ext⟩ :=
    forward_extracts h pay env inputs hStmt hRes hval u y hsub ok good
  exact none ps r eq src ext

/-- Composition, probability form: the verifier-side failure event has probability at most the
bound of `Exchange.reduction` for the ordered book. -/
theorem forward_failure_bound {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations) (u : Exchange.User)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y => VerifierFailure8 (Q := Q) H pub o b s pay env u y) ≤
      Q * (factor * readLimit) + J Q :=
  le_trans (prob_mono fun y hy => by
      unfold V2.Sound.event at hy ⊢
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, forward_failure_uncovered (b := b) (s := s) h pay env inputs hStmt hRes u y hy.2⟩)
    (Exchange.reduction v2EquivFDec u v2Geometry (inRounds v2EquivFDec v2Geometry v2PackingDec)
      (orderedBook8 pay) bch Q)

theorem forward_failure_bound_at_2_96 {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H) (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (hRes : ExactReservations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y => VerifierFailure8 (Q := 2 ^ 96) H pub o b s pay env u y) <
      1 / (2 : ℚ) ^ 37 :=
  (forward_failure_bound h pay env inputs hStmt hRes u bch (2 ^ 96)).trans_lt v2_bound_at_2_96

#print axioms forward_extracts
#print axioms forward_failure_uncovered
#print axioms forward_failure_bound
#print axioms forward_failure_bound_at_2_96

end V2.Refine.Fwd8
