import fwd8.TopForward8
import model.Bridge.Extract

/-!
# Forward refinement composed with the V2-PIN-3 scan-ordered scaled soundness bound (`fwd8.Compose8`)

`emitted_accepts_v8_library4` (in `TopForward8.lean`) proves that acceptance by the translated
V2-PIN-3 verifier, together with a clean lifted log for `Pin3Wire.mapTrace z` containing the
verifier's calls, yields V2-PIN-3 scan-ordered scaled acceptance `Pin3.orderedScaledOnlineAccepted`
at the real geometry `(v2Geometry, v2EquivFDec, v2PackingDec, v2ScaledLayout)`.
`orderedScaledRunExtractable_pin3` proves that V2-PIN-3 scan-ordered scaled acceptance on a trace
whose mapped trace is not `uncovered` for the PIN-3 ordered book yields a valid `Payment.Pin3.relation`
and `V2Model.Pin3AirRelation` witness. This file joins the two.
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

/-- The V2-PIN-3 ordered book at the real V2 parameters. -/
abbrev orderedBook8 (pay : Payment.Public) :=
  Exchange.book v2Geometry v2Codes
    (scaledReadPrefix v2Geometry v2ScaledLayout
      (grouped (v2 v2EquivFDec) (Game v2Geometry m) (inRounds v2EquivFDec v2Geometry v2PackingDec))
      Exchange.Payload.decode
      (Pin3.orderedScaledAux v2Geometry v2EquivFDec v2ScaledLayout pay.toStatement v2Codes
        (inRounds v2EquivFDec v2Geometry v2PackingDec)))

/-- Bad event of the byte-oracle reduction for the V2-PIN-3 ordered book, evaluated on the
wire-relabeled trace `Pin3Wire.mapTrace z` and swapped user `Pin3Wire.swapUser u`. -/
abbrev Uncovered8 (pay : Payment.Public) (u : Exchange.User) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Exchange.uncovered v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
    (inRounds v2EquivFDec v2Geometry v2PackingDec)
    (orderedBook8 pay) Q (Pin3Wire.mapTrace z)

/-- Core deterministic V2-PIN-3 soundness theorem for `Pin3.orderedScaledOnlineAccepted`: on ANY
clean `Exchange.Lift` log with respect to the PIN-3 ordered book, scan-ordered scaled acceptance
extracts a valid `Payment.Pin3.relation` and `V2Model.Pin3AirRelation` witness. -/
theorem orderedScaledRunExtractable_pin3 {Q : ℕ} {e : Fin orderF ≃ F}
    {packing : Packing (v2 e) (Game v2Geometry m)} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope} {scan : Scan} {u : Exchange.User}
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes v2Geometry)
    (hpack_q : ∀ f : Fin 1 → Sample, (packing .queries f : Sample) = f 0)
    {z : Exchange.Trace} {logL : Log Bytes (RO.Raw (v2 e))}
    (v : Exchange.Lift e u Q z logL)
    (ok : Clean (fault (Game v2Geometry m) (grouped (v2 e) (Game v2Geometry m) (Run.inRounds e v2Geometry packing))
      (Exchange.book v2Geometry C₀ (scaledReadPrefix v2Geometry L
        (grouped (v2 e) (Game v2Geometry m) (Run.inRounds e v2Geometry packing))
        Exchange.Payload.decode
        (Pin3.orderedScaledAux v2Geometry e L p.toStatement C₀ (Run.inRounds e v2Geometry packing))))) logL)
    (att : Attempt v2Geometry Q) (x cl : Bytes) (st : Stops) (ord : Fin 21 → Line₁)
    (parsed : parseProof z att.script x cl st (Run.publicBytes p env) ≠ none)
    (exec : Run.Execution e v2Geometry (Run.inRounds e v2Geometry packing) z att)
    (hscan : traceScanTuple e z (att.script .queries 0).pos = some ord)
    (hnodes : ∃ perm c₁ c₂ wv, Run.Nodes v2Geometry z att x perm c₁ c₂ wv)
    (acc : OrderedAccept v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledFill L (scaledClaim v2Geometry L z att).messages att.leaves) att.w ord) :
    ∃ y, extract v2Geometry m (scaledFill L (scaledClaim v2Geometry L z att).messages
      (allLeaves v2Geometry L.pathsLayout z (scaledClaim v2Geometry L z att))) att.w scan
      Payment.perm (Payment.Pin3.relation p.toStatement v2Geometry) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement v2Geometry) y ∧
      V2Model.Pin3AirRelation p.toStatement v2Geometry y := by
  obtain ⟨perm, c₁, c₂, wv, nodes⟩ := hnodes
  let pack' := Run.inRounds e v2Geometry packing
  let sample := grouped (v2 e) (Game v2Geometry m) pack'
  let reader := scaledReadPrefix v2Geometry L sample Exchange.Payload.decode
    (Pin3.orderedScaledAux v2Geometry e L p.toStatement C₀ pack')
  let book := Exchange.book v2Geometry C₀ reader
  let c := scaledClaim v2Geometry L z att
  obtain ⟨zd, hzd⟩ := Option.ne_none_iff_exists'.mp parsed
  have hread := Run.read e v2Geometry pack' L.pathsLayout z att (Run.orderSpec e v2Geometry packing) exec x cl _ st zd hzd
  have hr : Read e v2Geometry pack' z c := (read_scaledClaim_iff v2Geometry e L pack' z att).mpr hread.1
  have ho : ordered z att.script := hread.2
  have hop := Run.openings v2Geometry L.pathsLayout z att hp nodes
  have hpaths := Strict.paths v2Geometry pack' L.pathsLayout p c v hr hop
  have hok_un := RO.unmarked ok
  have hwire := Strict.wiring v2Geometry pack' c v p.toStatement hr
  have hdec := scaledDecodeWire v2Geometry L sample Exchange.Payload.decode
    (Pin3.orderedScaledAux v2Geometry e L p.toStatement C₀ pack') logL (Strict.submission v2Geometry c v p.toStatement)
    (Strict.calls v2Geometry c v) hwire
  have hrest := Exchange.reconstruct v2Geometry sample reader (Strict.calls v2Geometry c v) logL
    (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w C₀ hok_un hdec
  have hreg := Pin3.orderedScaledRegistration v2Geometry L p.toStatement C₀ pack' c v hr ho
  have hag : agrees e z (att.script .queries 0).pos .queries
      (v.calls (att.script .queries 0).pos).2 (v.noise (att.script .queries 0).pos) :=
    fun _ _ _ _ a => Exchange.noFallback v a
  have hord_eq : ord = scanTupleOf ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    traceScanTuple_eq_scanTupleOf hag hscan
  have hq_draw : chooseSet ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) =
      some (att.w .queries : Sample) := by
    have hq_read : readStream e z (att.script .queries 0).pos .queries
        ((pack' .queries).symm (att.w .queries)) :=
      exec.groups .queries (by decide) (by decide)
    have hcomp := Run.complete e z (att.script .queries 0).pos hag _ hq_read (0 : Fin 1)
    have hpack_eq : ((pack' .queries).symm (att.w .queries)) (0 : Fin 1) = (att.w .queries : Sample) := by
      have h1 : pack' .queries = packing .queries := rfl
      rw [h1]
      have h2 := hpack_q ((packing .queries).symm (att.w .queries))
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    rwa [hpack_eq] at hcomp
  obtain ⟨_, hinSet, hcover⟩ := scanTupleOf_spec hq_draw
  dsimp only at hreg
  have hord_eq_c : ord = scanTupleOf ((v.calls (c.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    hord_eq
  rw [← hord_eq] at hinSet hcover
  rw [← hord_eq_c] at hreg
  have hacc_full : OrderedAccept v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w ord :=
    orderedScaledReplace v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m att.w L c.messages
      (Strict.submission v2Geometry c v p.toStatement).roots att.leaves ord hinSet hok_un hpaths acc
  have hout := RO.outside v2Geometry m sample book logL att.w _ ok hrest
  have hT_eq : scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement) =
      scaledMessages v2Geometry L (whole L.pathsLayout v2Geometry c v) := rfl
  have hsol : ∃ vv, Solution v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w vv := by
    refine Pin3.ordered_sound v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w
      (bits := Payment.booleanRows) (layout := Payment.Pin3.links p.toStatement)
      hcover C₀
      (Exchange.constant v2Geometry (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)))
      (Exchange.playback v2Geometry _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
    (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w scan Payment.perm
    (Payment.Pin3.relation p.toStatement v2Geometry) C₀
    (Payment.Pin3.layout p.toStatement v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry)) hvv
  rw [scaledCompleted, Strict.completeBytes v2Geometry L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨a, ha, hva, Payment.Pin3.extractTrace hva⟩

/-- A valid V2-PIN-3 witness extracted from a scan-ordered scaled accepting attempt on
`Pin3Wire.mapTrace z` and `Pin3Wire.swapMagic x` whose query order is `lines`. -/
def ExtractsAt (pay : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace)
    (x claims : Bytes) (lines : Fin 21 → Line₁) : Prop :=
  let t' := Pin3Wire.mapTrace z
  ∃ (l : List (Fin Q)) (log : Recorded t' v2EquivFDec l)
    (success : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t' log i).isSome)
    (leaves : Leaves Bytes) (stops : Stops),
    Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
      t' log success leaves pay env (Pin3Wire.swapMagic x) claims stops lines ∧
    let a := Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log success leaves
    ∃ wit, extract v2Geometry m (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout t' a).messages
      (allLeaves v2Geometry v2ScaledLayout.pathsLayout t' (scaledClaim v2Geometry v2ScaledLayout t' a))) a.w v2Scan
      Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
      Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
      V2Model.Pin3AirRelation pay.toStatement v2Geometry wit

/-- Composition, deterministic form.  For every answer sequence `y`: verifier acceptance,
`Payment.validate`, and containment of the verifier calls in `byteRun u Q [] y` give, unless the
trace is `Uncovered8`, an accepted PIN-3 scan-ordered attempt whose query order is the
verifier's own line tuple `r.lines`, and a valid `Payment.Pin3.relation` / `V2Model.Pin3AirRelation`
witness extracted from it. -/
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
  have hc : ∃ l, Nonempty (Exchange.Lift v2EquivFDec (Pin3Wire.swapUser u) Q
      (Pin3Wire.mapTrace (Exchange.byteRun u Q [] y)) l) ∧
      Clean (fault (Game v2Geometry m)
        (grouped (v2 v2EquivFDec) (Game v2Geometry m) (inRounds v2EquivFDec v2Geometry v2PackingDec))
        (orderedBook8 pay)) l := by
    by_contra hn
    exact good hn
  obtain ⟨logL, ⟨v⟩, okBook⟩ := hc
  obtain ⟨ps, r, ev, _, eq, src, _, l_t, log_t, stops, _, _, _, success, leaves, _, _, _, acc⟩ :=
    emitted_accepts_v8_library4 h pay env inputs hStmt hRes v (RO.unmarked okBook) hsub ok
  refine ⟨ps, r, ev, eq, src, l_t, log_t, success, leaves, stops, acc, ?_⟩
  obtain ⟨parsed, hscan, hnodes, _, _, hacc⟩ := acc
  exact orderedScaledRunExtractable_pin3 v2ScaledLayout_paths v2Codes v2PackingDec_queries v okBook
    (Online.attempt v2EquivFDec v2Geometry v2PackingDec (Pin3Wire.mapTrace (Exchange.byteRun u Q [] y)) log_t success leaves)
    (Pin3Wire.swapMagic (bytes b.val)) r.claims stops r.lines
    parsed (Online.execution v2EquivFDec v2Geometry v2PackingDec _ log_t success leaves) hscan hnodes hacc

/-- Verifier-side failure event over the answer sequence `y`: the translated verifier accepts
proof `b`, `Payment.validate` accepts, the trace contains every verifier call with the digest the
verifier read, and no valid V2-PIN-3 witness is extracted from the verifier's scan-ordered attempt. -/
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
bound of `Exchange.reduction` for the V2-PIN-3 ordered book. -/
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
      refine ⟨hy.1, ?_⟩
      have hu := forward_failure_uncovered (b := b) (s := s) h pay env inputs hStmt hRes u y hy.2
      rwa [Uncovered8, Pin3Wire.mapTrace_byteRun] at hu)
    (Exchange.reduction v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
      (inRounds v2EquivFDec v2Geometry v2PackingDec)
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

#print axioms orderedScaledRunExtractable_pin3
#print axioms forward_extracts
#print axioms forward_failure_uncovered
#print axioms forward_failure_bound
#print axioms forward_failure_bound_at_2_96

end V2.Refine.Fwd8
