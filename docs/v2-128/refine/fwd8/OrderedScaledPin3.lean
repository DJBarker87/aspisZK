import model.Bridge.Ordered
import model.Bridge.Extract
import Pin3Wire

/-!
# V2-PIN-3 Scan-Ordered Scaled Byte-Oracle Soundness Model (`fwd8.OrderedScaledPin3`)

Instantiates the scan-ordered scaled byte-oracle soundness bound directly on raw
`V2-PIN-3` wire traces (`Pin3Wire.pin3Header`, `73` bytes) and `V2-PIN-3` proofs
(`ASPIS5FG`) against the `139`-link `V2-PIN-3` AIR (`Payment.Pin3.completeAir`,
`Payment.Pin3.relation`, and `V2Model.Pin3AirRelation`), using the measure-preserving
involutions `Pin3Wire.mapTrace`, `Pin3Wire.swapMagic`, and `Pin3Wire.swapUser`.
Uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Refine.Fwd8.Pin3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom (v2Geometry v2Codes v2Scan v2_bound_at_2_96 v2_bound_at_2_127)
open V2.Sound.GeomDec
open V2.Refine

set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded

/-- V2-PIN-3 scan-ordered scaled online wire-failure event on raw V2-PIN-3 traces `z`
(`Pin3Wire.pin3Header`) and proofs `x` (`ASPIS5FG`), extracting against the 139-link
`Payment.Pin3.relation` and `V2Model.Pin3AirRelation`. -/
def orderedScaledOnlineWireFailure (p : Payment.Public) (env : Run.Envelope)
    (scan : Scan) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  let t' := Pin3Wire.mapTrace z
  ∃ (l : List (Fin Q)) (log : Run.Recorded t' v2EquivFDec l)
    (success : ∀ i, (Run.Online.readCoins v2EquivFDec v2Geometry v2PackingDec t' log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁),
    orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
      t' log success leaves p env (Pin3Wire.swapMagic x) claims stops ord ∧
    let a := Run.Online.attempt v2EquivFDec v2Geometry v2PackingDec t' log success leaves
    let c := scaledClaim v2Geometry v2ScaledLayout t' a
    ¬ ∃ y, extract v2Geometry m (scaledFill v2ScaledLayout c.messages
        (allLeaves v2Geometry v2ScaledLayout.pathsLayout t' c)) a.w scan
        Payment.perm (Payment.Pin3.relation p.toStatement v2Geometry) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement v2Geometry) y ∧
      V2Model.Pin3AirRelation p.toStatement v2Geometry y

private theorem runExtractable_pin3 {Q : ℕ} {L : ScaledLayout M F G Bytes}
    {p : Payment.Public} {env : Run.Envelope}
    {scan : Scan} {u : Exchange.User} {z : Exchange.Trace}
    {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (hp : Run.Paths L.pathsLayout)
    (v : Exchange.Lift v2EquivFDec u Q z logL)
    (ok : Clean (fault (Game v2Geometry m)
      (grouped (v2 v2EquivFDec) (Game v2Geometry m) (Run.inRounds v2EquivFDec v2Geometry v2PackingDec))
      (Exchange.book v2Geometry v2Codes (scaledReadPrefix v2Geometry L
        (grouped (v2 v2EquivFDec) (Game v2Geometry m) (Run.inRounds v2EquivFDec v2Geometry v2PackingDec))
        Exchange.Payload.decode
        (orderedScaledAux v2Geometry v2EquivFDec L p.toStatement v2Codes
          (Run.inRounds v2EquivFDec v2Geometry v2PackingDec))))) logL)
    (att : Attempt v2Geometry Q) (x cl : Bytes) (st : Stops) (ord : Fin 21 → Line₁)
    (parsed : parseProof z att.script x cl st (Run.publicBytes p env) ≠ none)
    (exec : Run.Execution v2EquivFDec v2Geometry (Run.inRounds v2EquivFDec v2Geometry v2PackingDec) z att)
    (hscan : traceScanTuple v2EquivFDec z (att.script .queries 0).pos = some ord)
    (hnodes : ∃ perm c₁ c₂ wv, Run.Nodes v2Geometry z att x perm c₁ c₂ wv)
    (acc : OrderedAccept v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledFill L (scaledClaim v2Geometry L z att).messages att.leaves) att.w ord) :
    ∃ y, extract v2Geometry m (scaledFill L (scaledClaim v2Geometry L z att).messages
      (allLeaves v2Geometry L.pathsLayout z (scaledClaim v2Geometry L z att))) att.w scan
      Payment.perm (Payment.Pin3.relation p.toStatement v2Geometry) = some y ∧
      Valid (Payment.Pin3.relation p.toStatement v2Geometry) y ∧
      V2Model.Pin3AirRelation p.toStatement v2Geometry y := by
  obtain ⟨perm, c₁, c₂, wv, nodes⟩ := hnodes
  let pack' := Run.inRounds v2EquivFDec v2Geometry v2PackingDec
  let sample := grouped (v2 v2EquivFDec) (Game v2Geometry m) pack'
  let reader := scaledReadPrefix v2Geometry L sample Exchange.Payload.decode
    (orderedScaledAux v2Geometry v2EquivFDec L p.toStatement v2Codes pack')
  let book := Exchange.book v2Geometry v2Codes reader
  let c := scaledClaim v2Geometry L z att
  obtain ⟨zd, hzd⟩ := Option.ne_none_iff_exists'.mp parsed
  have hread := Run.read v2EquivFDec v2Geometry pack' L.pathsLayout z att
    (Run.orderSpec v2EquivFDec v2Geometry v2PackingDec) exec x cl _ st zd hzd
  have hr : Read v2EquivFDec v2Geometry pack' z c :=
    (read_scaledClaim_iff v2Geometry v2EquivFDec L pack' z att).mpr hread.1
  have ho : ordered z att.script := hread.2
  have hop := Run.openings v2Geometry L.pathsLayout z att hp nodes
  have hpaths := Strict.paths v2Geometry pack' L.pathsLayout p c v hr hop
  have hok_un := RO.unmarked ok
  have hwire := Strict.wiring v2Geometry pack' c v p.toStatement hr
  have hdec := scaledDecodeWire v2Geometry L sample Exchange.Payload.decode
    (orderedScaledAux v2Geometry v2EquivFDec L p.toStatement v2Codes pack') logL
    (Strict.submission v2Geometry c v p.toStatement) (Strict.calls v2Geometry c v) hwire
  have hrest := Exchange.reconstruct v2Geometry sample reader (Strict.calls v2Geometry c v) logL
    (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w v2Codes hok_un hdec
  have hreg := orderedScaledRegistration v2Geometry L p.toStatement v2Codes pack' c v hr ho
  have hag : agrees v2EquivFDec z (att.script .queries 0).pos .queries
      (v.calls (att.script .queries 0).pos).2 (v.noise (att.script .queries 0).pos) :=
    fun _ _ _ _ a => Exchange.noFallback v a
  have hord_eq : ord = scanTupleOf ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) :=
    traceScanTuple_eq_scanTupleOf hag hscan
  have hq_draw : chooseSet ((v.calls (att.script .queries 0).pos).2 .queries (0 : Fin 1)) =
      some (att.w .queries : Sample) := by
    have hq_read : readStream v2EquivFDec z (att.script .queries 0).pos .queries
        ((pack' .queries).symm (att.w .queries)) :=
      exec.groups .queries (by decide) (by decide)
    have hcomp := Run.complete v2EquivFDec z (att.script .queries 0).pos hag _ hq_read (0 : Fin 1)
    have hpack_eq : ((pack' .queries).symm (att.w .queries)) (0 : Fin 1) = (att.w .queries : Sample) := by
      have h1 : pack' .queries = v2PackingDec .queries := rfl
      rw [h1]
      have h2 := v2PackingDec_queries ((v2PackingDec .queries).symm (att.w .queries))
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
    refine ordered_sound v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
      (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w
      (bits := Payment.booleanRows) (layout := Payment.Pin3.links p.toStatement)
      hcover v2Codes
      (Exchange.constant v2Geometry (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)))
      (Exchange.playback v2Geometry _ att.w).symm ?_ hacc_full hout
    rw [hT_eq]
    exact hreg
  obtain ⟨vv, hvv⟩ := hsol
  obtain ⟨a, ha, hva, _⟩ := extract_solution v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry) m
    (scaledCompleted v2Geometry L (Strict.submission v2Geometry c v p.toStatement)) att.w scan Payment.perm
    (Payment.Pin3.relation p.toStatement v2Geometry) v2Codes
    (Payment.Pin3.layout p.toStatement v2Geometry (Payment.Pin3.completeAir p.toStatement v2Geometry)) hvv
  rw [scaledCompleted, Strict.completeBytes v2Geometry L.pathsLayout p c v hok_un hpaths] at ha
  exact ⟨a, ha, hva, Payment.Pin3.extractTrace hva⟩

/-- V2-PIN-3 scan-ordered scaled online byte-oracle soundness theorem on raw V2-PIN-3
wire traces (`Pin3Wire.pin3Header`) and proofs (`ASPIS5FG`) against the 139-link
`Payment.Pin3.completeAir` and `V2Model.Pin3AirRelation`. -/
theorem v2_ordered_scaled_online_byteOracle_pin3 (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Exchange.Words Q => orderedScaledOnlineWireFailure p env v2Scan Q
        (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let pack' := Run.inRounds v2EquivFDec v2Geometry v2PackingDec
  let sample := grouped (v2 v2EquivFDec) (Game v2Geometry m) pack'
  let reader := scaledReadPrefix v2Geometry v2ScaledLayout sample Exchange.Payload.decode
    (orderedScaledAux v2Geometry v2EquivFDec v2ScaledLayout p.toStatement v2Codes pack')
  let book := Exchange.book v2Geometry v2Codes reader
  refine ⟨le_trans (prob_mono ?_)
      (Exchange.reduction v2EquivFDec (Pin3Wire.swapUser u) v2Geometry pack' book bch Q),
    RO.factor_small, RO.factor_read⟩
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨logL, ⟨v⟩, ok⟩
  rw [← show Pin3Wire.mapTrace [] = [] from rfl, ← Pin3Wire.mapTrace_byteRun] at v
  obtain ⟨_, l, rec, succ, leaves, x, cl, st, ord, ⟨parsed, hscan, hnodes, _, _, acc⟩, miss⟩ := hy
  exact miss (runExtractable_pin3 v2ScaledLayout_paths v ok
    (Run.Online.attempt v2EquivFDec v2Geometry v2PackingDec (Pin3Wire.mapTrace (Exchange.byteRun u Q [] y)) rec succ leaves)
    (Pin3Wire.swapMagic x) cl st ord parsed
    (Run.Online.execution v2EquivFDec v2Geometry v2PackingDec (Pin3Wire.mapTrace (Exchange.byteRun u Q [] y)) rec succ leaves)
    hscan hnodes acc)

theorem v2_ordered_scaled_online_byteOracle_pin3_at_2_96 (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) => orderedScaledOnlineWireFailure p env v2Scan (2 ^ 96)
        (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (v2_ordered_scaled_online_byteOracle_pin3 p env u bch (2 ^ 96)).1.trans_lt v2_bound_at_2_96

theorem v2_ordered_scaled_online_byteOracle_pin3_at_2_127 (p : Payment.Public)
    (env : Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Exchange.Words (2 ^ 127) => orderedScaledOnlineWireFailure p env v2Scan (2 ^ 127)
        (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (v2_ordered_scaled_online_byteOracle_pin3 p env u bch (2 ^ 127)).1.trans_lt v2_bound_at_2_127

#print axioms v2_ordered_scaled_online_byteOracle_pin3
#print axioms v2_ordered_scaled_online_byteOracle_pin3_at_2_96
#print axioms v2_ordered_scaled_online_byteOracle_pin3_at_2_127

end V2.Refine.Fwd8.Pin3
