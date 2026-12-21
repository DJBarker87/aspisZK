import extract5.Openings
import histext.Batch

/-!
An exchange log and a prover capture have different contents. A capture
records the S2 coefficients at commitment time. Without a capture we run
the byte solver on the exchange log. Neither path takes a spend witness.
-/

noncomputable section
namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Redirect V2.Redirect2 V2.Cost2 V2.Cost.CostM
open V2.Funds.UtxoConservation24 V2.Campaign V2Model.B3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Little-endian 32-bit words in the 27 columns passed to commit_c1_f5. -/
structure Capture (Q : ℕ) where
  pos : Fin Q
  root : RO.Digest
  columns : Array ℕ

structure Replay (Q : ℕ) where
  exchange : Exchange.Trace
  commits : List (Capture Q)

variable {Q : ℕ}

def Capture.word (c : Capture Q) (r j : ℕ) : ℕ :=
  ((c.columns[j]?.getD 0) >>> (32 * V2.ZK.Concrete.row r)) % 4294967296

def Capture.decode (c : Capture Q) : Witness M :=
  fun j i => (c.word (number i).val j.val : M)

theorem Capture.cell (c : Capture Q) (r j : ℕ) :
    cellM c.decode r j = (c.word (r % 1024) (j % 27) : M) := by
  unfold cellM Capture.decode
  rw [Equiv.apply_symm_apply]

def Capture.matchesRoot (c : Capture Q) (z : Exchange.Trace) (a : Offer) : Prop :=
  Strict.key z c.pos = .ask .copy 0 (input z c.pos) 0 c.root ∧
  Sequential.slice a.proof 16 32 = octets c.root ∧ c.columns.size = 27 ∧
  C1.agrees c.columns a

/-- The first record matching the root and all opened base words
fixes the rows. The capture is part of the private prover log. On a bare log the byte solver reads the
transcript, recovers Merkle leaves and runs the dense decoder. -/
def replayRows (z : Replay Q) (a : Offer) : Option (Witness M) :=
  match z.commits with
  | [] => (V2.Campaign.Pin3.runBatch z.exchange (fun _ : Fin 1 => a)).val 0
  | c :: cs => ((c :: cs).find? fun e => decide (e.matchesRoot z.exchange a)).map Capture.decode

def extractFromAir (z : Replay Q) (a : Offer) (h : acceptsB3 Q z.exchange a) :
    Option SpendEntryB3 :=
  let hv := (Payment.validated _ _).mpr ⟨h.1, rfl⟩
  (replayRows z a).map fun y =>
    ⟨publicPaymentOfValidated a.pay a.pay.toStatement hv, B3.readRows a.pay.toStatement y⟩

def extractFromAirOpt (Q : ℕ) (z : Replay Q) (a : Offer) : Option SpendEntryB3 :=
  if h : acceptsB3 Q z.exchange a then extractFromAir z a h else none

theorem extractFromAirOpt_rejects_unaccepted {z : Replay Q} {a : Offer}
    (h : ¬ acceptsB3 Q z.exchange a) : extractFromAirOpt Q z a = none :=
  dite_eq_right h

theorem projection {z : Replay Q} {a : Offer} (h : acceptsB3 Q z.exchange a)
    {y : Witness M} (found : replayRows z a = some y) :
    extractFromAirOpt Q z a = some
      ⟨publicPaymentOfValidated a.pay a.pay.toStatement ((Payment.validated _ _).mpr ⟨h.1,rfl⟩),
        B3.readRows a.pay.toStatement y⟩ := by
  rw [extractFromAirOpt, dite_eq_left h, extractFromAir, found]
  rfl

/-- The public solver needs a clean lifted log and sufficient authenticated
openings for the dense decoder. Acceptance alone supplies neither premise. -/
theorem extractFromAir_valid {u : User} {z : Exchange.Trace}
    {l : Log Exchange.Bytes (Raw (v2 v2EquivF_comp))}
    {faults : Fault Exchange.Bytes (Raw (v2 v2EquivF_comp))}
    (v : Lift v2EquivF_comp u Q z l) (clean : Clean faults l)
    (a : Offer) (h : acceptsB3 Q z a) (data : Hist.decoded v a) :
    ∃ e, extractFromAirOpt Q ⟨z,[]⟩ a = some e ∧ Spend e.pub e.wit := by
  obtain ⟨y, found, valid⟩ := Hist.solve v clean (fun _ : Fin 1 => a) 0 data
  have hv := (Payment.validated _ _).mpr ⟨h.1,rfl⟩
  exact ⟨_, projection (z := ⟨z,[]⟩) h (y := y) found,
    (readRows_valid v2Geometry a.pay _ y hv ((exactAir _ _ _).mp valid)).1⟩

#print axioms Capture.cell
#print axioms projection
#print axioms extractFromAir_valid
#print axioms extractFromAirOpt_rejects_unaccepted
end V2Model.B3Replay
