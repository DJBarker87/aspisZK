import PinnedInstanceInterface

/-! A finite public table assembles the literal per-payment predicates. This
module does not assert the campaign cut theorem or a campaign law. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.Multi
open V1Close ManySpend.AdaptivePublic ManySpend.PrefixCandidates ManySpend.OnePayment
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal AspisV8R19.SourceDuplexStep
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

structure Row (pivot : Fin 10 → Bool) (F E : Type) [Field F] [Field E] where
  protocol : PublicProtocol pivot F E
  aw : OpeningMaterial21 → E5 → Bool
  ae : Vector5 256 → Bool
  witness : ManySpend.Witness F
  publicInput : AspisRR.Public
  wallet : WalletStore
  ready : AspisRR.Public → Nat → Fin 16 → Bool

variable {I : Type} (rows : I → Row pivot F E) (fallback : I)

def lookup (x : AspisRR.Public) : I :=
  if h : ∃ i, (rows i).publicInput = x then Classical.choose h else fallback

theorem lookup_entry (distinct : Function.Injective (fun i => (rows i).publicInput)) (i : I) :
    lookup rows fallback (rows i).publicInput = i := by
  unfold lookup
  rw [dif_pos (show ∃ j, (rows j).publicInput = (rows i).publicInput from ⟨i,rfl⟩)]
  apply distinct
  exact Classical.choose_spec (show ∃ j, (rows j).publicInput = (rows i).publicInput from ⟨i,rfl⟩)

variable (entry : Nat → I)
def scheduleFamily (note : Nat) : ManySpend.Witness F := (rows (entry note)).witness
def schedulePolicy (r : ManySpend.Request) : Prop := r.publicInput = (rows (entry r.note)).publicInput

theorem allowed_lookup (distinct : Function.Injective (fun i => (rows i).publicInput))
    (r : ManySpend.Request) (h : Allowed (schedulePolicy rows entry) r) :
    lookup rows fallback r.publicInput = entry r.note := by
  rw [h.2]
  exact lookup_entry rows fallback distinct _

/-- Payment obligations with the protocol and callbacks selected by public input.
The common wallet law is explicit. Fallback is an actual table member. -/
structure ScheduleSide (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ) : Prop where
  stmtAllowed : ∀ r st, Allowed (schedulePolicy rows entry) r →
    let row := rows (lookup rows fallback r.publicInput)
    StatementHypotheses (candidateData row.protocol row.aw row.ae
      (scheduleFamily rows entry r.note) r.publicInput st) epsChk
  stmtFallback :
    let row := rows fallback
    StatementHypotheses (candidateData row.protocol row.aw row.ae
      row.witness row.publicInput row.wallet) epsChk
  keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu
  familyReady : ∀ r, Allowed (schedulePolicy rows entry) r → ∀ t,
    ((scheduleFamily rows entry r.note).data t).available =
      (rows (lookup rows fallback r.publicInput)).ready r.publicInput t
  familyTyped : ∀ r, Allowed (schedulePolicy rows entry) r →
    (scheduleFamily rows entry r.note).pre ∈
      PTOP.TypedSpecPivot.typedColumns (rows (lookup rows fallback r.publicInput)).protocol.base
  familyValid : ∀ r, Allowed (schedulePolicy rows entry) r →
    let P := (rows (lookup rows fallback r.publicInput)).protocol
    WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal
      r.publicInput (scheduleFamily rows entry r.note)
  allocation : ∀ r, Allowed (schedulePolicy rows entry) r →
    let row := rows (lookup rows fallback r.publicInput)
    PTOP.ComposeCheckZero.allocation_total_added row.aw row.ae

/-- Actual assembly from the seven old single-payment predicates, each at its
own public statement. No equality of different protocol records is assumed. -/
theorem schedule_side (distinct : Function.Injective (fun i => (rows i).publicInput))
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (side : ∀ i, let row := rows i
      PaymentSide row.protocol row.aw row.ae row.witness row.publicInput row.wallet row.ready mu nu epsChk) :
    ScheduleSide rows fallback entry mu nu epsChk := by
  refine ⟨?_, (side fallback).stmtFallback, (side fallback).keys, ?_, ?_, ?_, ?_⟩
  · intro r st hr
    rw [allowed_lookup rows fallback entry distinct r hr]
    exact (side (entry r.note)).stmtAllowed r st hr
  · intro r hr t
    rw [allowed_lookup rows fallback entry distinct r hr]
    exact (side (entry r.note)).familyReady r hr t
  · intro r hr
    rw [allowed_lookup rows fallback entry distinct r hr]
    exact (side (entry r.note)).familyTyped r hr
  · intro r hr
    rw [allowed_lookup rows fallback entry distinct r hr]
    exact (side (entry r.note)).familyValid r hr
  · intro r hr
    rw [allowed_lookup rows fallback entry distinct r hr]
    exact (side (entry r.note)).allocation r hr

/-- Distinct public keys impose no restriction on repetition of a selected row. -/
theorem allowed_same_statement_same_row
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (r s : ManySpend.Request) (hr : Allowed (schedulePolicy rows entry) r)
    (hs : Allowed (schedulePolicy rows entry) s) (h : r.publicInput = s.publicInput) :
    entry r.note = entry s.note :=
  distinct (hr.2.symm.trans (h.trans hs.2))
end ManySpend.Multi
end
#print axioms ManySpend.Multi.lookup_entry
#print axioms ManySpend.Multi.allowed_lookup
#print axioms ManySpend.Multi.schedule_side
#print axioms ManySpend.Multi.allowed_same_statement_same_row
