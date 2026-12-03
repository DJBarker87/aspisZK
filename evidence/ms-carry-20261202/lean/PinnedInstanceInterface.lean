import AspisPrefixCandidates

/-! Shared, lightweight boundary between the satisfier and campaign import cones.
The family repeats ONE witness and the policy permits only ONE public statement.
PaymentSide lists payment premises only; it says nothing about campaign budgets. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.OnePayment
open V1Close ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal AspisV8R19.SourceDuplexStep
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

def family (w : ManySpend.Witness F) : Nat → ManySpend.Witness F := fun _ => w
def policy (x : AspisRR.Public) (r : ManySpend.Request) : Prop := r.publicInput = x
def start (w : ManySpend.Witness F) (x : AspisRR.Public) (st : WalletStore) : Start F := ⟨w, x, st⟩

/-- Exactly the seven payment-side premises consumed by the join theorem.
Theorem A constructs this proposition at the pinned payment; B assumes the very
same proposition without importing A's large satisfier cone. -/
structure PaymentSide (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (st0 : WalletStore)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ) : Prop where
  stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed (policy x) r →
    StatementHypotheses (candidateData P aw ae (family w r.note) r.publicInput st) epsChk
  stmtFallback : StatementHypotheses
    (candidateData P aw ae (start w x st0).witness (start w x st0).publicInput (start w x st0).wallet) epsChk
  keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu
  familyReady : ∀ r, Allowed (policy x) r → ∀ t, ((family w r.note).data t).available = ready r.publicInput t
  familyTyped : ∀ r, Allowed (policy x) r → (family w r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns P.base
  familyValid : ∀ r, Allowed (policy x) r → WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower
    P.terminal r.publicInput (family w r.note)
  allocation : ∀ r, Allowed (policy x) r → PTOP.ComposeCheckZero.allocation_total_added aw ae

end ManySpend.OnePayment
end
