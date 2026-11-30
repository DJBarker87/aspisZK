import AuditSimulator
noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] baselineInput62 nativeG063 pre semanticPublic Native.g

def auditEarly (secret : Bool) (_ : List PVSim.Causal.Q4) : Bool := !secret

def auditCall (secret : Bool) :=
  I52 Native.pivot Native.g base paymentLayout words tower ext pre 0 .privateTransfer
    terminal data publicInput initialHistory Native.domain Native.queryPoint Native.foldPoint
    (auditEarly secret) traceGuard guard4 allocateWeights allocateEvaluation
attribute [local irreducible] auditCall

theorem secret_guard_differs : auditEarly false [] ≠ auditEarly true [] := by decide

def headline_accepts_secret_guard (secret : Bool) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 (auditCall secret) initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 (auditCall secret) initialStore publish0) R Q1 Q2) :=
  PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
    PTOP.Satisfier.Native.g PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.ext PTOP.Satisfier.tower
    pre 0 .privateTransfer terminal PTOP.Satisfier.allocateWeights PTOP.Satisfier.allocateEvaluation
    data publicInput initialHistory PTOP.Satisfier.Native.domain PTOP.Satisfier.Native.queryPoint
    PTOP.Satisfier.Native.foldPoint (auditEarly secret) traceGuard guard4
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.1 PTOP.Satisfier.Native.code (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.1 initialStore (auditCall secret)
    (by unfold auditCall; rfl) publish0 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.1 (fun _ c _ => issued_degree _ _ c) (fun pc => PTOP.Satisfier.Close.valid_general platform std trailing _ (payment_bank platform std)
      Native.pivot Native.g Native.terminal_shape PTOP.Satisfier.Close.native_shift_on10
      rep ext Native.queryPoint Native.foldPoint (withCoins50 (auditCall secret) pc.2) initialStore)
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.2 (privacy_one_spend_inhabited platform std trailing).1.1.2.2 (privacy_one_spend_inhabited platform std trailing).2.2
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    d PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 0 le_rfl

#print axioms headline_accepts_secret_guard
#print axioms secret_guard_differs
end PTOP.Satisfier.Payment
end
