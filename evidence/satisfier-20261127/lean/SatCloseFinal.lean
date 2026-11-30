import SatCloseTargets
import SatCloseDigest
import SatClosePoseidon

/-! Route C assembly. The bank bundle at the auxiliary payment bank from the
discharged facts; H2 and H1 at the real payment; and the full application of
privacy_one_spend_final_eps to the real payment's values, so that the kernel
checks every one of its hypotheses at those values. Retained explicitly:
PlatformWord64, StdRangeInclusiveContains and StdU16TrailingZerosAdopted16Nov. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std ProverAspis I3
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem payment_bank_of (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (poseidon : I2.PoseidonRows25 bankCompilation) : PaymentBank bankCompilation :=
  ⟨bank_cells, ⟨nz_fact std, sched_fact, path_fact, cons_fact, range_fact, occ_fact, asset_fact,
    digest_fact platform, rfl, poseidon⟩⟩

theorem payment_bank (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains) :
    PaymentBank bankCompilation :=
  payment_bank_of platform std poseidon_fact

/-- Every hypothesis of privacy_one_spend_final_eps, instantiated at the real
payment (Payment.pre, index 0, privateTransfer, Native.g, Payment.terminal,
Payment.call, the empty initial store and history, the payment's charts and
guards, the product wallet law, any observer and any epsPole ≥ 0). The type
of this term is the target conclusion at those values; `#check` prints it. -/
def privacy_one_spend_inhabited (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (trailing : StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 PTOP.Satisfier.Payment.call PTOP.Satisfier.Payment.initialStore)
      AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 PTOP.Satisfier.Payment.call PTOP.Satisfier.Payment.initialStore
        (fun _ => ())) R Q1 Q2)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :=
  match PTOP.Satisfier.Payment.real_payment_eighteen with
  | ⟨⟨⟨⟨⟨hshape, hfam, hcard, hguard, hw26, hpre, hgeo, hchart, hnodes, hpad1, hpad2, hwt, hev, hkeys⟩,
      hcall⟩, hdeg⟩, hmdeg⟩, hbal⟩ =>
    PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
      (g := PTOP.Satisfier.Native.g) (base := PTOP.Satisfier.base) (words := PTOP.Satisfier.words)
      (ext := PTOP.Satisfier.ext) (tower := PTOP.Satisfier.tower) (pre := PTOP.Satisfier.Payment.pre)
      (index := 0) (variant := .privateTransfer) (terminal := PTOP.Satisfier.Payment.terminal)
      (allocateWeights := PTOP.Satisfier.allocateWeights)
      (allocateEvaluation := PTOP.Satisfier.allocateEvaluation)
      (data := PTOP.Satisfier.Payment.data) (publicInput := PTOP.Satisfier.Payment.publicInput)
      (history := PTOP.Satisfier.Payment.initialHistory) (domain := PTOP.Satisfier.Native.domain)
      (queryPoint := PTOP.Satisfier.Native.queryPoint) (foldPoint := PTOP.Satisfier.Native.foldPoint)
      (earlyGuard := PTOP.Satisfier.Payment.earlyGuard) (traceGuard := PTOP.Satisfier.Payment.traceGuard)
      (guard4 := PTOP.Satisfier.Payment.guard4)
      (terminalShape := hshape) (Code := PTOP.Satisfier.Native.code) (hfacts := hfam) (hcode := hcard)
      (store := PTOP.Satisfier.Payment.initialStore) (s := PTOP.Satisfier.Payment.call)
      (instance_added := hcall) (publish0 := fun _ => ()) (guard := hguard) (w26 := hw26) (hpre := hpre)
      (geometry := hgeo) (chart := hchart) (degree := hdeg)
      (valid := valid_of_bank platform std trailing bankCompilation (payment_bank platform std))
      (nodes_distinct_added := hnodes) (helper_balance_added := hbal) (material_degree_added := hmdeg)
      (material_cube_clear_added :=
        material_cube_clear_of_bank platform std trailing bankCompilation (payment_bank platform std))
      (padding_support_added := hpad1) (padding_total_added := hpad2)
      (weights_total := hwt) (evaluation_total := hev)
      (d := d) (mu := PTOP.Satisfier.walletMu) (nu := PTOP.Satisfier.walletNu) (walletKeys_added := hkeys)
      (epsPole := epsPole) (hEps := hEps)

#check @privacy_one_spend_inhabited
#print axioms payment_bank_of
#print axioms payment_bank
#print axioms privacy_one_spend_inhabited
end PTOP.Satisfier.Close
end
