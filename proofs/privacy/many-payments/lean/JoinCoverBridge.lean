import CampCoverReduction
import CoverSimFinal

-- PROVENANCE: CoverSimFinal from archive wip/privacy/pv-ms-cover commit 3fe83e3b2c1
--   (compiled object c171 at 2dedc3fcd2f9b11de4973ed09a6ff0265cbe452b).

/-! Bridge from pointwise coverSim (every tape) to the reduced zero-mass
kernel premise (coverKernel), and instantiation via CoverSimFinal.coverSim_of_statements. -/
namespace ManySpend.Camp.Cover
noncomputable section
open Classical
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open HonestCall PVSim.Causal PVSim.Prelude PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096

/-- Pointwise cover on every tape implies the public simulator kernel assigns
mass zero to the event that some output-read address lies outside addressUnion. -/
theorem kernel_zero_of_coverSim
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} (P : PublicProtocol pivot F E)
    {I : Type} [Fintype I] [Nonempty I] (a : I → AspisData pivot F E)
    (i : I) (σ : PC50) (pv : State)
    (cover : ∀ (tape : FullPublication.PublicTape P) (e : Bytes × State),
      e ∈ outputReads62 (FullPublication.draw P a i σ pv (FullPublication.encode P a) tape) →
        e.1 ∈ addressUnion a) :
    publicKernel P (FullPublication.encode P a) (pubView (a i).s (a i).store) σ pv
      (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0 := by
  rw [FullPublication.kernel_tape]
  unfold expectation listExpect
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
  have hnot : ¬ (∃ e ∈ outputReads62 (FullPublication.draw P a i σ pv (FullPublication.encode P a) z.1),
      e.1 ∉ addressUnion a) := by
    rintro ⟨e, he, h⟩
    exact h (cover z.1 e he)
  dsimp only [FullPublication.draw] at hnot
  change z.2 * indicator (∃ e ∈ outputReads62 (callDraw pivot P.g P.base P.words (protocolLayout P)
    P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    (pubView (a i).s (a i).store) σ pv (FullPublication.encode P a) z.1), e.1 ∉ addressUnion a) = 0
  unfold indicator
  rw [if_neg hnot, mul_zero]

/-- Discharge the zero-mass kernel premise for any finite family of candidateData
satisfying StatementHypotheses, using ManySpend.Cover.coverSim_of_statements. -/
theorem kernel_zero_of_statements
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    {I : Type} [Fintype I] [Nonempty I]
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore) (epsChk : ℚ)
    (hstmt : ∀ j : I, StatementHypotheses (candidateData P aw ae (w j) (x j) (st j)) epsChk)
    (i : I) (σ : PC50) (pv : State) :
    publicKernel P (FullPublication.encode P (fun j => candidateData P aw ae (w j) (x j) (st j)))
      (pubView (candidateData P aw ae (w i) (x i) (st i)).s
        (candidateData P aw ae (w i) (x i) (st i)).store)
      σ pv (fun obs => ∃ e ∈ outputReads62 obs,
        e.1 ∉ addressUnion (fun j => candidateData P aw ae (w j) (x j) (st j))) = 0 :=
  kernel_zero_of_coverSim P (fun j => candidateData P aw ae (w j) (x j) (st j)) i σ pv
    (fun tape e he => ManySpend.Cover.coverSim_of_statements P aw ae w x st epsChk hstmt i σ pv tape e he)

end
end ManySpend.Camp.Cover
#print axioms ManySpend.Camp.Cover.kernel_zero_of_coverSim
#print axioms ManySpend.Camp.Cover.kernel_zero_of_statements
