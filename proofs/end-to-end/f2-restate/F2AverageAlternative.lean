import F2AverageReplacement

/-! Exact specialization to sampledLaw. Only the original CR4 instance
is used in the alternative. When its event cannot be replaced, display
the precise inequality that fails on the same base draw. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open HonestCall ManySpend AspisRRFastDec
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisE2E.F2Keyed AspisE2E.F2Law AspisE2E.F2WitnessIdeal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open Classical
set_option linter.unusedVariables false

theorem draw_witness_sampled {I S : Type}
    (p : Sampler S I) (start : S) (sched : Record I → List CompiledPayment)
    (rest : ∀ i : Record I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (k n m : Nat) (hk : k = 4096) (hn : n = 2^110) (hm : m ≤ 2^21) :
    let Phi := sampledLaw p k m start
    let Ω := Σ i, TapeDraw sched i
    let L := drawLaw sched rest b dom s coins
    let law := Law.sigmaD Phi L
    ∀ (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (hRed : ∀ i, ∀ ω ∈ law.weights.map Prod.fst, ¬ long ω →
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (A i))
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst, ¬ long ω →
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll collFound)
    (QP e other : Nat) (heq : N = QP + 8000 * e + (other + 3 * (m*k+n)))
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (ho : other ≤ 2^109) (hu : NU ≤ 2^32),
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω) ∨ long ω) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 ∨
      law.mass (fun a => collFound a ∧ long a) + unused Phi L collFound N <
        triggerMass Phi n := by
  intro Phi Ω L law NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e other heq hp he ho hu
  by_cases hc : triggerMass Phi n ≤
      law.mass (fun a => collFound a ∧ long a) + unused Phi L collFound N
  · have hb := (old_to_combined_iff Phi L n collFound N hCR).mpr hc
    exact Or.inl (draw_witness_generated Phi sched rest b dom s coins k n m hk hn hm
      (sampled_generated p k m start) NU key handed cands hHon Aux aux A N hRed
      hUnif hCount hROM collFound hCollRed hb QP e other heq hp he ho hu)
  · exact Or.inr (lt_of_not_ge hc)

#print axioms draw_witness_sampled
end AspisE2E.F2Average
