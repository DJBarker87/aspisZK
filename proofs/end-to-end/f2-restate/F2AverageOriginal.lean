import F2AverageUntag

/-! Witness bound on the original untagged carrier or the exact failure
of the replacement inequality. The auxiliary projection, algorithms and
collision premise see only the untagged run. -/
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

theorem draw_witness_original {I S : Type}
    (p : Sampler S I) (start : S) (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (k n m : Nat) (hk : k = 4096) (hn : n = 2^110) (hm : m ≤ 2^21) :
    let Phi := sampledLaw p k m start
    let Ω := Σ i, TapeDraw sched i
    let L := drawLaw sched rest b dom s coins
    let law := originalDraw Phi L
    let B := privateDraw Phi L
    let drop := untag (D := TapeDraw sched)
    ∀ (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (hRed : ∀ i, ∀ a ∈ B.weights.map Prod.fst, ¬ long a →
      let ω := drop a;
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (A i))
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll collFound)
    (QP e other : Nat) (heq : N = QP + 8000 * e + (other + 3 * (m*k+n)))
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (ho : other ≤ 2^109) (hu : NU ≤ 2^32),
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 ∨
      B.mass (fun a => collFound (drop a) ∧ long a) + (epsP2Coll N - law.mass collFound) <
        triggerMass Phi n := by
  intro Phi Ω L law B drop NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e other heq hp he ho hu
  have h := draw_witness_sampled p start (fun i => sched i.1) (fun i => rest i.1)
    b dom s coins k n m hk hn hm NU (fun a => key (drop a))
    (fun a => handed (drop a)) (fun a => cands (drop a))
    (fun a ha => hHon _ (untag_support Phi L a ha))
    Aux (fun i a => aux i (drop a)) A N hRed
    (fun i => (untag_unif Phi L (fun ω => key ω i) (aux i)).mpr (hUnif i))
    hCount (fun i => (untag_rom Phi L (fun ω => key ω i) (aux i) (A i)).mpr (hROM i))
    (fun a => collFound (drop a))
    (fun a ha _ => hCollRed _ (untag_support Phi L a ha))
    (untag_collision Phi L collFound N hCR) QP e other heq hp he ho hu
  rcases h with h | h
  · left
    rw [← untag_mass Phi L (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser
      AspisRR.RealKSBridge.RelS (handed ω) (cands ω))]
    exact (AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ he => Or.inl he)).trans h
  · right
    rw [← untag_mass Phi L collFound]
    exact h

#print axioms draw_witness_original
end AspisE2E.F2Average
