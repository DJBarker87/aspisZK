import F2AverageResidual

/-! The same original draw, comparison programs and collision event.
The prefix length is a parameter of the reference sampler. -/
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

theorem draw_witness_residual {I S : Type}
    (p : Sampler S I) (start : S) (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (d m : Nat) (hm : m ≤ 2^21) :
    let Phi := sampledLaw p (d*512) m start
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
    (QP e other : Nat) (heq : N = QP + 8000 * e + (other + 3 * (m*4096 + 2^110)))
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (ho : other ≤ 2^109) (hu : NU ≤ 2^32),
    let W := fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)
    let G := fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i
    let R := B.mass (missed W G collFound d)
    law.mass W ≤ law.mass G + law.mass collFound + m*(16/17:ℚ)^512 + R ∧
    law.mass W ≤ (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 + R := by
  intro Phi Ω L law B drop NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e other heq hp he ho hu W G R
  have hstep : ∀ a ∈ B.weights.map Prod.fst, ¬ long a →
      W (drop a) → G (drop a) ∨ collFound (drop a) := by
    intro a ha hz hw
    let ω := drop a
    have hω := untag_support Phi L a ha
    have hHon' : ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ k ∈ (List.finRange NU).map (key ω), ∃ salt : Key,
          u.nullifier = R0P.nullifierHash k salt := by
      intro u hu
      obtain ⟨i, salt, h⟩ := hHon ω hω u hu
      exact ⟨key ω i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
    rcases witnessWin_key_or_collision _ _ _ hHon' hw with ⟨x, w, hmem, hk⟩ | hc
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      exact Or.inl ⟨i, hRed i a ha hz ⟨x, w, hmem, hi.symm⟩⟩
    · exact Or.inr (hCollRed ω hω hc)
  have h3 : law.mass (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ≤
      (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle law (fun ω => key ω i) (aux i) (A i) N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe (A i) N (hCount i)))
  have hb : other + 3 * (m*4096 + 2^110) ≤ 2^112 := by
    rw [add_comm]
    exact (Nat.add_le_add_left ho _).trans (trigger_cost m (m*4096) (2^110) hm le_rfl le_rfl)
  have h := residual_charge L W G collFound (sampled_generated p (d*512) m start) hstep
  refine ⟨h,h.trans (add_le_add ?_ le_rfl)⟩
  exact (add_le_add (add_le_add h3 hCR.2.2) le_rfl).trans
    (residual_budget N QP e _ NU heq hp he hb hu (by rw [heq]; exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) hm)

#print axioms draw_witness_residual
end AspisE2E.F2Average
