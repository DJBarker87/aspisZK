import F2AverageWitness
import F2AverageWeights

/-! The two explicit source discrepancies on the actual tagged draw.
No per-history collision bound is assumed. -/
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

theorem draw_witness_by_history {I H : Type} [DecidableEq H]
    (Phi : Law I) (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (reach : H → ℚ) (c : H → Key → Key)
    (k n : Nat) (hk : k = 4096) (hn : n = 2^110) :
    let Ω := Σ i, TapeDraw sched i
    let law := Law.sigmaD Phi (drawLaw sched rest b dom s coins)
    ∀ (history : Ω → H) (Z : Ω → Prop) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (hRed : ∀ i, ∀ ω ∈ law.weights.map Prod.fst, ¬ Z ω →
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (A i))
    (collFound : Ω → Prop)
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → collFound ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll collFound)
    (QP e NH : Nat) (heq : N = QP + 8000 * e + NH)
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (hb : NH ≤ 2^112) (hu : NU ≤ 2^32),
    let S := (law.weights.map fun y => history y.1).toFinset
    let z := fun h => law.mass (fun a => Z a ∧ history a = h)
    let d := fun h => law.mass (fun a => (Z a ∧ collFound a) ∧ history a = h)
    let p := fun h => (FiniteLaw.uniformLaw (Fin n → Key)).mass (distinctCollision (c h))
    (∀ h ∈ S, 0 ≤ reach h) → (∑ h ∈ S, reach h) ≤ 2^21 →
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω) ∨ Z ω) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 +
        (∑ h ∈ S, max 0 (z h - reach h * trigger (c h) k)) +
        8/3 * (∑ h ∈ S, max 0 (z h * p h - d h)) := by
  intro Ω law history Z NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e NH heq hp he hb hu S z d p hr hs
  let w := fun h => min (reach h) (z h / trigger (c h) k)
  obtain ⟨hw,hwSum,ha,hd⟩ := first_history_weights law history Z collFound reach c k n hr hs
  have bound := draw_witness_or_long Phi sched rest b dom s coins S w c hw hwSum k n hk hn
    Z NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM collFound hCollRed hCR
    QP e NH heq hp he hb hu
  exact bound.trans (add_le_add (add_le_add le_rfl ha)
    (mul_le_mul_of_nonneg_left hd (by norm_num)))

#print axioms draw_witness_by_history
end AspisE2E.F2Average
