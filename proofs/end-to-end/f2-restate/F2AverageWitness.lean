import F2AverageCharge
import F2LawConcrete

/-! Specialize the averaged charge to the tagged draw used by F2Law.
Adapted from F2WitnessIdeal.witness_mass_le_ideal. Candidate recovery
is needed only off Z. Key independence and the ROM comparison still
use the original, unconditioned joint law. -/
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

theorem draw_witness_or_long {I H : Type}
    (Phi : Law I) (sched : I → List CompiledPayment)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (S : Finset H) (weight : H → ℚ) (c : H → Key → Key)
    (hwgt : ∀ h ∈ S, 0 ≤ weight h) (hs : ∑ h ∈ S, weight h ≤ 2^21)
    (k n : Nat) (hk : k = 4096) (hn : n = 2^110) :
    let Ω := Σ i, TapeDraw sched i
    let law := Law.sigmaD Phi (drawLaw sched rest b dom s coins)
    ∀ (Z : Ω → Prop) (NU : Nat) (key : Ω → Fin NU → Key)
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
    let T := ∑ h ∈ S, weight h * trigger (c h) k
    let C := ∑ h ∈ S, weight h * batchHit (c h) k n
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω) ∨ Z ω) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 +
        excess law Z T + 8/3 * deficit law Z collFound C := by
  intro Ω law Z NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e NH heq hp he hb hu T C
  have hstep : ∀ ω ∈ law.weights.map Prod.fst, ¬ Z ω →
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS (handed ω) (cands ω) →
      (∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ∨ collFound ω := by
    intro ω hω hz hw
    have hHon' : ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ k ∈ (List.finRange NU).map (key ω), ∃ salt : Key,
          u.nullifier = R0P.nullifierHash k salt := by
      intro u hu
      obtain ⟨i, salt, h⟩ := hHon ω hω u hu
      exact ⟨key ω i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
    rcases witnessWin_key_or_collision _ _ _ hHon' hw with ⟨x, w, hmem, hk⟩ | hc
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      exact Or.inl ⟨i, hRed i ω hω hz ⟨x, w, hmem, hi.symm⟩⟩
    · exact Or.inr (hCollRed ω hω hc)
  have h3 : law.mass (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ≤
      (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle law (fun ω => key ω i) (aux i) (A i) N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe (A i) N (hCount i)))
  exact campaign_charge law
    (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω))
    (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    Z collFound hstep N QP e NH NU heq hp he hb hu h3 hCR T C
      (trigger_weighted S weight c hwgt hs k n hk hn)

#print axioms draw_witness_or_long
end AspisE2E.F2Average
