import F2AverageAccounting

/-! One specified combined event, with the batch replacing the old
collision experiment on triggered paths. All recovery programs and
their independence requirements stay on the original draw. -/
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

def outside {I : Type} {D : Record I → Type} (F : (Σ i, D i) → Prop) (a : Σ i, D i) :=
  F a ∧ ¬ long a

theorem combined_on_trigger {I : Type} {D : Record I → Type}
    (F : (Σ i, D i) → Prop) (n : Nat) (z : Tagged D (Batch n)) :
    combined n (outside F) z ↔
      if long (erase z) then distinctCollision (tupleOf (erase z).1).commit z.1.2
      else F (erase z) := by
  by_cases e : long (erase z) <;> simp [combined,withBatch,outside,e]

theorem draw_witness_generated {I : Type}
    (Phi : Law (Record I)) (sched : Record I → List CompiledPayment)
    (rest : ∀ i : Record I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (s : Equiv.Perm State) (coins : Bank.Coins)
    (k n m : Nat) (hk : k = 4096) (hn : n = 2^110) (hm : m ≤ 2^21)
    (g : Generated k m Phi) :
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
    (hCR : Poseidon2CR4Bound (augmented Phi L n).mass N epsP2Coll
      (combined n (outside collFound)))
    (QP e other : Nat) (heq : N = QP + 8000 * e + (other + 3 * (m*k+n)))
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (ho : other ≤ 2^109) (hu : NU ≤ 2^32),
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω) ∨ long ω) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 := by
  intro Ω L law NU key handed cands hHon Aux aux A N hRed hUnif hCount hROM
    collFound hCollRed hCR QP e other heq hp he ho hu
  have hstep : ∀ ω ∈ law.weights.map Prod.fst, ¬ long ω →
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS (handed ω) (cands ω) →
      (∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ∨ outside collFound ω := by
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
    · exact Or.inr ⟨hCollRed ω hω hz hc,hz⟩
  have h3 : law.mass (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i) ≤
      (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle law (fun ω => key ω i) (aux i) (A i) N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe (A i) N (hCount i)))
  have hb : other + 3 * (m*k+n) ≤ 2^112 := by
    rw [hk,hn,add_comm]
    exact (Nat.add_le_add_left ho _).trans (trigger_cost m (m*4096) (2^110) hm le_rfl le_rfl)
  have bound := charged_budget Phi L n
    (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω))
    (fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
    (outside collFound) hstep N QP e (other + 3 * (m*k+n)) NU heq hp he hb hu h3
  have hc : collisionError Phi L n (outside collFound) N = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    rw [le_sub_iff_add_le', ← withBatch_mass]
    exact hCR.2.2
  rw [zero_sampling Phi n g hk hn hm,hc,mul_zero,add_zero,add_zero] at bound
  exact bound

#print axioms combined_on_trigger
#print axioms draw_witness_generated
end AspisE2E.F2Average
