import F2AverageCapacity

/-! Direct witness bound for the counted reduction at the headline
parameters. No salt law, trigger, answer factorization or query reserve
is required. Charge the remaining large fibres explicitly. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal IdealKeyRecovery F2Reduction
open UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
attribute [local irreducible] Finset.univ

theorem full_capacity (N U cap : Nat) (hN : N ≤ 2^113+2^33)
    (hu : U ≤ 2^32) (hc : U * cap ≤ 2^115*N + 2^31) :
    epsB4 U N + epsP2Coll N + U*((cap:ℚ)/p8) ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hN
  have hcap : (U:ℚ)*cap ≤ 2^115*N + 2^31 := by exact_mod_cast hc
  have hkeys : (U:ℚ) ≤ 2^32 := by exact_mod_cast hu
  have h1 := mul_le_mul_of_nonneg_right hkeys (by positivity : (0:ℚ) ≤ N + 1)
  have h2 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N)
  norm_num [epsB4,epsKeyRec,p8,epsP2Coll,MerkleForest.poseidon2BirthdayBound,
    MerkleForest.poseidon2DigestCard]
  linarith only [hcap,h1,h2,Nat.cast_nonneg (α := ℚ) N]

theorem schedule_capacity (N : Nat) :
    2^20 * (2^95*N + 2^11) ≤ 2^115*N + 2^31 := by omega

variable {Ω : Type} {U : Nat} {A Q T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, Ω → Q i → Option AspisRR.Public)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (F : Ω → Prop)

def win (w : Ω) := WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
  (handed w) (cands w)

def guessed (w : Ω) :=
  ∃ i, ((D i).toSim.toQAlg.toAlg.output (key w i) (aux i w)).1 = key w i

def uncovered (w : Ω) := win handed cands w ∧ ¬ guessed key aux D w ∧ ¬ F w

theorem win_candidate
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (handed w).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (cands w) → F w)
    (w : Ω) (hw : w ∈ L.weights.map Prod.fst) (he : win handed cands w) (hf : ¬ F w) :
    ∃ i x v, (x,v) ∈ cands w ∧ v.sk = key w i := by
  have hh : ∀ u ∈ (handed w).filterMap AspisRREnv.realSourceParser.parse,
      ∃ k ∈ (List.finRange U).map (key w), ∃ salt : Key,
        u.nullifier = R0P.nullifierHash k salt := by
    intro u hu
    obtain ⟨i, salt, h⟩ := hHon w hw u hu
    exact ⟨key w i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
  rcases witnessWin_key_or_collision _ _ _ hh he with ⟨x,v,hv,hk⟩ | hc
  · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
    exact ⟨i,x,v,hv,hi.symm⟩
  · exact False.elim (hf (hCollRed w hw hc))

theorem witness_overflow
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (handed w).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hOne : ∀ w ∈ L.weights.map Prod.fst, (cands w).length ≤ 1)
    (hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst, cands w = (D i).realCands (aux i w) (O i w))
    (NPre QA QP e NH cap : Nat) (hQ : NPre + QA ≤ QP)
    (hpre : ∀ i a pk nfs H, (qs H ((D i).pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ i a o H, (((D i).adv a).kdfQs o H).length ≤ QA)
    (hext : ∀ i r H, (qs H ((D i).ext r)).length ≤ 8000 * e)
    (hUnif : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hROM : ∀ i, KDFRandomOracle L (fun w => key w i) (aux i) (D i).toSim.toQAlg)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (cands w) → F w)
    (hCR : Poseidon2CR4Bound L.mass (QP + 8000*e + NH) epsP2Coll F)
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (hb : NH ≤ 2^112) (hu : U ≤ 2^32)
    (hc : U*cap ≤ 2^115*(QP + 8000*e + NH) + 2^31) :
    let N := QP + 8000*e + NH
    let E := uncovered key aux D handed cands F
    L.mass (win handed cands) ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 +
      L.mass (overflow L key aux D O E cap) := by
  intro N E
  have hCount (i : Fin U) : (D i).toSim.toQAlg.QCountLe N :=
    phase_count _ QP (8000*e) NH (phaseCounts_toSim_le (D i) NPre QA QP _ _ hQ
      (hpre i) (hadv i) (hext i))
  have hg : L.mass (guessed key aux D) ≤ epsB4 U N :=
    mass_exists_fin_le L (fun i w =>
      ((D i).toSim.toQAlg.toAlg.output (key w i) (aux i w)).1 = key w i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle L (fun w => key w i) (aux i) _ N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe _ N (hCount i)))
  have hr := missed_capacity L key aux D O E cap hUnif cands hOne hReal
    (fun w hw h => win_candidate L key handed cands F hHon hCollRed w hw h.1 h.2.2)
    (fun _ _ h => h.2.1)
  have hn : N ≤ 2^113+2^33 :=
    (Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul_left 8000 he)) hb).trans (by norm_num)
  have h := full_capacity N U cap hn hu hc
  apply le_trans _ (add_le_add h le_rfl)
  rw [add_assoc (epsB4 U N + epsP2Coll N)]
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L (fun w => guessed key aux D w ∨ F w) E).trans
    (add_le_add ((AspisRR.RealComposition.mass_or_le L _ _).trans (add_le_add hg hCR.2.2)) hr))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w _ hw
  by_cases g : guessed key aux D w
  · exact Or.inl (Or.inl g)
  by_cases f : F w
  · exact Or.inl (Or.inr f)
  exact Or.inr ⟨hw,g,f⟩

#print axioms full_capacity
#print axioms schedule_capacity
#print axioms win_candidate
#print axioms witness_overflow
end AspisE2E.F2Average
