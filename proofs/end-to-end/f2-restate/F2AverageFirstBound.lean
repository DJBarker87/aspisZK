import F2AverageFirstReply

/-! Charge the original simulator and keep only reached public differences
on the residual draws, without any factorization premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal IdealKeyRecovery F2Reduction F2Law
open UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ

variable {Ω : Type} {U : Nat} {A Q T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, Ω → Q i → Option AspisRR.Public)
    (obs : Ω → Observation) (F R : Ω → Prop)

def cutLoss (QA : Nat) (w : Ω) :=
  R w ∧ ¬ guessed key aux D w ∧ ∃ i, firstKey (obs w).cands = key w i ∧
    diverges (O i w) ((D i).ans (aux i w) ((D i).table (aux i w) (key w i)))
      ((D i).adv (aux i w)) QA

theorem cut_bound
    (hR : ∀ w, R w → obsWin obs w ∧ ¬ F w)
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst,
      (obs w).cands = (D i).realCands (aux i w) (O i w))
    (NPre QA QP e NH : Nat) (hQ : NPre + QA ≤ QP)
    (hpre : ∀ i a pk nfs H, (qs H ((D i).pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ i a o H, (((D i).adv a).kdfQs o H).length ≤ QA)
    (hext : ∀ i r H, (qs H ((D i).ext r)).length ≤ 8000 * e)
    (hUnif : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hROM : ∀ i, KDFRandomOracle L (fun w => key w i) (aux i) (D i).toSim.toQAlg)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w) :
    L.mass R ≤ epsB4 U (QP + 8000*e + NH) + L.mass (cutLoss key aux D O obs R QA) := by
  let N := QP + 8000*e + NH
  have hCount (i : Fin U) : (D i).toSim.toQAlg.QCountLe N :=
    phase_count _ QP (8000*e) NH (phaseCounts_toSim_le (D i) NPre QA QP _ _ hQ
      (hpre i) (hadv i) (hext i))
  have hg : L.mass (guessed key aux D) ≤ epsB4 U N :=
    mass_exists_fin_le L (fun i w =>
      ((D i).toSim.toQAlg.toAlg.output (key w i) (aux i w)).1 = key w i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle L (fun w => key w i) (aux i) _ N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe _ N (hCount i)))
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L (guessed key aux D) _).trans
    (add_le_add hg le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw hr
  by_cases g : guessed key aux D w
  · exact Or.inl g
  obtain ⟨i,x,v,hv,hk⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw (hR w hr).1 (hR w hr).2
  have ha := firstKey_unique _ _ (obs w).one ⟨x,v,hv,hk⟩
  refine Or.inr ⟨hr,g,i,ha,candidate_diverges _ _ _ _ _ (hadv i _ _ _) ?_ (fun h => g ⟨i,h⟩)⟩
  rw [← hReal i w hw]
  exact ha

theorem cut_budget (N t b : Nat) (hn : N ≤ 2^113+2^33)
    (c d : ℚ) (hc : c ≤ 2^20 * ((min 8000 (N+1):Nat)/p8))
    (hd : d ≤ 2^20 * (((t*b:Nat):ℚ)/p8))
    (h : min 8000 (N+1) + t*b ≤ 2^95*N + 2^11) :
    epsP2Coll N + c + d + epsB4 (2^20) N ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  rw [add_comm _ (epsB4 _ _),add_assoc (epsP2Coll N),← add_assoc]
  apply le_trans _ (full_capacity N (2^20) (2^95*N + 2^11) hn (by norm_num) (schedule_capacity N))
  apply add_le_add le_rfl
  apply (add_le_add hc hd).trans
  rw [← mul_add,← add_div,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ p8_pos.le
  exact_mod_cast h

#print axioms cut_bound
#print axioms cut_budget
end AspisE2E.F2Average
