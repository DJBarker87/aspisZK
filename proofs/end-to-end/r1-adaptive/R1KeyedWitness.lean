import E2EWitnessHardnessN1
import RrFinalM2Avg
import AspisRRIdxLawPerm
import AspisV8R19.OracleResampling

/-! # R1 / M-F2-3 composition: the witness term of the KEYED redirect theorem

The redirect theorem `AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_averaged_public_aux`
(on this base, `AspisRRPageOut3Contract.lean:324-484`) already states redirect resistance for an
experiment in which the honest schedule is DRAWN by a law `Phi : Law I` after the attacker is fixed:
the attacker is `camp (publicSchedule (sched i)) (aux i)`, a fixed function of the public schedule and
public auxiliary data. Taking `I` to be the honest wallet's tape (keys and salts; `R1AdaptiveWallet`)
and `sched i` the payments the wallet builds from it for a FIXED instruction list, the honest
nullifier keys are drawn inside the experiment, which is obstruction O1 of `MF2-3-RESULT.md`
section 3 removed at the level of the experiment.

Its witness term has the shape
`permMean (fun s => mean (fun c' => tableLawExp Phi (fun i => if hi : i ∈ supp then
   witnessAdvantageAnyX ... (lawB s c' i) ... else 0)))`, that is `tableLawExp Phi (G s c')` for
the function `G s c' i` given by that `if`.
This file proves, for that shape:

* `Law.sigma` / `sigma_mass`: the joint law "draw the tape `i`, then the run `d`" and
  `tableLawExp Phi (fun i => (L i).mass (E i)) = (sigma Phi L).mass E`;
* `permMean_mean_le`: a bound uniform in `(s, c')` bounds the double average;
* `keyed_witness_term_le_N1`: if for every `(s, c')` the joint law satisfies the premises of
  `witness_mass_le_N1` (mf2-3), the keyed witness term is at most `N_U (N+1)/p^8 + 3N²/(2p^8)`;
* `honest_check_count_le_80`: the counted relation check `checkP` of one honest payment makes at most
  80 Poseidon2 permutation calls (34 input + 3 change + 3 output + 40 append); this measures the
  per-payment part of `N_hon` (see the result doc for what that measurement does and does not cover).

Open obligations are exactly the premises of `witness_mass_le_N1` for the joint law: `hRed`,
`hUnif`, `hCount` (the reduction algorithm, plan item 3 / M-F2-6), `hHon`, `hCollRed`, and N1
itself (`hN1`, `hCR`). N1 is a named hypothesis (mf2-3, per-algorithm reading); no
ideal-permutation proof of it is given here. No new assumption. -/

set_option autoImplicit false

namespace R1Keyed

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation (epsP2Coll)
open ManySpend.RrFinalM2 (tableLawExp)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open Classical

/-! ## Joint law: tape first, then the run -/

section Sigma

variable {I D : Type}

/-- Weights of the joint law. -/
def sigmaWeights (Phi : Law I) (L : I → Law D) : List ((I × D) × ℚ) :=
  Phi.weights.flatMap fun z => (L z.1).weights.map fun y => ((z.1, y.1), z.2 * y.2)

private theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_mul_left {β : Type} (l : List β) (c : ℚ) (g : β → ℚ) :
    (l.map fun y => c * g y).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, ih, mul_add]

def Law.sigma (Phi : Law I) (L : I → Law D) : Law (I × D) where
  weights := sigmaWeights Phi L
  nonnegative := by
    intro z hz
    unfold sigmaWeights at hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Phi.nonnegative a ha) ((L a.1).nonnegative y hy)
  normalized := by
    unfold sigmaWeights
    rw [sum_flatMap]
    have : ∀ a ∈ Phi.weights,
        (((L a.1).weights.map fun y => ((a.1, y.1), a.2 * y.2)).map Prod.snd).sum = a.2 := by
      intro a _
      rw [List.map_map]
      have h := sum_map_mul_left (L a.1).weights a.2 Prod.snd
      simp only [Function.comp_def] at h ⊢
      rw [h, (L a.1).normalized, mul_one]
    rw [List.map_congr_left this]
    exact Phi.normalized

theorem sigma_mass (Phi : Law I) (L : I → Law D) (E : I → D → Prop) :
    (Law.sigma Phi L).mass (fun p => E p.1 p.2) = tableLawExp Phi (fun i => (L i).mass (E i)) := by
  unfold Law.mass Law.sigma sigmaWeights tableLawExp
  rw [sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.map_map]
  have h := sum_map_mul_left (L a.1).weights a.2
    (fun y => @ite ℚ (E a.1 y.1) (Classical.propDecidable _) y.2 0)
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_def]
  by_cases he : E a.1 y.1 <;> simp [he]

end Sigma

/-! ## Averages of a uniformly bounded quantity -/

theorem finAvg_le {X : Type} [Fintype X] (f : X → ℚ) (eps : ℚ) (h0 : 0 ≤ eps) (h : ∀ x, f x ≤ eps) :
    (∑ x, f x) / (Fintype.card X : ℚ) ≤ eps := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with hc | hc
  · simp [hc, h0]
  · have hcq : (0 : ℚ) < (Fintype.card X : ℚ) := by exact_mod_cast hc
    rw [div_le_iff₀ hcq]
    have := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) => h x)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith

theorem permMean_mean_le {α C : Type} [Fintype α] [Fintype C]
    (T : Equiv.Perm α → C → ℚ) (eps : ℚ) (h0 : 0 ≤ eps) (h : ∀ s c', T s c' ≤ eps) :
    AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' => T s c')) ≤ eps := by
  unfold AspisRRIdxLaw.permMean
  apply finAvg_le _ _ h0
  intro s
  unfold AspisV8R19.OracleResampling.mean
  exact finAvg_le _ _ h0 (h s)

theorem epsB4_add_nonneg (NU N : Nat) : 0 ≤ epsB4 NU N + epsP2Coll N := by
  have h1 : 0 ≤ epsB4 NU N := by
    unfold epsB4 epsKeyRec p8; positivity
  have h2 : 0 ≤ epsP2Coll N := by
    unfold epsP2Coll AspisE2E.MerkleForest.poseidon2BirthdayBound; positivity
  linarith

/-! ## The keyed witness term under N1 -/

/-- The witness term of the keyed redirect theorem, in its exact averaging shape, is at most
`epsB4 NU N + epsP2Coll N`, provided that for every `(s, c')` the per-tape witness advantage is the
mass of a witness win under a per-tape run law (`hG`, on the support of `Phi`) and the joint law
`Law.sigma Phi (L s c')` satisfies the premises of `witness_mass_le_N1`. -/
theorem keyed_witness_term_le_N1 {α C I D : Type} [Fintype α] [Fintype C]
    (Phi : Law I) (G : Equiv.Perm α → C → I → ℚ)
    (L : Equiv.Perm α → C → I → Law D)
    (handed : Equiv.Perm α → C → I × D → List AspisRR.Public)
    (cands : Equiv.Perm α → C → I × D → List (AspisRR.Public × Wspend))
    (hG : ∀ s c', ∀ i ∈ Phi.weights.map Prod.fst,
      G s c' i = (L s c' i).mass (fun d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' (i, d)) (cands s c' (i, d))))
    (NU N : Nat) (key : I → Fin NU → Key)
    (hHon : ∀ s c' (ω : I × D), ∀ u ∈ (handed s c' ω).filterMap AspisRREnv.realSourceParser.parse,
      ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω.1 i) salt)
    (Aux : Fin NU → Type) (aux : Equiv.Perm α → C → ∀ i, I × D → Aux i)
    (alg : Equiv.Perm α → C → ∀ i, KeyRecoveryAlg (Aux i))
    (hRed : ∀ s c' i (ω : I × D), (∃ x w, (x, w) ∈ cands s c' ω ∧ w.sk = key ω.1 i) →
      ((alg s c' i).output (key ω.1 i) (aux s c' i ω)).1 = key ω.1 i)
    (hUnif : ∀ s c' i, KeyUniformIndep (Law.sigma Phi (L s c')) (fun ω => key ω.1 i) (aux s c' i))
    (hCount : ∀ s c' i, (alg s c' i).CountLe N)
    (hN1 : ∀ s c' i, N1KeyRecovery (Law.sigma Phi (L s c')) (fun ω => key ω.1 i) (aux s c' i) (alg s c' i) N)
    (collFound : Equiv.Perm α → C → I × D → Prop)
    (hCollRed : ∀ s c' ω, RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) →
      collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigma Phi (L s c')).mass N epsP2Coll (collFound s c')) :
    AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      epsB4 NU N + epsP2Coll N := by
  apply permMean_mean_le _ _ (epsB4_add_nonneg NU N)
  intro s c'
  have hcongr : tableLawExp Phi (G s c') =
      tableLawExp Phi (fun i => (L s c' i).mass (fun d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' (i, d)) (cands s c' (i, d)))) := by
    unfold tableLawExp
    congr 1
    apply List.map_congr_left
    intro z hz
    have hmem : z.1 ∈ Phi.weights.map Prod.fst := List.mem_map_of_mem hz
    rw [hG s c' z.1 hmem]
  rw [hcongr, ← sigma_mass Phi (L s c') (fun i d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' (i, d)) (cands s c' (i, d)))]
  exact witness_mass_le_N1 (Law.sigma Phi (L s c')) NU (fun ω => key ω.1) (handed s c') (cands s c')
    (hHon s c') Aux (aux s c') (alg s c') N (hRed s c') (hUnif s c') (hCount s c') (hN1 s c')
    (collFound s c') (hCollRed s c') (hCR s c')

/-- At the plan's range the keyed witness term is at most `2^-100 ((N+1)/2^115 + 3N/2^34)`. -/
theorem keyed_witness_term_at_range {α C I D : Type} [Fintype α] [Fintype C]
    (Phi : Law I) (G : Equiv.Perm α → C → I → ℚ) (NU N : Nat) (hNU : NU ≤ 2 ^ 32) (hN : N ≤ 2 ^ 114)
    (hle : AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      epsB4 NU N + epsP2Coll N) :
    AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      (((N : ℚ) + 1) / 2 ^ 115 + 3 * (N : ℚ) / 2 ^ 34) / 2 ^ 100 :=
  hle.trans (witness_term_at_range NU N hNU hN)

/-! ## Measuring the honest part of `N`: one payment's relation check -/

open AspisE2E.ExtractorCost R0P AspisR1 AspisR1.SpendRelation AspisWideTower AspisV8R15.ExactTowerBase in
/-- The counted copy of the spend-relation check makes at most 80 permutation calls on any
statement and witness (input check 34, change commitment 3, variant output 3, append check 40). -/
theorem honest_check_count_le_80 {K : Type} [Field K] [DecidableEq K]
    (π : Perm K) (pub : Public K) (w : Witness K) :
    (checkP π pub w).2 ≤ 80 := by
  have h1 := inputCheckP_snd_le π pub (w.inputValue.val : K) w.sk w.salt w.path w.pair
  have h2 := variantOutputCheckP_snd_le π pub w
  have h3 := appendCheckP_snd_le π pub
  have h4 : (changeCommitmentP π pub w).2 = 3 := by
    unfold changeCommitmentP; exact noteCommitmentP_snd _ _ _ _ _
  unfold checkP
  simp only []
  omega

end R1Keyed

#print axioms R1Keyed.sigma_mass
#print axioms R1Keyed.permMean_mean_le
#print axioms R1Keyed.keyed_witness_term_le_N1
#print axioms R1Keyed.keyed_witness_term_at_range
#print axioms R1Keyed.honest_check_count_le_80
