import F2WitnessIdeal
import R1KeyedWitness

/-!
# F2KeyedWitness — the witness term of the keys-inside redirect experiment, with the reduction built

Job f2-restate, 10-11 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

`R1KeyedWitness.keyed_witness_term_le_N1` bounds the witness term of the averaged redirect theorem
(`AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_averaged_public_aux`, honest keys
drawn by the law `Phi` after the attacker is fixed) under mf2-3's per-algorithm hypotheses, for a
run type `D` that does not depend on the tape `i`.  In the redirect theorem the draw type
`Draw .. (MultiTable.Seed (compiledRows (sched i)))` DOES depend on `i`, so that lemma cannot be
instantiated there as stated.  This module:

1. `Law.sigmaD`, `sigmaD_mass`: the joint law "draw the tape `i`, then the run `d : D i`" for a
   dependent run type (`Σ i, D i`), with `tableLawExp Phi (fun i => (L i).mass (E i))` as its mass;
2. `keyed_witness_term_le_phased`: the keyed witness term is at most
   `epsB4 N_U N + epsP2Coll N` with `N = Q_P + 8000 e + N_hon`, for per-(permutation, extractor
   coins) three-phase reductions (`F2WitnessIdeal.SimPhases`), their `hRed` proved from the named
   premise `SimFaithful` and `hCount` from the phase counts, N1 part 1 through the random-oracle
   lemma `ideal_key_recovery_prob` (assumption `KDFRandomOracle`, per reduction);
3. `keyed_witness_term_at_range_phased`: the number at `N_U <= 2^32`, `Q_P <= 2^112`, `e <= 2^20`,
   `N_hon <= 2^112`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Keyed

open HonestCall
open AspisE2E.WitnessHardnessN1
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal
open AspisE2E.UtxoConservation (epsP2Coll)
open ManySpend.RrFinalM2 (tableLawExp)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open Classical

/-! ## 1. The joint law over a dependent run type -/

section SigmaD

variable {I : Type} {D : I → Type}

/-- Weights of the joint law. -/
def sigmaDWeights (Phi : Law I) (L : ∀ i, Law (D i)) : List ((Σ i, D i) × ℚ) :=
  Phi.weights.flatMap fun z => (L z.1).weights.map fun y => ((⟨z.1, y.1⟩ : Σ i, D i), z.2 * y.2)

private theorem sum_flatMap' {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_mul_left' {β : Type} (l : List β) (c : ℚ) (g : β → ℚ) :
    (l.map fun y => c * g y).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, ih, mul_add]

/-- The law "draw the tape `i` from `Phi`, then the run `d` from `L i`". -/
def Law.sigmaD (Phi : Law I) (L : ∀ i, Law (D i)) : Law (Σ i, D i) where
  weights := sigmaDWeights Phi L
  nonnegative := by
    intro z hz
    unfold sigmaDWeights at hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Phi.nonnegative a ha) ((L a.1).nonnegative y hy)
  normalized := by
    unfold sigmaDWeights
    rw [sum_flatMap']
    have : ∀ a ∈ Phi.weights,
        (((L a.1).weights.map fun y => ((⟨a.1, y.1⟩ : Σ i, D i), a.2 * y.2)).map Prod.snd).sum = a.2 := by
      intro a _
      rw [List.map_map]
      have h := sum_map_mul_left' (L a.1).weights a.2 Prod.snd
      simp only [Function.comp_def] at h ⊢
      rw [h, (L a.1).normalized, mul_one]
    rw [List.map_congr_left this]
    exact Phi.normalized

theorem sigmaD_mass (Phi : Law I) (L : ∀ i, Law (D i)) (E : ∀ i, D i → Prop) :
    (Law.sigmaD Phi L).mass (fun p => E p.1 p.2) = tableLawExp Phi (fun i => (L i).mass (E i)) := by
  unfold Law.mass Law.sigmaD sigmaDWeights tableLawExp
  rw [sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.map_map]
  have h := sum_map_mul_left' (L a.1).weights a.2
    (fun y => @ite ℚ (E a.1 y.1) (Classical.propDecidable _) y.2 0)
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_def]
  by_cases he : E a.1 y.1 <;> simp [he]

/-- The support of the joint law lies over the supports of the tape law and of the run laws. -/
theorem mem_sigmaD_support (Phi : Law I) (L : ∀ i, Law (D i)) (p : Σ i, D i)
    (hp : p ∈ (Law.sigmaD Phi L).weights.map Prod.fst) :
    p.1 ∈ Phi.weights.map Prod.fst ∧ p.2 ∈ (L p.1).weights.map Prod.fst := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  change z ∈ sigmaDWeights Phi L at hz
  unfold sigmaDWeights at hz
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

end SigmaD

/-! ## 2. The keyed witness term with the reduction built from phased simulators -/

theorem N_le_pow (QP e NH : Nat) (hQ : QP ≤ 2 ^ 112) (he : e ≤ 2 ^ 20) (hN : NH ≤ 2 ^ 112) :
    QP + 8000 * e + NH ≤ 2 ^ 114 := by
  have h1 : 8000 * e ≤ 8000 * 2 ^ 20 := Nat.mul_le_mul_left _ he
  have h2 : (2 : Nat) ^ 114 = 4 * 2 ^ 112 := by norm_num
  have h3 : (8000 : Nat) * 2 ^ 20 ≤ 2 ^ 112 := by norm_num
  omega

/-- **The keyed witness term, with the per-user reduction built.**  `Phi` draws the honest tape
(keys `key i`, salts, schedule) after the attacker is fixed; for each permutation `s` and extractor
coins `c'`, the run law `L s c' i` is drawn after the tape.  For each `(s, c')` and user `u`, `S s c' u`
is a three-phase reduction (adversary, extractor, honest data) that gets only `ownerKey` and the
nullifiers of salts of its choice plus auxiliary data.  Premises, all on the support of the joint law
`Phi ⋉ L s c'` (the experiment's own draws):

* `hG`: the per-tape witness term is the mass of the witness win (the unfolding of
  `witnessAdvantageAnyX` on the support of `Phi`);
* `hHon`: every handed statement's nullifier is an honest key's nullifier;
* `hOne`: at most one candidate per draw (`candidatesFirst_length_le_one` for `witnessAdversaryFirst`);
* `hFaith`: **named open premise** (independence of the honest transcript from the key, M-F2-6);
* `hPh`: the query counts of the phases (`Q_P`, `8000 e`, `N_hon`);
* `hUnif`: the key of user `u` is uniform and independent of the reduction's auxiliary data
  (`F2WitnessIdeal.keyUniformIndep_of_shift` for a product experiment);
* `hROM`: the random-oracle assumption for the key derivation, for each reduction;
* `hCollRed`, `hCR`: nullifier-sponge collisions and assumption N1 part 2 (`Poseidon2CR4Bound`). -/
theorem keyed_witness_term_le_phased {α C I : Type} [Fintype α] [Fintype C] {D : I → Type}
    (Phi : Law I) (G : Equiv.Perm α → C → I → ℚ)
    (L : Equiv.Perm α → C → ∀ i, Law (D i))
    (handed : Equiv.Perm α → C → (Σ i, D i) → List AspisRR.Public)
    (cands : Equiv.Perm α → C → (Σ i, D i) → List (AspisRR.Public × Wspend))
    (hG : ∀ s c', ∀ i ∈ Phi.weights.map Prod.fst,
      G s c' i = (L s c' i).mass (fun d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' ⟨i, d⟩) (cands s c' ⟨i, d⟩)))
    (NU : Nat) (key : I → Fin NU → Key)
    (hHon : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      ∀ u ∈ (handed s c' ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω.1 i) salt)
    (hOne : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      (cands s c' ω).length ≤ 1)
    (RAux RA1 RA2 : Fin NU → Type)
    (raux : Equiv.Perm α → C → ∀ u, (Σ i, D i) → RAux u)
    (S : Equiv.Perm α → C → ∀ u, SimPhases (RAux u) (RA1 u) (RA2 u))
    (QP e NH : Nat)
    (hFaith : ∀ s c' u,
      SimFaithful (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u) (cands s c') (S s c' u))
    (hPh : ∀ s c' u, PhaseCounts (S s c' u) QP (8000 * e) NH)
    (hUnif : ∀ s c' u, KeyUniformIndep (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u))
    (hROM : ∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u) (S s c' u).toQAlg)
    (collFound : Equiv.Perm α → C → (Σ i, D i) → Prop)
    (hCollRed : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) → collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigmaD Phi (L s c')).mass (QP + 8000 * e + NH) epsP2Coll
      (collFound s c')) :
    AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      epsB4 NU (QP + 8000 * e + NH) + epsP2Coll (QP + 8000 * e + NH) := by
  apply R1Keyed.permMean_mean_le _ _ (R1Keyed.epsB4_add_nonneg NU _)
  intro s c'
  have hcongr : tableLawExp Phi (G s c') =
      tableLawExp Phi (fun i => (L s c' i).mass (fun d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' ⟨i, d⟩) (cands s c' ⟨i, d⟩))) := by
    unfold tableLawExp
    congr 1
    apply List.map_congr_left
    intro z hz
    have hmem : z.1 ∈ Phi.weights.map Prod.fst := List.mem_map_of_mem hz
    rw [hG s c' z.1 hmem]
  rw [hcongr, ← sigmaD_mass Phi (L s c') (fun i d => WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' ⟨i, d⟩) (cands s c' ⟨i, d⟩))]
  exact witness_mass_le_phased (Law.sigmaD Phi (L s c')) NU (fun ω => key ω.1) (handed s c')
    (cands s c') (hHon s c') (hOne s c') RAux RA1 RA2 (raux s c') (S s c') QP e NH
    (hFaith s c') (hPh s c') (hUnif s c') (hROM s c') (collFound s c') (hCollRed s c') (hCR s c')

/-- At the plan's range the keyed witness term is a multiple of `2^-100`:
`((N+1)/2^115 + 3N/2^34) / 2^100` with `N = Q_P + 8000 e + N_hon`, for `N_U <= 2^32`,
`Q_P <= 2^112`, `e <= 2^20`, `N_hon <= 2^112`. -/
theorem keyed_witness_term_at_range_phased {α C I : Type} [Fintype α] [Fintype C]
    (Phi : Law I) (G : Equiv.Perm α → C → I → ℚ) (NU QP e NH : Nat)
    (hNU : NU ≤ 2 ^ 32) (hQ : QP ≤ 2 ^ 112) (he : e ≤ 2 ^ 20) (hN : NH ≤ 2 ^ 112)
    (hle : AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      epsB4 NU (QP + 8000 * e + NH) + epsP2Coll (QP + 8000 * e + NH)) :
    AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤
      ((((QP + 8000 * e + NH : Nat) : ℚ) + 1) / 2 ^ 115 +
        3 * ((QP + 8000 * e + NH : Nat) : ℚ) / 2 ^ 34) / 2 ^ 100 :=
  hle.trans (witness_term_at_range NU _ hNU (N_le_pow QP e NH hQ he hN))


/-- Composition step used by the end-to-end theorem: the redirect average is at most the average of
a larger event, which is at most `A + permMean (tableLawExp Phi (G s c'))`, and the witness term is
at most `ε`. -/
theorem keyed_final {α C I : Type} [Fintype α] [Fintype C] (Phi : Law I)
    (G : Equiv.Perm α → C → I → ℚ) (f g : I → ℚ) (A ε : ℚ)
    (hle : tableLawExp Phi f ≤ tableLawExp Phi g)
    (hAvg : tableLawExp Phi g ≤ A + AspisRRIdxLaw.permMean (fun s =>
      AspisV8R19.OracleResampling.mean (fun c' => tableLawExp Phi (G s c'))))
    (hW : AspisRRIdxLaw.permMean (fun s => AspisV8R19.OracleResampling.mean (fun c' =>
      tableLawExp Phi (G s c'))) ≤ ε) :
    tableLawExp Phi f ≤ A + ε := by
  linarith

end AspisE2E.F2Keyed

#print axioms AspisE2E.F2Keyed.sigmaD_mass
#print axioms AspisE2E.F2Keyed.mem_sigmaD_support
#print axioms AspisE2E.F2Keyed.N_le_pow
#print axioms AspisE2E.F2Keyed.keyed_witness_term_le_phased
#print axioms AspisE2E.F2Keyed.keyed_witness_term_at_range_phased
#print axioms AspisE2E.F2Keyed.keyed_final
