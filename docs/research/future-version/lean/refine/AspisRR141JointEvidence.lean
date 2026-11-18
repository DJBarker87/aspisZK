import AspisRR141Seeded
import AspisRR141FreshHit
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141.Seeded
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141 AspisGeneric
attribute [local instance] Classical.propDecidable

def hitScore (r : View I A Pi) : ℚ :=
  if touched (Hidden shared det r.2 (freshCache shared r.1))
    (programmed det r.2 H) (suffix r.2) then 1 else 0

/-- Every possible fresh run has the same five-ask bound. -/
theorem honest_bounded (s : A) : Bounded 5 (honest (fun _ => s)) := by
  simp [Bounded,honest]

private def fullTape (rest v : Fin 3 → A) : Fin 5 → A :=
  ![rest 0,v 1,rest 1,v 2,rest 2]

private theorem extension (rest v : Fin 3 → A) :
    extend (0:A) (fullTape rest v) = tape rest v := by
  funext j
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n+5 => simp [extend,fullTape,tape]

/-- A literal permutation of six independent coordinates: no encoding or
conditioning. Rest: positions 0,2,4. Block: coin, positions 1,3. -/
private def packing : ((Fin 3 → A) × (Fin 3 → A)) ≃ (A × (Fin 5 → A)) where
  toFun x := (x.2 0,fullTape x.1 x.2)
  invFun x := (![x.2 0,x.2 2,x.2 4],![x.1,x.2 1,x.2 3])
  left_inv x := by
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext j; fin_cases j <;> rfl

/-- The product used by the bound is exactly uniform coins followed by the
causal fresh program. This is an all-tests identity, not just a mass check. -/
theorem joint_sampling_law (test : View I A Pi → ℚ) :
    mean (fun rest : Fin 3 → A => mean (fun v : Fin 3 → A =>
      test (run (v 0) (tape rest v)))) =
    mean (fun s : A => freshMean shared H (honest (fun _ => s)) test) := by
  have law := mean_equiv packing (fun x => test (run x.1 (extend (0:A) x.2)))
  change mean (fun x : (Fin 3 → A) × (Fin 3 → A) =>
    test (run (x.2 0) (extend (0:A) (fullTape x.1 x.2)))) =
    mean (fun x : A × (Fin 5 → A) => test (run x.1 (extend (0:A) x.2))) at law
  have left := mean_prod (fun (rest : Fin 3 → A) (v : Fin 3 → A) =>
    test (run (v 0) (extend (0:A) (fullTape rest v))))
  have right := mean_prod (fun (s : A) (v : Fin 5 → A) =>
    test (run s (extend (0:A) v)))
  have joint := left.symm.trans (law.trans right)
  simp only [extension] at joint
  apply joint.trans
  apply mean_congr
  intro s
  exact finite_tape_law shared H 0 5 (honest (fun _ => s)) (honest_bounded s) test

theorem source_guess_hit (s : A) (u : Nat → A) :
    touched (Hidden shared det (run s u).2 (freshCache shared (run s u).1))
      (programmed det (run s u).2 H) (suffix (run s u).2) ↔ s = 0 := by
  simp [touched,suffix,Hidden,shared,det,run_formula,freshCache,cache,put,source,leaf,parent,eq_comm]

/-- Nontriviality on the ACTUAL causal fresh law with the seed sampled once. -/
theorem positive_hit_mass :
    mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) = 1/8 ∧
    (0:ℚ) < 1/8 := by
  rw [← joint_sampling_law]
  have point : ∀ rest v, hitScore (run (v 0) (tape rest v)) =
      if v 0 = 0 then (1:ℚ) else 0 := by
    intro rest v
    simp only [hitScore,source_guess_hit]
  simp_rw [point]
  constructor
  · rw [mean_const,mean_vector_succ]
    simp only [Fin.cons_zero,mean_const]
    norm_num [mean]
  · norm_num

/-- The bound is computed from the FINAL theorem with ALL its premises
instantiated: B=3 (one seed and two private answers), W=1, |A|=8. -/
theorem seeded_bound :
    mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) ≤ 3/7 := by
  rw [← joint_sampling_law]
  let weight : (Fin 3 → A) → ℚ := fun _ => 1/(Fintype.card (Fin 3 → A):ℚ)
  have nonneg : ∀ x, 0 ≤ weight x := by intro x; norm_num [weight]
  have normalized : ∑ x, weight x = 1 := by norm_num [weight]
  have bound := fresh_hit_bound weight nonneg normalized 3 1 coins slots
    (fun (_ : Fin 3 → A) (v : Fin 3 → A) (_ : Unit) => v 0) tape rest_product
    shared (fun _ => H) honest (fun _ => address_only) det (fun _ => suffix) windows
    window_map (by intro rest v; simp [suffix,eval,windows,source]) (by norm_num)
  change (∑ rest, weight rest * mean (fun v : Fin 3 → A =>
    hitScore (run (v 0) (tape rest v)))) ≤ _ at bound
  have same : (∑ rest, weight rest * mean (fun v : Fin 3 → A =>
      hitScore (run (v 0) (tape rest v)))) =
      mean (fun rest : Fin 3 → A => mean (fun v : Fin 3 → A =>
        hitScore (run (v 0) (tape rest v)))) := by
    change (∑ rest, (1/(Fintype.card (Fin 3 → A):ℚ)) *
      mean (fun v : Fin 3 → A => hitScore (run (v 0) (tape rest v)))) =
      (∑ rest, mean (fun v : Fin 3 → A => hitScore (run (v 0) (tape rest v)))) /
        (Fintype.card (Fin 3 → A):ℚ)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro rest _
    ring
  rw [same] at bound
  norm_num at bound ⊢
  exact bound

/-- Explicit causal-law replacement of Round140.causal_joint_masses.
The old inequality concerned removed, whose cache lookup is absent here. -/
def programmedLeakScore (l : A) (r : View I A Pi) : ℚ :=
  if r.2.1 = 0 ∧ r.1[1]?.map Prod.snd = some l ∧
    programmed det r.2 H (leaf r.2.1) ≠ r.2.2.1 then 1 else 0

theorem causal_programmed_joint_masses :
    mean (fun s : A => freshMean shared H (honest (fun _ => s)) (programmedLeakScore 0)) = 0 ∧
    mean (fun s : A => freshMean shared H (honest (fun _ => s)) (programmedLeakScore 1)) = 0 := by
  have point : ∀ l s u, programmedLeakScore l (run s u) = 0 := by
    intro l s u
    simp [programmedLeakScore,run_formula,programmed,det]
  constructor <;> rw [← joint_sampling_law] <;> simp only [point,mean_const]

theorem suffix_window_budget (rest v : Fin 3 → A) :
    ((eval (programmed det (run (v 0) (tape rest v)).2 H)
      (suffix (run (v 0) (tape rest v)).2)).1.flatMap (fun r => windows r.1)).length ≤ 1 := by
  simp [suffix,eval,windows,source]

/-- One joint satisfier of the complete premise conjunction and its result,
including Alias tapes; no no-Alias restriction appears. -/
theorem joint_satisfier :
    AddressOnly coins slots shared H honest ∧
    (∀ s, Coverage shared det (honest (fun _ => s)) H) ∧
    (∀ rest v i, hidden rest v i → ∃ k, v k ∈ windows i) ∧
    (∀ rest v w, SameRest coins slots (fun _ : Unit => v 0) (fun _ : Unit => w 0)
      (tape rest v) (tape rest w)) ∧
    (∀ rest v, ((eval (programmed det (run (v 0) (tape rest v)).2 H)
      (suffix (run (v 0) (tape rest v)).2)).1.flatMap (fun r => windows r.1)).length ≤ 1) ∧
    (1 < Fintype.card A) ∧
    (∀ s, Bounded 5 (honest (fun _ => s))) ∧
    (mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) ≤ 3/7) ∧
    (mean (fun s : A => freshMean shared H (honest (fun _ => s)) hitScore) = 1/8) :=
  ⟨address_only,coverage,window_map,rest_product,suffix_window_budget,by norm_num,
    honest_bounded,seeded_bound,positive_hit_mass.1⟩

#print axioms honest_bounded
#print axioms joint_sampling_law
#print axioms source_guess_hit
#print axioms positive_hit_mass
#print axioms seeded_bound
#print axioms causal_programmed_joint_masses
#print axioms suffix_window_budget
#print axioms joint_satisfier
end AspisRR.Round141.Seeded
