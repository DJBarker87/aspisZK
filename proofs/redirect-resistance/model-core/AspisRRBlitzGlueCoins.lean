import AspisRRBlitzGlueLaw
import AspisRRBlitzGlueUniformCore

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealHidden
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {Secrets Q A Seed X Y : Type}

def mapLaw (f : X → Y) (law : HonestCall.Law X) : HonestCall.Law Y where
  weights := law.weights.map (fun z => (f z.1, z.2))
  nonnegative := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact law.nonnegative w hw
  normalized := by simpa only [List.map_map, Function.comp_def] using law.normalized

theorem ws_mapLaw (f : X → Y) (law : HonestCall.Law X) (g : Y → ℚ) :
    ws (mapLaw f law).weights g = ws law.weights (fun x => g (f x)) := by
  simp only [ws, mapLaw, List.map_map, Function.comp_def]

def pointLaw (x : X) : HonestCall.Law X where
  weights := [(x,1)]
  nonnegative := by intro z hz; simp only [List.mem_singleton] at hz; subst z; exact zero_le_one
  normalized := by simp

@[simp] theorem ws_pointLaw (x : X) (f : X → ℚ) : ws (pointLaw x).weights f = f x := by simp [pointLaw, ws]

def uniformLaw (X : Type) [Fintype X] [Nonempty X] : HonestCall.Law X where
  weights := Finset.univ.toList.map (fun x => (x, (Fintype.card X : ℚ)⁻¹))
  nonnegative := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hz
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  normalized := by
    simp only [List.map_map, Function.comp_def, Finset.sum_map_toList, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem ws_uniformLaw [Fintype X] [Nonempty X] (f : X → ℚ) :
    ws (uniformLaw X).weights f = avg f := by
  classical
  simp only [ws, uniformLaw, List.map_map, Function.comp_def, Finset.sum_map_toList]
  rw [← Finset.mul_sum]
  unfold avg
  exact (div_eq_inv_mul _ _).symm

/-- Independent uniforms on the first n simulator coin pairs; fixed tail.
All other fields of the arbitrary base draw are retained. -/
def useCoins (n : Nat) (zero : Seed × Seed) (d : Draw Secrets Q A Seed) (v : Fin n → Seed × Seed) : Draw Secrets Q A Seed :=
  {d with simSamplerCoins := fun i => if h : i < n then (v ⟨i,h⟩).1 else zero.1,
          simCodeCoins := fun i => if h : i < n then (v ⟨i,h⟩).2 else zero.2}

theorem useCoins_update (n k : Nat) (zero σ : Seed × Seed) (d : Draw Secrets Q A Seed)
    (v : Fin n → Seed × Seed) (hk : k < n) :
    setCoins (useCoins n zero d v) k σ = useCoins n zero d (Function.update v ⟨k,hk⟩ σ) := by
  have h1 : (fun i => if i = k then σ.1 else (useCoins n zero d v).simSamplerCoins i) =
      (useCoins n zero d (Function.update v ⟨k,hk⟩ σ)).simSamplerCoins := by
    funext i
    by_cases hi : i = k
    · subst i; simp [useCoins, hk]
    · by_cases hin : i < n <;> simp [useCoins, Function.update, hi, hin, Fin.ext_iff]
  have h2 : (fun i => if i = k then σ.2 else (useCoins n zero d v).simCodeCoins i) =
      (useCoins n zero d (Function.update v ⟨k,hk⟩ σ)).simCodeCoins := by
    funext i
    by_cases hi : i = k
    · subst i; simp [useCoins, hk]
    · by_cases hin : i < n <;> simp [useCoins, Function.update, hi, hin, Fin.ext_iff]
  unfold setCoins
  simp only [useCoins] at h1 h2 ⊢
  rw [h1,h2]

theorem useCoins_tail (n k : Nat) (zero : Seed × Seed) (d : Draw Secrets Q A Seed)
    (v : Fin n → Seed × Seed) (hk : ¬ k < n) :
    setCoins (useCoins n zero d v) k zero = useCoins n zero d v := by
  have h1 : (fun i => if i = k then zero.1 else (useCoins n zero d v).simSamplerCoins i) =
      (useCoins n zero d v).simSamplerCoins := by
    funext i
    by_cases hi : i = k
    · subst i; simp [useCoins, hk]
    · simp [hi]
  have h2 : (fun i => if i = k then zero.2 else (useCoins n zero d v).simCodeCoins i) =
      (useCoins n zero d v).simCodeCoins := by
    funext i
    by_cases hi : i = k
    · subst i; simp [useCoins, hk]
    · simp [hi]
  unfold setCoins
  rw [h1,h2]

variable [Fintype Seed] [Nonempty Seed]

def coinMarginal (n : Nat) (zero : Seed × Seed) (k : Nat) : HonestCall.Law (Seed × Seed) :=
  if k < n then uniformLaw (Seed × Seed) else pointLaw zero

def independentCoins (base : HonestCall.Law (Draw Secrets Q A Seed)) (n : Nat) (zero : Seed × Seed) :
    HonestCall.Law (Draw Secrets Q A Seed) :=
  mapLaw (fun z => useCoins n zero z.1 z.2) (pairLaw base (uniformLaw (Fin n → Seed × Seed)))

/-- No resampling hypothesis: an explicit finite family/other-coins × simulator-coins product. -/
theorem independentCoins_resample (base : HonestCall.Law (Draw Secrets Q A Seed)) (n : Nat) (zero : Seed × Seed) :
    CoinResample (independentCoins base n zero) (coinMarginal n zero) := by
  intro k ev
  change (independentCoins base n zero).mass ev = ws (independentCoins base n zero).weights
    (fun d => (coinMarginal n zero k).mass (fun σ => ev (setCoins d k σ)))
  simp only [mass_ws, independentCoins, ws_mapLaw, pairLaw, ws_pair, ws_uniformLaw]
  by_cases hk : k < n
  · simp only [coinMarginal, if_pos hk, ws_uniformLaw]
    apply congrArg (ws base.weights)
    funext d
    simpa only [useCoins_update n k zero _ d _ hk] using
      avg_update (B := Seed × Seed) (⟨k,hk⟩ : Fin n) (fun v => ind (ev (useCoins n zero d v)))
  · simp only [coinMarginal, if_neg hk, ws_pointLaw, useCoins_tail n k zero _ _ hk]
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.independentCoins_resample
#print axioms AspisRR.BlitzGlue.independentCoins_resample
end
