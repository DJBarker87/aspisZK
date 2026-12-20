import Geom.CircleBasis
import P7.Air
import P9.Node

/-!
# Concrete Aspis V2 `Geometry M F G` and `Codes v2Geometry` proof

This module assembles the concrete Aspis V2 circle geometry `v2Geometry : Geometry M F G`,
proves `v2Codes : Codes v2Geometry`, and establishes exact equality between the resulting
abstract verifier weights (`queryWeight`, `oodWeight`, `nodes.y`, `inv₀`, `inv₁`) and the
concrete formulas implemented by the pinned V2 verifier (`domain.rs`, `fast_domain.rs`,
`fold.rs`, `basis.rs`, `f5w24_one_tx.rs`, `f5w24_weights.rs`, and `AspisV2/Funs.lean`).
-/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.Geom

open V2.Sound (M F G)
open V2.Sound.IOP

/-- Canonical base-to-quintic embedding `M →+* F`. -/
abbrev bHom : M →+* F := algebraMap M F

/-- Canonical quintic-to-decic embedding `F →+* G`. -/
abbrev eHom : F →+* G := algebraMap F G

/-- Composite base-to-decic embedding `M →+* G`. -/
abbrev toG : M →+* G := eHom.comp bHom

theorem two_ne_zero_F : (2 : F) ≠ 0 :=
  fun h => two_ne_zero_M (bHom.injective (by simpa only [map_ofNat, map_zero] using h))

theorem two_ne_zero_G : (2 : G) ≠ 0 :=
  fun h => two_ne_zero_M (toG.injective (by simpa only [map_ofNat, map_zero] using h))

theorem four_ne_zero_G : (4 : G) ≠ 0 := by
  rw [show (4 : G) = 2 * 2 by ring]
  exact mul_ne_zero two_ne_zero_G two_ne_zero_G

/-- Concrete V2 evaluation nodes on the circle (`2^23` points), first-fold line (`2^21` points),
and second-fold line (`2^19` points), embedded into `G`. -/
def v2Nodes : Nodes G where
  x c := toG (tNode c)
  y u := toG (yNode u)
  z v := toG (zNode v)
  ix := toG.injective.comp tNode_inj
  iy := toG.injective.comp yNode_inj
  iz := toG.injective.comp zNode_inj

/-- Concrete V2 first-fold inverse (`fold::phi` with `(1 + t^2)^512` stereographic rescaling). -/
def v2Inv₀ (u : Line₁) : (Lane → G) ≃ (Lane → G) :=
  @inv₀Equiv G _ two_ne_zero_G (toG (fibrePt u).1) (toG (fibrePt u).2)
    (fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512)
    (fun h => fibrePt_fst_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => fibrePt_snd_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun s => pow_ne_zero 512 (fun h => one_add_sq_ne_zero_M (tNode (u, s))
      (toG.injective (by simpa only [map_add, map_one, map_pow, map_zero] using h))))

/-- Concrete V2 second-fold inverse (`line_sums_half_g` + `projected_f5` butterfly). -/
def v2Inv₁ (v : Line₂) : (Lane → G) ≃ (Lane → G) :=
  @inv₁Equiv G _ two_ne_zero_G (toG (lineX v)) (toG (lineY v)) (toG (lineZ v))
    (fun h => lineX_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineY_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineZ_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))

theorem parityMap_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (P : K₁[X]) :
    parityMap K₂ (P.map φ) = φ (parityMap K₁ P) := by
  rw [parityMap_apply, parityMap_apply, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_map, φ.map_mul, φ.map_pow, φ.map_neg, φ.map_one]

/-- Total coefficient reader inverting `circleBasis K` on its range and returning `0` outside. -/
def readCoeff (K : Type) [Field K] (P : K[X]) : IOP.Row → K :=
  if h : ∃ c, (circleBasis K).poly c = P then h.choose else 0

theorem readCoeff_circleBasis {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : IOP.Row → K) :
    readCoeff K ((circleBasis K).poly c) = c := by
  unfold readCoeff
  split_ifs with h
  · exact circleBasis_inj h2 h.choose_spec
  · exact (h ⟨c, rfl⟩).elim

theorem readCoeff_map {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (h2₁ : (2 : K₁) ≠ 0) (h2₂ : (2 : K₂) ≠ 0) (φ : K₁ →+* K₂) (P : K₁[X]) (i : IOP.Row) :
    readCoeff K₂ (P.map φ) i = φ (readCoeff K₁ P i) := by
  by_cases h : ∃ c : IOP.Row → K₁, (circleBasis K₁).poly c = P
  · obtain ⟨c, rfl⟩ := h
    rw [circleBasis_map, readCoeff_circleBasis h2₂, readCoeff_circleBasis h2₁]
  · have hnot : ¬ ∃ c : IOP.Row → K₂, (circleBasis K₂).poly c = P.map φ := by
      rintro ⟨c₂, hc₂⟩
      have hdeg : P.natDegree ≤ 1024 := by
        rw [← Polynomial.natDegree_map_eq_of_injective φ.injective, ← hc₂]
        exact circleBasis_natDegree c₂
      have hpar : parityMap K₁ P = 0 := by
        apply φ.injective
        rw [← parityMap_map, ← hc₂, parityMap_circleBasis, map_zero]
      exact h (circleBasis_spans h2₁ P hdeg hpar)
    unfold readCoeff
    rw [dite_eq_right_iff.mpr (fun hc => (hnot hc).elim),
      dite_eq_right_iff.mpr (fun hc => (h hc).elim), Pi.zero_apply, Pi.zero_apply, map_zero]

/-- The actual Aspis V2 circle geometry over `(M, F, G)`. -/
def v2Geometry : Geometry M F G where
  b := bHom
  e := eHom
  t := tNode
  nodes := v2Nodes
  circle := circleBasis G
  line := lineBasis G
  last := lastBasis G
  inv₀ := v2Inv₀
  inv₁ := v2Inv₁
  read := readCoeff F
  baseRead := readCoeff M
  parity := parityMap G

private theorem v2_second_localEval (c : Mid → G) (v : Line₂) (a : Lane) :
    v2Inv₁ v (fun k => ((lineBasis G).poly c).eval (toG (yNode (v, k)))) a =
      ((lastBasis G).poly (fun t => c (t, a))).eval (toG (zNode v)) := by
  refine lineBasis_localEval two_ne_zero_G
    (fun h => lineX_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineY_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => lineZ_ne_zero v (toG.injective (h.trans (map_zero toG).symm)))
    (fun k => toG (yNode (v, k)))
    (congrArg toG (yNode_fibre_0 v))
    (by rw [yNode_fibre_1, map_neg])
    (by rw [yNode_fibre_2, map_neg])
    (congrArg toG (yNode_fibre_3 v))
    (by simp only [lineZ, map_sub, map_mul, map_pow, map_ofNat, map_one])
    (by have := congrArg toG (double_lineY v)
        simpa only [map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg] using this)
    (fun k => by
      have hD : (Dpoly G 2).eval (toG (yNode (v, k))) =
          8 * (toG (yNode (v, k))) ^ 4 - 8 * (toG (yNode (v, k))) ^ 2 + 1 := by
        simp only [Dpoly, dblPoly, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        ring
      have hphi := congrArg toG (phi_eval_yNode v k)
      simpa only [hD, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using hphi)
    c a

/-- Proof that `v2Geometry` satisfies all axioms of `V2.Sound.IOP.Codes`. -/
theorem v2Codes : Codes v2Geometry where
  coord _ := rfl
  first := {
    degree := lineBasis_degree two_ne_zero_G
    injective := lineBasis_inj two_ne_zero_G
    spans := lineBasis_spans two_ne_zero_G
    upper := circleBasis_natDegree
    localEval := fun c i j => circleBasis_localEval two_ne_zero_G toG i c j
  }
  second := {
    degree := lastBasis_degree two_ne_zero_G
    injective := lastBasis_inj two_ne_zero_G
    spans := lastBasis_spans two_ne_zero_G
    upper := lineBasis_degree two_ne_zero_G
    localEval := v2_second_localEval
  }
  readBase := readCoeff_map two_ne_zero_M two_ne_zero_F bHom
  parityZero := parityMap_circleBasis
  inverse := fun p hp hpar => by
    dsimp only [v2Geometry] at hpar ⊢
    have hparF : parityMap F p = 0 := by
      apply eHom.injective
      rw [← parityMap_map, hpar, map_zero]
    obtain ⟨c, rfl⟩ := circleBasis_spans two_ne_zero_F p hp hparF
    rw [readCoeff_circleBasis two_ne_zero_F, circleBasis_map]
  four := four_ne_zero_G

/-! ### Exact correspondence with the pinned V2 verifier formulas -/

/-- The first-fold line node `v2Geometry.nodes.y i` agrees with `V2.ZK.Honest.Trial.Domain.node i`
(`fast_domain.rs` / `P9/Node.lean`). -/
theorem v2Geometry_yNode_eq_domain_node (i : Line₁) :
    v2Geometry.nodes.y i = toG (V2.ZK.Honest.Trial.Domain.node i) :=
  congrArg toG (yNode_eq_domain_node i)

/-- The last-layer query weight in `Payment.completeAir` evaluates the exact Chebyshev-product
polynomial `N_j(z_v)` (`f5w24_one_tx.rs:1031-1039`). -/
theorem v2Geometry_queryWeight_eq (s : Payment.Statement) (v : Line₂) (j : Tail) :
    (Payment.completeAir s v2Geometry).queryWeight v j = (NpolyK G 6 j.val).eval (toG (zNode v)) := by
  change ((lastBasis G).poly (Pi.single j (1 : G))).eval (toG (zNode v)) = _
  rw [lastBasis_apply]
  have hsum : (∑ t : Tail, C ((Pi.single j (1 : G) : Tail → G) t) * NpolyK G 6 t.val) =
      NpolyK G 6 j.val := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ htj; simp [Pi.single_eq_of_ne htj]
    · intro h; exact (h (mem_univ j)).elim
  rw [hsum]

/-- Circle-lane factor `[1, y, x, x*y]` used by `PointWeightsF5W24::raw` (`f5w24_weights.rs:182-259`). -/
def laneFactor {K : Type} [Field K] (x y : K) (b : Lane) : K :=
  if b.val = 0 then 1
  else if b.val = 1 then y
  else if b.val = 2 then x
  else x * y

attribute [local irreducible] NpolyK

/-- `Payment.oodWeight v2Geometry t` equals the exact `PointWeightsF5W24::raw` formula evaluated at
the stereographic circle point `x = (1 - t^2)/(1 + t^2)`, `y = 2t/(1 + t^2)` (`quintic.rs:594-607`,
`f5w24_weights.rs:182-259`). -/
theorem v2Geometry_oodWeight_eq (t : F) (m : Mid) (b : Lane) :
    let x : G := (1 - eHom t ^ 2) / (1 + eHom t ^ 2)
    let y : G := (2 * eHom t) / (1 + eHom t ^ 2)
    Payment.oodWeight v2Geometry t (m, b) =
      laneFactor x y b * (NpolyK G 8 (4 * m.1.val + m.2.val)).eval (2 * x ^ 2 - 1) := by
  intro x y
  have hdenF : (1 + t ^ 2) ^ 512 ≠ 0 := Payment.denominator t
  have h1F : 1 + t ^ 2 ≠ 0 := fun h => hdenF (by rw [h]; exact zero_pow (by decide))
  have htG : 1 + eHom t ^ 2 ≠ 0 := fun h => h1F (eHom.injective (by
    simpa only [map_add, map_one, map_pow, map_zero] using h))
  have hdenG : (1 + eHom t ^ 2) ^ 512 ≠ 0 := pow_ne_zero 512 htG
  unfold Payment.oodWeight Payment.basisWeight
  change ((circleBasis G).poly (Pi.single (m, b) (1 : G))).eval (eHom t) /
      eHom ((1 + t ^ 2) ^ 512) = _
  rw [circleBasis_eval two_ne_zero_G (Pi.single (m, b) (1 : G)) htG]
  have hmap : eHom ((1 + t ^ 2) ^ 512) = (1 + eHom t ^ 2) ^ 512 := by
    simp only [map_pow, map_add, map_one]
  rw [hmap, mul_div_cancel_left₀ _ hdenG]
  have hline (b' : Lane) :
      ((lineBasis G).poly (fun m' => (Pi.single (m, b) (1 : G) : IOP.Row → G) (m', b'))).eval
          (2 * ((1 - eHom t ^ 2) / (1 + eHom t ^ 2)) ^ 2 - 1) =
        if b' = b then (NpolyK G 8 (4 * m.1.val + m.2.val)).eval (2 * x ^ 2 - 1) else 0 := by
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceIte]
      rw [lineBasis_apply]
      have hsum : (∑ m' : Mid, C ((Pi.single (m, b') (1 : G) : IOP.Row → G) (m', b')) *
          NpolyK G 8 (4 * m'.1.val + m'.2.val)) = NpolyK G 8 (4 * m.1.val + m.2.val) := by
        rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
        · simp
        · intro m' _ hm'
          have hne : (m', b') ≠ (m, b') := fun h => hm' (congrArg Prod.fst h)
          simp [Pi.single_eq_of_ne hne]
      rw [hsum]
    · simp only [hbb, ↓reduceIte]
      have hzero : (fun m' => (Pi.single (m, b) (1 : G) : IOP.Row → G) (m', b')) = 0 := by
        funext m'
        have hne : (m', b') ≠ (m, b) := fun h => hbb (congrArg Prod.snd h)
        simp [Pi.single_eq_of_ne hne]
      rw [hzero, map_zero, eval_zero]
  dsimp only
  rw [hline 0, hline 1, hline 2, hline 3]
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
    rcases b with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [laneFactor, x, y]

/-- After removing the stereographic factor `(1 + t^2)^512`, `v2Geometry.inv₀ u` equals the exact
four-point circle fold `fold::phi` (`fold.rs:15-26`, `f5w24_one_tx.rs:84-90,118-125`). -/
theorem v2Geometry_inv₀_matches_phi (u : Line₁) (w : Lane → G) (j : Lane) :
    let ds : Lane → G := fun s => (1 + (toG (tNode (u, s))) ^ 2) ^ 512
    let xu : G := toG (fibrePt u).1
    let yu : G := toG (fibrePt u).2
    v2Geometry.inv₀ u (fun s => ds s * w s) j =
      if j.val = 0 then (w 0 + w 1 + w 2 + w 3) / 4
      else if j.val = 1 then (w 0 - w 1 - w 2 + w 3) / (4 * yu)
      else if j.val = 2 then (w 0 + w 1 - w 2 - w 3) / (4 * xu)
      else (w 0 - w 1 + w 2 - w 3) / (4 * xu * yu) := by
  intro ds xu yu
  have hds (s : Lane) : ds s ≠ 0 := pow_ne_zero 512 (fun h => one_add_sq_ne_zero_M (tNode (u, s))
    (toG.injective (by simpa only [map_add, map_one, map_pow, map_zero] using h)))
  change inv₀Fun xu yu ds (fun s => ds s * w s) j = _
  unfold inv₀Fun
  simp only [mul_div_cancel_left₀ _ (hds 0), mul_div_cancel_left₀ _ (hds 1),
    mul_div_cancel_left₀ _ (hds 2), mul_div_cancel_left₀ _ (hds 3)]

#print axioms v2Nodes
#print axioms v2Geometry
#print axioms v2Codes
#print axioms v2Geometry_yNode_eq_domain_node
#print axioms v2Geometry_queryWeight_eq
#print axioms v2Geometry_oodWeight_eq
#print axioms v2Geometry_inv₀_matches_phi

end V2.Sound.Geom
