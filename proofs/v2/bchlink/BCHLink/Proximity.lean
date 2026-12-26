import BCH.Bridge
import Geom.Codes

open scoped Classical V2.Sound.Concrete

namespace V2.Sound.Geom

/-- The field and finite enumeration are the instances in the payment model. -/
theorem v2_proximity : BCH25_Theorem_4_6 G :=
  bch25_theorem_4_6_proved G

private theorem fibre_card {I : Type} [Fintype I] {n : ℕ} (h : Fintype.card I = n) :
    Fintype.card (I × Fin 4) = n * 4 := by
  rw [Fintype.card_prod, h, Fintype.card_fin]

/-- The three exceptional sets are computed on the actual evaluation nodes.
Each bound is uniform over all candidate agreement subsets for the given words. -/
theorem v2_node_bounds (w : Fin 2 → Circle → G) (u : Fin 4 → Line₁ → G)
    (v : Fin 4 → Line₂ → G) :
    ({z | ¬ lifts v2Geometry.nodes.x 1024 101951 w z} : Finset G).card ≤ k0 ∧
    ({z | ¬ lifts v2Geometry.nodes.y 255 25488 u z} : Finset G).card ≤ k1 ∧
    ({z | ¬ lifts v2Geometry.nodes.z 63 6372 v z} : Finset G).card ≤ k2 := by
  have last : Fintype.card Line₂ = 524288 := Fintype.card_fin _
  have first : Fintype.card Line₁ = 2097152 := fibre_card last
  have circle : Fintype.card Circle = 8388608 := fibre_card first
  exact ⟨v2_proximity Row.circle field_tower.2 circle _ v2Geometry.nodes.ix w,
    v2_proximity Row.first field_tower.2 first _ v2Geometry.nodes.iy u,
    v2_proximity Row.second field_tower.2 last _ v2Geometry.nodes.iz v⟩

#print axioms v2_proximity
#print axioms v2_node_bounds

end V2.Sound.Geom
