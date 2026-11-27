import GuardBridgeEarlySourceChart

/-! The chart's nonzero-two condition is already implied by retained geometry.
It is not an additional premise of the headline. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyGeometry3
open PTOP.EarlyRows PTOP.SpecAttemptPivot PTOP.GuardBridgeEarlyLimbs
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E] [Algebra f K]
  [AddCommGroup A]

theorem embedding_two (embedding : K →+* E) : embedding (2:K)=(2:E) :=
  map_ofNat embedding 2

/-- Pure ring-hom transport, isolated from the record projection. -/
theorem two_nonzero_of_embedding (embedding : K →+* E) (h : (2:E) ≠ 0) :
    (2:K) ≠ 0 := by
  intro hz
  apply h
  calc (2:E) = embedding (2:K) := (embedding_two embedding).symm
       _ = embedding 0 := by rw [hz]
       _ = 0 := map_zero embedding

theorem two_nonzero_of_geo (pivot : Fin 10 → Bool)
    (c : SpecAttempt.Public K E Ch 10 64 22) (AddedGeometry : geo pivot c) :
    (2 : K) ≠ 0 := by
  have htwo : (2 : E) ≠ 0 := AddedGeometry.2.2.2.2.2.2.2.2.2.1
  exact two_nonzero_of_embedding c.embedding htwo

/-- Exact required datum, with no added field premise beyond the headline's
existing geometry and its retained quartic basis k. -/
def coordinates_of_geo (pivot : Fin 10 → Bool)
    (c : SpecAttempt.Public K E Ch 10 64 22) (AddedGeometry : geo pivot c)
    (k : K ≃ₗ[f] (Fin 4 → f)) : Chart K 10 ≃+ (Fin 1084 → f) :=
  earlySearchCoordinates (two_nonzero_of_geo pivot c AddedGeometry) c.alpha k

#print axioms two_nonzero_of_embedding
#print axioms two_nonzero_of_geo
#print axioms coordinates_of_geo
end PTOP.GuardBridgeEarlyGeometry3
