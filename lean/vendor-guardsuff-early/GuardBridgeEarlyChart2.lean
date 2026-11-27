import GuardBridgeEarlyChartCore2

/-! Coefficient-one chart equivalence. The field premise is ADDED explicitly.
This closes only the abstract chart normalization, not its native producer. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyChart2
open PTOP.EarlyRows PTOP.GuardBridgeEarlyChartCore2
variable {F : Type*} [Field F]

/-- The model's coefficient-one chart, before flattening into native limbs. -/
def tailChart (n : Nat) (alpha : Fin n → F) : Chart F n →ₗ[F] Chart F n where
  toFun h := (h.1,fun i => tail (decodeRounds n alpha h.1 h.2 i))
  map_add' p q := by
    apply Prod.ext
    · rfl
    · funext i
      change tail (decodeRounds n alpha (p.1+q.1) (p.2+q.2) i)=_
      rw [decode_add]
      rfl
  map_smul' a p := by
    apply Prod.ext
    · rfl
    · funext i
      change tail (decodeRounds n alpha (a*p.1) (a • p.2) i)=_
      rw [decode_smul]
      rfl

theorem tailChart_injective (AddedTwoNonzero : (2 : F) ≠ 0)
    (n : Nat) (alpha : Fin n → F) : Function.Injective (tailChart n alpha) := by
  intro p q h
  change (p.1,fun i => tail (decodeRounds n alpha p.1 p.2 i)) =
    (q.1,fun i => tail (decodeRounds n alpha q.1 q.2 i)) at h
  have h0 := congrArg Prod.fst h
  have hr : decodeRounds n alpha p.1 p.2=decodeRounds n alpha q.1 q.2 := by
    apply rounds_tail_ext AddedTwoNonzero n alpha p.1
    · exact decode_boundaries n alpha p.1 p.2
    · rw [h0]; exact decode_boundaries n alpha q.1 q.2
    · intro i
      exact congrFun (congrArg Prod.snd h) i
  calc p = freeChart (p.1,decodeRounds n alpha p.1 p.2) := (decode_chart n alpha p).symm
       _ = freeChart (q.1,decodeRounds n alpha q.1 q.2) := by rw [hr,h0]
       _ = q := decode_chart n alpha q

/-- Pure chart normalization: neither a source dictionary nor a search premise. -/
def tailChartEquiv (AddedTwoNonzero : (2 : F) ≠ 0) (n : Nat) (alpha : Fin n → F) :
    Chart F n ≃ₗ[F] Chart F n :=
  LinearEquiv.ofBijective (tailChart n alpha)
    ⟨tailChart_injective AddedTwoNonzero n alpha,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (tailChart_injective AddedTwoNonzero n alpha)⟩

#print axioms tailChart_injective
#print axioms tailChartEquiv
end PTOP.GuardBridgeEarlyChart2
