import GuardSufficiencyKernelEquations
import GuardSufficiencyGammaSeparation

/-! Physical zero detection from the actual M-own and aggregate slot maps.
This replaces a supplied physical-factorization identity by G/D separation.
It concerns the specified typed producer, not native field representation. -/
noncomputable section
set_option synthInstance.maxSize 4096
open scoped BigOperators
namespace PTOP.GuardSufficiencyPhysicalDetection
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyTypedDecoder
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencyKernelEquations
open PTOP.GuardSufficiencyGammaSeparation
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

abbrev MOwn (f K : Type*) := (Fin 6 → Fin 10 → K) × (Fin 22 → Fin 4 → Fin 10 → f)

def mOwn : Own f K →ₗ[f] MOwn f K where
  toFun x := ((fun p j => x.1 p ⟨j.val,by omega⟩),fun q s => (x.2 q s).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mOwn_dimension [FiniteDimensional f K] (k : K ≃ₗ[f] (Fin 4 → f)) :
    Module.finrank f (MOwn f K)=1120 := by
  have hk : Module.finrank f K=4 := by simpa using k.finrank_eq
  simp [MOwn,Module.finrank_pi_fintype,hk]

theorem mOwn_zero_entries (baseRead : K →ₗ[f] f) (x : Full K E 10 64 22)
    (AddedMZero : mOwn (decodeOwn baseRead x)=0) :
    (∀ p j, x.1.2.2.1 p (mLane j)=0) ∧
    (∀ j, x.1.2.2.2 (mLane j)=0) ∧
    (∀ p j, x.2.1 p (mLane j)=0) ∧
    (∀ q s j, baseRead (x.2.2.2.1 q s (mLane j))=0) := by
  have h (p : Fin 6) (j : Fin 10) := congrFun (congrFun (congrArg Prod.fst AddedMZero) p) j
  refine ⟨?_,?_,?_,?_⟩
  · intro p j
    fin_cases p
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using h 0 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using h 1 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using h 2 j
  · intro j
    simpa [mOwn,decodeOwn,keptIndex,mLane] using h 3 j
  · intro p j
    fin_cases p
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using h 4 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using h 5 j
  · intro q s j
    have hv := congrFun (congrFun (congrFun (congrArg Prod.snd AddedMZero) q) s) j
    simpa [mOwn,decodeOwn,mIndex,mLane] using hv

/-- No early-head hypothesis is used: physicalEncoding erases it. Zero-u,
typed M originals, the actual M-own map and actual aggregate slots suffice. -/
theorem physical_zero_of_m_slots
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (gamma^27)) (pair (gamma^28)) ≠ 0)
    (x : Full K E 10 64 22) (AddedZeroU : extractU x=0)
    (AddedBaseRecover : ∀ q s j, algebraMap f K (baseRead (x.2.2.2.1 q s (mLane j)))=
      x.2.2.2.1 q s (mLane j))
    (AddedMZero : mOwn (decodeOwn baseRead x)=0)
    (AddedSlotsZero : slotsMap (algebraMap K E) gamma x=0) :
    physicalEncoding k e baseRead graph x=0 := by
  rcases mOwn_zero_entries baseRead x AddedMZero with ⟨hmc,hmd,hme,hmo⟩
  have huc (p : Fin 3) (i : Fin 17) : x.1.2.2.1 p (uLane i)=0 :=
    congrFun (congrFun (congrArg (fun u : URecord K 22 => u.1.1) AddedZeroU) p) i
  have hud (i : Fin 17) : x.1.2.2.2 (uLane i)=0 :=
    congrFun (congrArg (fun u : URecord K 22 => u.1.2) AddedZeroU) i
  have hue (p : Fin 2) (i : Fin 17) : x.2.1 p (uLane i)=0 :=
    congrFun (congrFun (congrArg (fun u : URecord K 22 => u.2.1) AddedZeroU) p) i
  have huo (q : Fin 22) (s : Fin 4) (i : Fin 17) : x.2.2.2.1 q s (uLane i)=0 :=
    congrFun (congrFun (congrFun (congrArg (fun u : URecord K 22 => u.2.2) AddedZeroU) q) s) i
  have hp := congrArg Prod.fst AddedSlotsZero
  have hc : x.1.2.2.1=0 := by
    funext p
    apply batch_zero_lanes pair gamma _ AddedDet (huc p) (hmc p)
    fin_cases p
    · simpa [slotsMap,preparedParts] using congrFun hp 1
    · simpa [slotsMap,preparedParts] using congrFun hp 2
    · simpa [slotsMap,preparedParts] using congrFun hp 3
  have hd : x.1.2.2.2=0 := by
    apply batch_zero_lanes pair gamma _ AddedDet hud hmd
    simpa [slotsMap,preparedParts] using congrFun hp 4
  have he : x.2.1=0 := by
    funext p
    apply batch_zero_lanes pair gamma _ AddedDet (hue p) (hme p)
    fin_cases p
    · simpa [slotsMap,preparedParts] using congrFun hp 5
    · simpa [slotsMap,preparedParts] using congrFun hp 6
  have ho : x.2.2.2.1=0 := by
    funext q s
    apply batch_zero_lanes pair gamma _ AddedDet (huo q s)
    · intro j
      have h := AddedBaseRecover q s j
      rw [hmo q s j,map_zero] at h
      exact h.symm
    · have h := congrFun (congrFun
        (congrArg (fun v : FoldSlots E 64 22 => v.2.2.2.2.1) AddedSlotsZero) q) s
      exact h
  have hi : x.2.2.1=0 := by
    simpa [slotsMap,preparedParts] using congrFun hp 0
  have ht : x.2.2.2.2=0 := by
    apply Prod.ext
    · exact congrArg (fun v : FoldSlots E 64 22 => v.2.1) AddedSlotsZero
    · apply Prod.ext
      · exact congrArg (fun v : FoldSlots E 64 22 => v.2.2.1) AddedSlotsZero
      · apply Prod.ext
        · exact congrArg (fun v : FoldSlots E 64 22 => v.2.2.2.1) AddedSlotsZero
        · exact congrArg (fun v : FoldSlots E 64 22 => v.2.2.2.2.2) AddedSlotsZero
  have hm : decodeOwn baseRead x=0 := by
    apply Prod.ext
    · funext p j
      fin_cases p <;> simp [decodeOwn,hc,hd,he]
    · ext <;> simp [decodeOwn,ho]
  have hr : decodeRecord baseRead graph x=0 := by
    change ((decodeOwn baseRead x,(x.2.2.1,x.2.2.2.2)),graph x.2.2.2.2.2.2.1)=0
    rw [hm,hi,ht]
    simp
  change (typedCoordinates k e).symm (decodeRecord baseRead graph x)=0
  rw [hr,map_zero]

#print axioms mOwn_dimension
#print axioms mOwn_zero_entries
#print axioms physical_zero_of_m_slots
end PTOP.GuardSufficiencyPhysicalDetection
