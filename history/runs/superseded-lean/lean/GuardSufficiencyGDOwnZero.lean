import GuardSufficiencySourceNativePQ
import GuardSufficiencyPhysicalDetection

/-! The literal canonical G/D source has zero M-own data. This discharges
the pointwise own-zero source equation, without a determinant/rank premise. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyGDOwnZero
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpec
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencyPhysicalDetection
open PTOP.GuardSufficiencySourceSlots PTOP.GuardSufficiencyColumnProjection
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
variable {f K E Ch : Type} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

theorem column_mOwn_zero (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (C : Columns K 10)
    (ColumnsMZero : ∀ j : Fin 10, C (mLane j)=0) :
    mOwn (decodeOwn baseRead
      (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
        c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C))=0 := by
  let v := columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
    c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C
  have hc (p : Fin 3) (j : Fin 10) : v.1.2.2.1 p (mLane j)=0 := by
    dsimp only [v]
    rw [column_claims]
    change mle (C (mLane j)) (claimPoints c.shift (List.ofFn c.alpha) p)=0
    rw [ColumnsMZero]
    exact (mleL (F:=K) (n:=10) (claimPoints c.shift (List.ofFn c.alpha) p)).map_zero
  have hd (j : Fin 10) : v.1.2.2.2 (mLane j)=0 := by
    dsimp only [v]
    rw [column_claims]
    change extraL (extraCoefficients c.order c.first) _ _ (C (mLane j))=0
    rw [ColumnsMZero]
    exact map_zero _
  have he (p : Fin 2) (j : Fin 10) : v.2.1 p (mLane j)=0 := by
    dsimp only [v]
    rw [column_late]
    unfold lateMap
    change circleL (c.zx p) (c.zy p) (coefficient c.order (C (mLane j)))=0
    rw [ColumnsMZero,map_zero,map_zero]
  have ho (q : Fin 22) (s : Fin 4) (j : Fin 10) : v.2.2.2.1 q s (mLane j)=0 := by
    dsimp only [v]
    rw [column_late]
    unfold lateMap
    change fibreL (c.cx q) (c.cy q) (coefficient c.order (C (mLane j))) s=0
    rw [ColumnsMZero,map_zero,map_zero]
    rfl
  change mOwn (decodeOwn baseRead v)=0
  apply Prod.ext
  · funext p j
    fin_cases p
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using hc 0 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using hc 1 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using hc 2 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using hd j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using he 0 j
    · simpa [mOwn,decodeOwn,keptIndex,mLane] using he 1 j
  · funext q s j
    change baseRead (v.2.2.2.1 q s (mIndex j))=0
    have hi : mIndex j=mLane j := rfl
    rw [hi,ho,map_zero]

/-- Exact own-zero equation on the canonical aggregate source used in g153. -/
theorem gd_source_mOwn_zero (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (q : Fin 1024 → E) :
    mOwn (decodeOwn baseRead
      (sL pivot (PTOP.ConcreteSources.aSource base 10) c (gdA base c.order pair c.gamma q)))=0 := by
  have hz (j : Fin 10) : sourceC pivot (PTOP.ConcreteSources.aSource base 10) c
      (gdA base c.order pair c.gamma q) (mLane j)=0 := by
    unfold sourceC
    rw [gdA_source,gd_balancedColumns,gd_aColumns]
    funext row
    have hn27 : (mLane j).val ≠ 27 := by dsimp [mLane]; omega
    have hn28 : (mLane j).val ≠ 28 := by dsimp [mLane]; omega
    simp [gdColumns,Fin.ext_iff,hn27,hn28]
  unfold sL fullL
  apply column_mOwn_zero baseRead pivot c _ hz

#print axioms column_mOwn_zero
#print axioms gd_source_mOwn_zero
end PTOP.GuardSufficiencyGDOwnZero
