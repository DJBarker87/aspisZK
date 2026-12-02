import GuardSufficiencyKernelTransport

/-! Unconditional zero-u and typed original-opening structure of the actual
sL producer. The early oracle shape is irrelevant to these late projections.
Native source/field representation is not identified here. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencySourceStructure
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E] [AddCommGroup A]
  [Algebra f K]

theorem source_zero_u (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) :
    extractU (sL pivot aSource c a)=0 := by
  unfold sL fullL
  exact own_u_zero c.order c.first pivot c.inactive c.alpha c.shift
    c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries
    c.cx c.cy c.nodes c.w (balanceColumnsAt pivot c.inactive (aSource a))

theorem source_original_entry (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) (q : Fin 22) (s : Fin 4) (j : Fin 10) :
    (sL pivot aSource c a).2.2.2.1 q s (mLane j) =
      fibreL (c.cx q) (c.cy q) (coefficient c.order
        (aColumns (balanceColumnsAt pivot c.inactive (aSource a)) (mLane j))) s := by
  unfold sL fullL columnRecord lateMap originals aProject
  rfl

theorem source_originals_base (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c) (a : A) (q : Fin 22) (s : Fin 4) (j : Fin 10) :
    (sL pivot aSource c a).2.2.2.1 q s (mLane j) ∈ base := by
  let C := aColumns (balanceColumnsAt pivot c.inactive (aSource a))
  have hCt : C ∈ typedColumns base := by
    dsimp only [C]
    rw [← balance_a]
    exact balance_typed pivot base c.inactive _ (AddedSourceTyping a)
  rw [source_original_entry]
  change fibreL (c.cx q) (c.cy q) (coefficient c.order (C (mLane j))) s ∈ base
  exact opening_base base c AddedGeometryBase _
    (fun r => hCt (mLane j) (by dsimp [mLane]; omega) r) q s

theorem source_base_recover (baseRead : K →ₗ[f] f)
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c) (a : A) (q : Fin 22) (s : Fin 4) (j : Fin 10) :
    algebraMap f K (baseRead ((sL pivot aSource c a).2.2.2.1 q s (mLane j))) =
      (sL pivot aSource c a).2.2.2.1 q s (mLane j) :=
  AddedBaseRead _ (source_originals_base pivot base aSource c AddedSourceTyping AddedGeometryBase a q s j)

#print axioms source_zero_u
#print axioms source_original_entry
#print axioms source_originals_base
#print axioms source_base_recover
end PTOP.GuardSufficiencySourceStructure
