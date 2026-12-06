import GuardSufficiencyLiteralEquations

/-! Decoder from Full to the typed physical section. Reading a base opening
uses an explicit f-linear baseRead; its correctness on base-valued openings
is a separate named field dictionary. No such identity is presumed for a
general extension-field value. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencySectionDecoder
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.GuardSufficiencyOwnEquations
open PTOP.GuardSufficiencySharedEquations PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyPhysicalEquations PTOP.GuardSufficiencyLiteralEquations
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

def keptIndex (j : Fin 13) : Fin 29 := ⟨16+j.val,by omega⟩
def mIndex (j : Fin 10) : Fin 29 := ⟨16+j.val,by omega⟩
def auxIndex (j : Fin 3) : Fin 29 := ⟨26+j.val,by omega⟩

def decodeOwn (baseRead : K →ₗ[f] f) : Full K E 10 64 22 →ₗ[f] Own f K where
  toFun x :=
    (![fun j => x.1.2.2.1 0 (keptIndex j),
       fun j => x.1.2.2.1 1 (keptIndex j),
       fun j => x.1.2.2.1 2 (keptIndex j),
       fun j => x.1.2.2.2 (keptIndex j),
       fun j => x.2.1 0 (keptIndex j),
       fun j => x.2.1 1 (keptIndex j)],
     fun q s => (fun j => baseRead (x.2.2.2.1 q s (mIndex j)),
       fun j => x.2.2.2.1 q s (auxIndex j)))
  map_add' x y := by
    apply Prod.ext
    · funext p j
      fin_cases p <;> simp
    · ext <;> simp [map_add]
  map_smul' a x := by
    apply Prod.ext
    · funext p j
      fin_cases p <;> simp
    · ext <;> simp [map_smul]

def decodeRecord (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) :
    Full K E 10 64 22 →ₗ[f] Record f K E where
  toFun x := ((decodeOwn baseRead x,(x.2.2.1,x.2.2.2.2)),graph x.2.2.2.2.2.2.1)
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext
      · exact map_add (decodeOwn baseRead) x y
      · rfl
    · exact map_add graph _ _
  map_smul' a x := by
    apply Prod.ext
    · apply Prod.ext
      · exact map_smul (decodeOwn baseRead) a x
      · rfl
    · exact map_smul graph a _

/-- Recovering a kept-lane extension only needs the erased trace to be zero. -/
theorem kept_roundtrip (v : Fin 29 → K)
    (AddedTraceZero : ∀ l : Fin 29, l.val < 16 → v l=0) :
    kept (fun j => v (keptIndex j)) = v := by
  funext l
  by_cases h : 16 ≤ l.val
  · have hi : keptIndex ⟨l.val-16,by omega⟩ = l := by
      apply Fin.ext
      simp only [keptIndex]
      omega
    simp [kept,h,hi]
  · simp [kept,h,AddedTraceZero l (by omega)]

/-- Base recovery is used only on the ten M lanes; all auxiliary K entries
are copied directly. This is the exact forward physical field obligation. -/
theorem original_roundtrip (baseRead : K →ₗ[f] f) (v : Fin 29 → K)
    (AddedTraceZero : ∀ l : Fin 29, l.val < 16 → v l=0)
    (AddedBaseRecover : ∀ l : Fin 29, 16 ≤ l.val ∧ l.val < 26 →
      algebraMap f K (baseRead (v l))=v l) :
    original ((fun j => baseRead (v (mIndex j))),fun j => v (auxIndex j))=v := by
  funext l
  by_cases hm : 16 ≤ l.val ∧ l.val < 26
  · have hi : mIndex ⟨l.val-16,by omega⟩=l := by
      apply Fin.ext
      simp only [mIndex]
      omega
    simp [original,hm,hi,AddedBaseRecover l hm]
  · by_cases ha : 26 ≤ l.val
    · have hi : auxIndex ⟨l.val-26,by omega⟩=l := by
        apply Fin.ext
        simp only [auxIndex]
        omega
      simp [original,hm,ha,hi]
    · simp [original,hm,ha,AddedTraceZero l (by omega)]

/-- Trace own coordinates vanish in the actual typed kernel. The result
retains K-valued H1 through the decoder, rather than treating it as f-valued. -/
theorem trace_zero_of_extract (x : Full K E 10 64 22)
    (AddedZeroU : extractU x=0) :
    (∀ (p : Fin 3) (l : Fin 29), l.val < 16 → x.1.2.2.1 p l=0) ∧
    (∀ l : Fin 29, l.val < 16 → x.1.2.2.2 l=0) ∧
    (∀ (p : Fin 2) (l : Fin 29), l.val < 16 → x.2.1 p l=0) ∧
    (∀ (q : Fin 22) (s : Fin 4) (l : Fin 29), l.val < 16 → x.2.2.2.1 q s l=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p l hl
    have h := congrFun (congrFun (congrArg (fun u : URecord K 22 => u.1.1) AddedZeroU) p)
      (⟨l.val,by omega⟩:Fin 17)
    simpa [extractU,traceClaims,uLane,show l.val<16 from hl] using h
  · intro l hl
    have h := congrFun (congrArg (fun u : URecord K 22 => u.1.2) AddedZeroU)
      (⟨l.val,by omega⟩:Fin 17)
    simpa [extractU,traceClaims,uLane,show l.val<16 from hl] using h
  · intro p l hl
    have h := congrFun (congrFun (congrArg (fun u : URecord K 22 => u.2.1) AddedZeroU) p)
      (⟨l.val,by omega⟩:Fin 17)
    simpa [extractU,uLane,show l.val<16 from hl] using h
  · intro q s l hl
    have h := congrFun (congrFun (congrFun
      (congrArg (fun u : URecord K 22 => u.2.2) AddedZeroU) q) s)
      (⟨l.val,by omega⟩:Fin 17)
    simpa [extractU,uLane,show l.val<16 from hl] using h

#print axioms kept_roundtrip
#print axioms original_roundtrip
#print axioms trace_zero_of_extract
end PTOP.GuardSufficiencySectionDecoder
