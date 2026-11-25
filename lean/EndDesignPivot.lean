import EndLinkPivot
import EndDesign

/-! Pivot restatement of the dependent-row sites of `EndDesign`.

`EndDesign.independentIndex` deletes the coefficient-order index of the all-false row and
`independentColumn` extends by zero at the all-false row; `naturalSource` then balances against
`c.inactive` through `LateRows.balanceColumns`; the kernel lemmas and the obstruction lemmas read
`VPT`.  Here the deleted/balanced row is the explicit parameter `pivot`:
`independentIndex`, `independentColumn`, `naturalCells`, `naturalSource` (with
`balanceColumnsAt pivot`), `naturalCells_typed`, `naturalSource_typed`, `kernel_chart`,
`kernel_boundary`, `kernel_u`, `slotSectionInjective`, `Ed`, `Ld`, `EarlyDictionary`,
`RecordDictionary`, `terminalTest_residual`, `no_terminal_factor`, `no_EquationDictionary`,
`earlyTest_excluded`.  Pivot-free definitions and lemmas (`A0`, `keptLane`, `SlotSpace`,
`slotCoordinates`, `head_injective`, `lane_ext`, `lastEval_constant`, `terminalCoordinates`,
`terminalTest`, `earlyTest`, their slot lemmas, the counts) are used from `EndDesign` unchanged.
The existing definitions are the all-false instance (section SpecialCase).  No lemma depends on
`pivot = all-false`.  Source helper statements only. -/
noncomputable section
namespace PTOP.EndDesignPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.SpecAttempt (Public)
open PTOP.EndDesign (A0 keptLane SlotSpace slotCoordinates head_injective lane_ext
  lastEval_constant terminalCoordinates terminalTest earlyTest terminalTest_slots earlyTest_slots)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

variable {K E Ch : Type*} [Field K] [Field E]
  (pivot : Fin 10 → Bool) (c : Public K E Ch 10 64 22) (base : Subfield K)

/-- Delete the public coefficient-order index of the pivot row. -/
def independentIndex (row : Fin 10 → Bool) (hr : row ≠ pivot) : Fin 1023 :=
  let j := c.order.symm row
  let z := c.order.symm pivot
  have hne : j.val ≠ z.val := by
    intro h
    apply hr
    exact c.order.symm.injective (Fin.ext h)
  ⟨if j.val < z.val then j.val else j.val-1, by
    have hj := j.isLt
    have hz := z.isLt
    split_ifs <;> omega⟩

/-- Independent cells extended by zero at the pivot row before the specification balances them. -/
def independentColumn (R : Type*) [AddCommGroup R] : (Fin 1023 → R) →+ Column R 10 where
  toFun v row := if hr : row = pivot then 0 else v (independentIndex pivot c row hr)
  map_zero' := by funext row; split_ifs <;> rfl
  map_add' v w := by
    funext row
    by_cases hr : row = pivot <;>
      simp only [hr, dite_true, dite_false, Pi.add_apply, zero_add]

def naturalCells : A0 base →+ Columns K 10 where
  toFun z := towerA base.subtype
    (fun j => independentColumn pivot c base (z.1 j))
    (independentColumn pivot c K (z.2 0)) (independentColumn pivot c K (z.2 1))
  map_zero' := by
    ext l row
    dsimp only [towerA, liftColumn]
    split_ifs <;> simp_all only [towerA, liftColumn, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, map_zero]
  map_add' z t := by
    ext l row
    dsimp only [towerA, liftColumn]
    split_ifs <;> simp_all only [towerA, liftColumn, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, map_add, Pi.zero_apply, add_zero, and_self, true_and,
      false_and, and_true, and_false, dite_true, dite_false, ite_true, ite_false]

/-- The ten M lanes enter through the base subfield; G,D occupy 27,28.
All other lanes are zero; the pivot row is balanced against c.inactive. -/
def naturalSource : A0 base →+ Columns K 10 :=
  (balanceColumnsAt pivot c.inactive).comp (naturalCells pivot c base)

theorem naturalCells_typed (z : A0 base) :
    naturalCells pivot c base z ∈ PTOP.TypedSpec.typedColumns base := by
  intro l hl row
  unfold naturalCells
  change towerA base.subtype
    (fun j => independentColumn pivot c base (z.1 j))
    (independentColumn pivot c K (z.2 0)) (independentColumn pivot c K (z.2 1)) l row ∈ base
  by_cases hm : 16 ≤ l.val ∧ l.val < 26
  · simp only [towerA, dite_eq_left hm, liftColumn]
    exact Subtype.coe_prop _
  · have h27 : l.val ≠ 27 := by omega
    have h28 : l.val ≠ 28 := by omega
    simp only [towerA, dite_eq_right hm, h27, h28, ite_false, Pi.zero_apply]
    exact base.zero_mem

theorem naturalSource_typed (z : A0 base) :
    naturalSource pivot c base z ∈ PTOP.TypedSpec.typedColumns base :=
  balance_typed pivot base c.inactive _ (naturalCells_typed pivot c base z)

theorem kernel_chart (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x) = 0) :
    chartP x = 0 := by
  have h := congrArg (fun r => r.1.1) hx
  change 0-chartP x = 0 at h
  exact (sub_eq_zero.mp h).symm

theorem kernel_boundary (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x) = 0) :
    boundaries 10 c.alpha x.1.1 x.1.2.1 = 0 :=
  congrArg (fun r => r.1.2.1.1.1) hx

theorem kernel_u (x : Full K E 10 64 22) (hx : VPT pivot base c (0,x) = 0) :
    extractU x = 0 := congrArg (fun r => r.1.2.1.2.1) hx

/-- This section theorem has no validity, degree, geometry or invertibility
premise. The chart/boundary and zero-u families alone reconstruct erasures. -/
theorem slotSectionInjective :
    Set.InjOn (slotCoordinates (K:=K) (E:=E)) {x | VPT pivot base c (0,x) = 0} := by
  intro x hx y hy hslots
  have hhead := head_injective c.alpha x.1.1 y.1.1 x.1.2.1 y.1.2.1
    ((kernel_chart pivot c base x hx).trans (kernel_chart pivot c base y hy).symm)
    (kernel_boundary pivot c base x hx) (kernel_boundary pivot c base y hy)
  have hu : extractU x = extractU y :=
    (kernel_u pivot c base x hx).trans (kernel_u pivot c base y hy).symm
  apply Prod.ext
  · refine Prod.ext ?_ ?_
    · exact congrArg (fun h : K × Rounds K 10 => h.1) hhead
    refine Prod.ext ?_ ?_
    · exact congrArg (fun h : K × Rounds K 10 => h.2) hhead
    apply Prod.ext
    · funext p
      apply lane_ext
      · intro j
        exact congrFun (congrFun (congrArg (fun s => s.1.1) hslots) p) j
      · intro i
        exact congrFun (congrFun (congrArg (fun u => u.1.1) hu) p) i
    · apply lane_ext
      · intro j; exact congrFun (congrArg (fun s => s.1.2) hslots) j
      · intro i; exact congrFun (congrArg (fun u => u.1.2) hu) i
  · apply Prod.ext
    · funext p
      apply lane_ext
      · intro j; exact congrFun (congrFun (congrArg (fun s => s.2.1) hslots) p) j
      · intro i; exact congrFun (congrFun (congrArg (fun u => u.2.1) hu) p) i
    · refine Prod.ext ?_ ?_
      · exact congrArg (fun s => s.2.2.1) hslots
      apply Prod.ext
      · funext q s
        apply lane_ext
        · intro j
          exact congrFun (congrFun (congrFun
            (congrArg (fun s => s.2.2.2.1) hslots) q) s) j
        · intro i
          exact congrFun (congrFun (congrFun (congrArg (fun u => u.2.2) hu) q) s) i
      · exact congrArg (fun s => s.2.2.2.2) hslots

/-- Concrete early and record dictionaries, without any source identification. -/
def Ed := sE pivot (naturalSource pivot c base) c
def Ld := (slotCoordinates (K:=K) (E:=E)).comp (sL pivot (naturalSource pivot c base) c)

theorem EarlyDictionary : Ed pivot c base = sE pivot (naturalSource pivot c base) c := rfl

theorem RecordDictionary : Ld pivot c base =
    (slotCoordinates (K:=K) (E:=E)).comp (sL pivot (naturalSource pivot c base) c) := rfl

theorem terminalTest_residual :
    terminalCoordinates base (VPT pivot base c (0, terminalTest)) = 1 := by
  change lastEval 10 c.alpha 0 (fun _ => (1, (0, 0))) -
    maskClaims c.w (List.ofFn c.alpha) 0 - 0 = 1
  simp only [maskClaims, Prod.fst_zero, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero]
  exact lastEval_constant 9 c.alpha 0 1

/-- No additive map on the requested slots can retain the raw terminal
residual in an all-record EquationDictionary. This is an obstruction, not an
unproved hypothesis. No altered section or residual family is substituted. -/
theorem no_terminal_factor (v : SlotSpace K E →+ K) :
    v.comp slotCoordinates ≠ (terminalCoordinates base).comp
      ((VPT pivot base c).comp (laterIn (H:=Chart K 10))) := by
  intro h
  have he := DFunLike.congr_fun h (terminalTest (K:=K) (E:=E))
  change v (slotCoordinates terminalTest) =
    terminalCoordinates base (VPT pivot base c (0, terminalTest)) at he
  rw [terminalTest_slots, map_zero, terminalTest_residual] at he
  exact zero_ne_one he

theorem no_EquationDictionary {R S : Type*} [AddCommGroup R] [AddCommGroup S]
    (equationCoordinates : PTOP.TypedGuardBridgePivot.TypedResidual base E 10 22 →+ R × S)
    (terminalReader : R × S →+ K)
    (keepsTerminal : terminalReader.comp equationCoordinates = terminalCoordinates base)
    (Vd : SlotSpace K E →+ R) (O : SlotSpace K E →+ S) :
    (Vd.prod O).comp slotCoordinates ≠ equationCoordinates.comp
      ((VPT pivot base c).comp (laterIn (H:=Chart K 10))) := by
  intro h
  apply no_terminal_factor pivot c base (terminalReader.comp (Vd.prod O))
  ext x
  exact (congrArg terminalReader (DFunLike.congr_fun h x)).trans
    (DFunLike.congr_fun keepsTerminal (VPT pivot base c (0,x)))

theorem earlyTest_excluded : VPT pivot base c (0, earlyTest) ≠ 0 := by
  intro h
  have hc := kernel_chart pivot c base earlyTest h
  have hi := congrArg (fun h : Chart K 10 => h.1) hc
  exact one_ne_zero hi

section SpecialCase

theorem independentIndex_false (row : Fin 10 → Bool) (hr : row ≠ fun _ => false) :
    independentIndex (fun _ => false) c row hr = PTOP.EndDesign.independentIndex c row hr := rfl

theorem independentColumn_false (R : Type*) [AddCommGroup R] :
    independentColumn (fun _ => false) c R = PTOP.EndDesign.independentColumn c R := rfl

theorem naturalCells_false :
    naturalCells (fun _ => false) c base = PTOP.EndDesign.naturalCells c base := rfl

theorem naturalSource_false :
    naturalSource (fun _ => false) c base = PTOP.EndDesign.naturalSource c base := by
  unfold naturalSource PTOP.EndDesign.naturalSource
  rw [balanceColumnsAt_false]
  rfl

/-- The existing `PTOP.EndDesign.slotSectionInjective`, from the pivot theorem. -/
theorem slotSectionInjective_of_pivot :
    Set.InjOn (slotCoordinates (K:=K) (E:=E)) {x | PTOP.TypedSpec.VPT base c (0,x) = 0} := by
  intro x hx y hy hs
  rw [← PTOP.TypedSpecPivot.VPT_false] at hx hy
  exact slotSectionInjective (fun _ => false) c base hx hy hs

end SpecialCase

#print axioms naturalCells_typed
#print axioms naturalSource_typed
#print axioms kernel_chart
#print axioms kernel_boundary
#print axioms kernel_u
#print axioms slotSectionInjective
#print axioms EarlyDictionary
#print axioms RecordDictionary
#print axioms terminalTest_residual
#print axioms no_terminal_factor
#print axioms no_EquationDictionary
#print axioms earlyTest_excluded
#print axioms independentIndex_false
#print axioms independentColumn_false
#print axioms naturalCells_false
#print axioms naturalSource_false
#print axioms slotSectionInjective_of_pivot
end PTOP.EndDesignPivot
