import EndLink

/-! Partial concrete model at the specification's real sizes. No certificate
field exists in Full: a certificate graph adds no coordinate here.
STOP at EquationDictionary: terminal and fold families read erased coordinates.
The ambient projection has 6224 base coordinates (tower degrees 4 and 2);
3584 is the dimension after imposing base-valued M openings, not its raw type. -/
noncomputable section
namespace PTOP.EndDesign
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRows SpecAttempt TypedSpec
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

variable {K E Ch : Type*} [Field K] [Field E]
  (c : Public K E Ch 10 64 22) (base : Subfield K)

abbrev A0 := (Fin 10 → Fin 1023 → base) × (Fin 2 → Fin 1023 → K)

/-- Delete the public coefficient-order index of Boolean zero. -/
def independentIndex (row : Fin 10 → Bool) (hr : row ≠ fun _ => false) : Fin 1023 :=
  let j := c.order.symm row
  let z := c.order.symm (fun _ => false)
  have hne : j.val ≠ z.val := by
    intro h
    apply hr
    exact c.order.symm.injective (Fin.ext h)
  ⟨if j.val < z.val then j.val else j.val-1, by
    have hj := j.isLt
    have hz := z.isLt
    split_ifs <;> omega⟩

/-- Independent cells extended by zero before the specification balances them. -/
def independentColumn (R : Type*) [AddCommGroup R] : (Fin 1023 → R) →+ Column R 10 where
  toFun v row := if hr : row = (fun _ => false) then 0 else v (independentIndex c row hr)
  map_zero' := by funext row; split_ifs <;> rfl
  map_add' v w := by
    funext row
    by_cases hr : row = (fun _ => false) <;>
      simp only [hr, dite_true, dite_false, Pi.add_apply, zero_add]

def naturalCells : A0 base →+ Columns K 10 where
  toFun z := towerA base.subtype
    (fun j => independentColumn c base (z.1 j))
    (independentColumn c K (z.2 0)) (independentColumn c K (z.2 1))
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
All other lanes are zero; Boolean zero is balanced against c.inactive. -/
def naturalSource : A0 base →+ Columns K 10 :=
  (balanceColumns c.inactive).comp (naturalCells c base)

theorem naturalCells_typed (z : A0 base) : naturalCells c base z ∈ typedColumns base := by
  intro l hl row
  unfold naturalCells
  change towerA base.subtype
    (fun j => independentColumn c base (z.1 j))
    (independentColumn c K (z.2 0)) (independentColumn c K (z.2 1)) l row ∈ base
  by_cases hm : 16 ≤ l.val ∧ l.val < 26
  · simp only [towerA, dite_eq_left hm, liftColumn]
    exact Subtype.coe_prop _
  · have h27 : l.val ≠ 27 := by omega
    have h28 : l.val ≠ 28 := by omega
    simp only [towerA, dite_eq_right hm, h27, h28, ite_false, Pi.zero_apply]
    exact base.zero_mem

theorem naturalSource_typed (z : A0 base) : naturalSource c base z ∈ typedColumns base :=
  balance_typed base c.inactive _ (naturalCells_typed c base z)

/-- Every lane except trace: M 16..25, H1 26, G 27, D 28. -/
def keptLane (j : Fin 13) : Fin 29 := ⟨16+j.val, by omega⟩

abbrev SlotSpace (K E : Type*) :=
  ((Fin 3 → Fin 13 → K) × (Fin 13 → K)) ×
    ((Fin 2 → Fin 13 → K) ×
      (E × ((Fin 22 → Fin 4 → Fin 13 → K) × Tail E 64 22)))

/-- Retain all four claims, both endpoints and every query opening of the
13 non-trace lanes (including H1), inactive, two round arrays, final64 and
folded query openings. Erase initial+early rounds and all trace-own slots. -/
def slotCoordinates : Full K E 10 64 22 →+ SlotSpace K E where
  toFun x := ((fun p j => x.1.2.2.1 p (keptLane j),
    fun j => x.1.2.2.2 (keptLane j)),
    (fun p j => x.2.1 p (keptLane j)), x.2.2.1,
    (fun q s j => x.2.2.2.1 q s (keptLane j)), x.2.2.2.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Small type-arithmetic count, not a rank calculation. -/
def slotBaseCount (dK dE : ℕ) : ℕ :=
  (3*13+13+2*13+22*4*13)*dK + (1+7+7+64+22*4)*dE

theorem slot_count : slotBaseCount 4 8 = 6224 := rfl

theorem typed_opening_count : slotBaseCount 4 8 - 22*4*10*3 = 3584 := rfl

/-- The chart stores c0 and c2..c27. Boundaries recover c1 with coefficient
one; in these specification coordinates even characteristic two is allowed. -/
theorem head_injective {n : ℕ} (alpha : Fin n → K)
    (r s : K) (p q : Rounds K n)
    (hc : freeChart (r,p) = freeChart (s,q))
    (hp : boundaries n alpha r p = 0) (hq : boundaries n alpha s q = 0) :
    (r,p) = (s,q) := by
  have hr : r = s := congrArg Prod.fst hc
  have hf : (fun i => ((p i).1, (p i).2.2)) =
      (fun i => ((q i).1, (q i).2.2)) := congrArg Prod.snd hc
  apply Prod.ext hr
  rw [← decode_unique n alpha r p hp, ← decode_unique n alpha s q hq, hr, hf]

theorem kernel_chart (x : Full K E 10 64 22) (hx : VPT base c (0,x) = 0) :
    chartP x = 0 := by
  have h := congrArg (fun r => r.1.1) hx
  change 0-chartP x = 0 at h
  exact (sub_eq_zero.mp h).symm

theorem kernel_boundary (x : Full K E 10 64 22) (hx : VPT base c (0,x) = 0) :
    boundaries 10 c.alpha x.1.1 x.1.2.1 = 0 :=
  congrArg (fun r => r.1.2.1.1.1) hx

theorem kernel_u (x : Full K E 10 64 22) (hx : VPT base c (0,x) = 0) :
    extractU x = 0 := congrArg (fun r => r.1.2.1.2.1) hx

theorem lane_ext (f g : Fin 29 → K)
    (hk : ∀ j, f (keptLane j) = g (keptLane j))
    (hu : ∀ i, f (uLane i) = g (uLane i)) : f = g := by
  funext l
  by_cases hl : l.val < 16
  · simpa only [uLane, dite_eq_left hl] using hu ⟨l.val, by omega⟩
  · let j : Fin 13 := ⟨l.val-16, by omega⟩
    have hj : keptLane j = l := Fin.ext (by dsimp [keptLane, j]; omega)
    rw [← hj]
    exact hk j

/-- This section theorem has no validity, degree, geometry or invertibility
premise. The chart/boundary and zero-u families alone reconstruct erasures. -/
theorem slotSectionInjective :
    Set.InjOn (slotCoordinates (K:=K) (E:=E)) {x | VPT base c (0,x) = 0} := by
  intro x hx y hy hslots
  have hhead := head_injective c.alpha x.1.1 y.1.1 x.1.2.1 y.1.2.1
    ((kernel_chart c base x hx).trans (kernel_chart c base y hy).symm)
    (kernel_boundary c base x hx) (kernel_boundary c base y hy)
  have hu : extractU x = extractU y :=
    (kernel_u c base x hx).trans (kernel_u c base y hy).symm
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
def Ed := sE (naturalSource c base) c
def Ld := (slotCoordinates (K:=K) (E:=E)).comp (sL (naturalSource c base) c)

theorem EarlyDictionary : Ed c base = sE (naturalSource c base) c := rfl

theorem RecordDictionary : Ld c base =
    (slotCoordinates (K:=K) (E:=E)).comp (sL (naturalSource c base) c) := rfl

/-- Raw terminal-family projection requested in step (c). It still sees
lastEval of the erased early polynomial coordinates on arbitrary Full states. -/
def terminalCoordinates : TypedGuardBridge.TypedResidual base E 10 22 →+ K where
  toFun r := r.1.2.1.1.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An all-early record: every early wire is the constant one. -/
def terminalTest : Full K E 10 64 22 :=
  ((0, (fun _ => (1, (0, 0))), 0), 0)

theorem lastEval_constant (n : ℕ) (alpha : Fin (n+1) → K) (r t : K) :
    lastEval (n+1) alpha r (fun _ => (t, (0, 0))) = t := by
  induction n generalizing r with
  | zero =>
    simp only [lastEval, wireEval, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
  | succ n ih =>
    exact ih (fun i => alpha i.succ) (wireEval (t, (0, 0)) (alpha 0))

theorem terminalTest_slots :
    slotCoordinates (terminalTest (K:=K) (E:=E)) = 0 := rfl

theorem terminalTest_residual :
    terminalCoordinates base (VPT base c (0, terminalTest)) = 1 := by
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
      ((VPT base c).comp (laterIn (H:=Chart K 10))) := by
  intro h
  have he := DFunLike.congr_fun h (terminalTest (K:=K) (E:=E))
  change v (slotCoordinates terminalTest) =
    terminalCoordinates base (VPT base c (0, terminalTest)) at he
  rw [terminalTest_slots, map_zero, terminalTest_residual] at he
  exact zero_ne_one he

/-- Any projection that keeps the terminal family admits a terminal reader;
the requested product dictionary would then give the impossible factor above. -/
theorem no_EquationDictionary {R S : Type*} [AddCommGroup R] [AddCommGroup S]
    (equationCoordinates : TypedGuardBridge.TypedResidual base E 10 22 →+ R × S)
    (terminalReader : R × S →+ K)
    (keepsTerminal : terminalReader.comp equationCoordinates = terminalCoordinates base)
    (Vd : SlotSpace K E →+ R) (O : SlotSpace K E →+ S) :
    (Vd.prod O).comp slotCoordinates ≠ equationCoordinates.comp
      ((VPT base c).comp (laterIn (H:=Chart K 10))) := by
  intro h
  apply no_terminal_factor c base (terminalReader.comp (Vd.prod O))
  ext x
  exact (congrArg terminalReader (DFunLike.congr_fun h x)).trans
    (DFunLike.congr_fun keepsTerminal (VPT base c (0,x)))

/-- Pass-one initial-coordinate record; all other coordinates are zero. -/
def earlyTest : Full K E 10 64 22 := ((1, 0, 0), 0)

theorem earlyTest_slots : slotCoordinates (earlyTest (K:=K) (E:=E)) = 0 := rfl

theorem earlyTest_excluded : VPT base c (0, earlyTest) ≠ 0 := by
  intro h
  have hc := kernel_chart c base earlyTest h
  have hi := congrArg (fun h : Chart K 10 => h.1) hc
  exact one_ne_zero hi

#print axioms lastEval_constant
#print axioms terminalTest_slots
#print axioms terminalTest_residual
#print axioms no_terminal_factor
#print axioms no_EquationDictionary
#print axioms earlyTest_slots
#print axioms earlyTest_excluded
#print axioms naturalCells_typed
#print axioms naturalSource_typed
#print axioms slot_count
#print axioms typed_opening_count
#print axioms head_injective
#print axioms kernel_chart
#print axioms kernel_boundary
#print axioms kernel_u
#print axioms lane_ext
#print axioms slotSectionInjective
#print axioms EarlyDictionary
#print axioms RecordDictionary
end PTOP.EndDesign
