import TypedSpecPivot
import GuardBridge

/-! Generic typed correspondence only; concrete guard arithmetic is not modeled. -/
noncomputable section
namespace PTOP.TypedGuardBridgePivot
open ProtocolRecords FoldCoset EndRecord EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}

abbrev LaneRecord (F : Type*) (nq : ℕ) :=
  (Fin 3 → F) × (F × ((Fin 2 → F) × (Fin nq → Fin 4 → F)))

def laneU (u : URecord F nq) (i : Fin 17) : LaneRecord F nq :=
  (fun p => u.1.1 p i, u.1.2 i, (fun p => u.2.1 p i), fun q s => u.2.2 q s i)

theorem laneU_ext {u v : URecord F nq}
    (h : ∀ i, laneU u i = laneU v i) : u = v := by
  apply Prod.ext
  · apply Prod.ext
    · funext p i; exact congrFun (congrArg Prod.fst (h i)) p
    · funext i; exact congrArg (fun x => x.2.1) (h i)
  · apply Prod.ext
    · funext p i; exact congrFun (congrArg (fun x => x.2.2.1) (h i)) p
    · funext q s i; exact congrFun (congrFun (congrArg (fun x => x.2.2.2) (h i)) q) s

variable (pivot : Fin n → Bool)
variable (c : Public F E Ch n m nq)

theorem uLane_not_a (i : Fin 17) : ¬ aLane (uLane i) := by
  unfold aLane uLane
  split_ifs <;> simp_all <;> omega

/-- No coordinate of the extracted u-record mixes lanes, including its extra. -/
theorem laneU_source_congr (C D : Columns F n) (i : Fin 17)
    (h : C (uLane i) = D (uLane i)) :
    laneU (sU pivot c C) i = laneU (sU pivot c D) i := by
  have hb : bColumns (balanceColumnsAt pivot c.inactive C) (uLane i) =
      bColumns (balanceColumnsAt pivot c.inactive D) (uLane i) := by
    simp only [bColumns, ite_eq_right (uLane_not_a i)]
    unfold balanceColumnsAt
    change balancedAt pivot c.inactive (C (uLane i)) = balancedAt pivot c.inactive (D (uLane i))
    rw [h]
  unfold laneU sU fullU columnRecord lateMap
  apply Prod.ext
  · change (fun p => mle (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))
      (claimPoints c.shift (List.ofFn c.alpha) p)) = _
    rw [hb]
    rfl
  · apply Prod.ext
    · change extraL (extraCoefficients c.order c.first)
        ((List.ofFn c.alpha).getD (n-2) 0) ((List.ofFn c.alpha).getD (n-1) 0)
        (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)) = _
      rw [hb]
      rfl
    · apply Prod.ext
      · change (fun p => circleL (c.zx p) (c.zy p)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)))) = _
        rw [hb]
        rfl
      · change (fun q s => fibreL (c.cx q) (c.cy q)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))) s) = _
        rw [hb]
        rfl

/-- Typed columns may be chosen independently for all seventeen u-lanes. -/
theorem UT_product (base : Subfield F) (u : URecord F nq) :
    u ∈ UT pivot base c ↔ ∀ i, ∃ C : typedColumns (n:=n) base,
      laneU (sU pivot c C) i = laneU u i := by
  constructor
  · rintro ⟨C, hC, rfl⟩ i
    exact ⟨⟨C,hC⟩, rfl⟩
  · intro h
    choose C hC using h
    let index : Fin 29 → Fin 17 := fun l =>
      if hl : l.val < 16 then ⟨l.val, by omega⟩ else 16
    let D : Columns F n := fun l => (C (index l)).val l
    have hi (i : Fin 17) : index (uLane i) = i := by
      by_cases h : i.val < 16
      · simp [index, uLane, h]
      · have he : i = 16 := Fin.ext (by omega)
        subst i
        rfl
    have hD : D ∈ typedColumns base := by
      intro l hl x
      exact (C (index l)).property l hl x
    refine ⟨D, hD, laneU_ext (fun i => ?_)⟩
    calc laneU (sU pivot c D) i = laneU (sU pivot c (C i)) i := by
           apply laneU_source_congr
           change (C (index (uLane i))).val (uLane i) = _
           rw [hi]
         _ = laneU u i := hC i

/-- Per-lane image equalities plus independent source lanes cover UT.
`sourceProduct` identifies assembly of actual source columns, not the target guard. -/
theorem typed_M_onto (base : Subfield F) (bSource : B →+ Columns F n)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (sourceProduct : ∀ bs : Fin 17 → B, ∃ b, ∀ i,
      bSource b (uLane i) = bSource (bs i) (uLane i))
    (laneImageEquality : ∀ i,
      Set.range (fun b => laneU (sU pivot c (bSource b)) i) =
      Set.range (fun C : typedColumns (n:=n) base => laneU (sU pivot c C) i)) :
    Function.Surjective (sMT pivot base bSource c bTyped) := by
  intro u
  have hu := (UT_product pivot c base u.val).mp u.property
  have hb : ∀ i, ∃ b, laneU (sU pivot c (bSource b)) i = laneU u.val i := by
    intro i
    obtain ⟨C,hC⟩ := hu i
    have hr : laneU u.val i ∈ Set.range
        (fun C : typedColumns (n:=n) base => laneU (sU pivot c C) i) := ⟨C,hC⟩
    rw [← laneImageEquality i] at hr
    exact hr
  choose bs hbs using hb
  obtain ⟨b,hb⟩ := sourceProduct bs
  refine ⟨b, Subtype.ext (laneU_ext (fun i => ?_))⟩
  exact (laneU_source_congr pivot c _ _ i (hb i)).trans (hbs i)

abbrev TypedResidual (base : Subfield F) (E : Type*) (n nq : ℕ) :=
  (Chart F n × ((((Fin n → F) × F) ×
    (URecord F nq × (E × RepeatEquations F nq))) × FoldEquations E nq)) ×
    (Fin nq → Fin 4 → Fin 10 → F ⧸ base.toAddSubgroup)

/-- Typed instance of the design transport. Dictionaries retain their two-way
map identities and section injectivity; the numeric coverage is a separate premise. -/
theorem typed_design_to_endGuard (base : Subfield F) (aSource : A →+ Columns F n)
    {Z D Y R S : Type*} [AddCommGroup Z] [AddCommGroup D]
    [AddCommGroup Y] [AddCommGroup R] [AddCommGroup S]
    (sourceCoordinates : A ≃+ Z) (earlyCoordinates : Chart F n ≃+ D)
    (slotCoordinates : Full F E n m nq →+ Y)
    (equationCoordinates : TypedResidual base E n nq →+ R × S)
    (residualRecovery : R × S →+ TypedResidual base E n nq)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VPT pivot base c (0,x) = 0})
    (EarlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp (sE pivot aSource c))
    (RecordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom =
      slotCoordinates.comp (sL pivot aSource c))
    (EquationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp ((VPT pivot base c).comp (laterIn (H:=Chart F n))))
    (ResidualDictionary : (VPT pivot base c).comp (laterIn (H:=Chart F n)) =
      residualRecovery.comp ((Vd.prod O).comp slotCoordinates))
    (designCoverage : Ed.ker.map Ld = Vd.ker ⊓ O.ker) :
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  exact GuardBridge.design_to_endGuard sourceCoordinates earlyCoordinates
    slotCoordinates equationCoordinates residualRecovery (sE pivot aSource c) (sL pivot aSource c)
    (VPT pivot base c) slotSectionInjective Ed Ld Vd O EarlyDictionary RecordDictionary
    EquationDictionary ResidualDictionary designCoverage

#print axioms laneU_ext
#print axioms laneU_source_congr
#print axioms UT_product
#print axioms typed_M_onto
#print axioms typed_design_to_endGuard
end PTOP.TypedGuardBridgePivot
