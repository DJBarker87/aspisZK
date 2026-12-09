import PlatformWord
import CpAlignPreludeCoins
import R2LGlueMaskOrder

/-!
# CpAlign Stage 5: Exact PVSim-to-G32 Slicer & Column Alignment (`CpAlignSlicerPVSim`)

Constructs `slicerOfPVSim H runOf : CoinSlicer` directly from PVSim's prelude streams
(`maskStreamOf` / `dStreamOf`) and `ComposeArithmetic23P.readyPair23` — with **ZERO witness
dependence** and **identical** `maskNonce` / `salts 0/1/2` to `CpTraceCoins.slicerOfRun` —
and proves exact cell-for-cell equality between G32's masked trace / `gCol` / `balancedD` /
`samplePad` and PVSim's `columnsAt23` / `padding23` across all 29 columns and all 1,024 rows:

1. **Field Ring Equivalences**: `qm31Equiv : FieldInstance54.QM31 ≃+* QM31Exact` and
   `wideEquiv : FieldInstance54.WideE ≃+* WideExact`, plus exact compatibility with
   `qm31OfQM31Exact`, `q4OfQM31Exact`, `e5OfWideExact`, `MRep`, `PTOP.Satisfier.ext`,
   `FieldInstanceVb.embed`, `AspisRefine.WideW1X.embedQ`, and `PayloadW10.lift`.
2. **Static PVSim Template & Layout (`pvG`, `pvLayout`)**: independent of payment/witness `c`,
   with `protocolLayout_eq_pvLayout : protocolLayout (PR c) = pvLayout`.
3. **Geometry Bridges**: `allInactive_pvG`, `depR_pvG`, `elig_imp_maskCell`, and
   `honestTrace_high_zero` (`honestTrace x w h c b = 0` for `16 ≤ c.val`).
4. **Stage 5 Cell-for-Cell Equalities**:
   - `rustMaskedTrace_eq_columnsAt23_base` (cols `0..15`),
   - `rustMaskedTrace_eq_columnsAt23_maskOnly` (cols `16..25`),
   - `gCol_eq_columnsAt23` (col `27`),
   - `balancedD_eq_columnsAt23` (col `28`),
   - `samplePad_eq_padding23` (col `26` padding).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.G37 AspisRefine.TraceLink AspisRefine.IdentifyW6
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot
open PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP PTOP.TraceValidityP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ## 1. Exact Field Ring Equivalences (`FieldInstance54` ↔ `ExactTowerBase` / `WideTower`) -/

/-- Ring equivalence `FieldInstance54.CM31 ≃+* CM31Exact` (definitional identity). -/
def cm31Equiv : FieldInstance54.CM31 ≃+* CM31Exact := RingEquiv.refl _

/-- Ring equivalence `FieldInstance54.QM31 ≃+* QM31Exact` (definitional identity). -/
def qm31Equiv : FieldInstance54.QM31 ≃+* QM31Exact := RingEquiv.refl _

/-- Ring equivalence `FieldInstance54.WideE ≃+* WideExact` (definitional identity). -/
def wideEquiv : FieldInstance54.WideE ≃+* WideExact := RingEquiv.refl _

theorem qm31Equiv_symm_eq_qm31OfQM31Exact (y : QM31Exact) :
    qm31Equiv.symm y = qm31OfQM31Exact y := by
  unfold qm31OfQM31Exact
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    exact (ZMod.natCast_zmod_val _).symm

theorem qm31Equiv_embed (a : M31Exact) :
    qm31Equiv (FieldInstanceVb.embed a) = AspisRefine.WideW1X.embedQ a := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> rfl

theorem qm31Equiv_symm_embedQ (a : M31Exact) :
    qm31Equiv.symm (AspisRefine.WideW1X.embedQ a) = FieldInstanceVb.embed a := by
  rw [← qm31Equiv_embed, RingEquiv.symm_apply_apply]

theorem wideEquiv_algebraMap (x : FieldInstance54.QM31) :
    wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE x) =
      IdentifyW6.lift (qm31Equiv x) := by
  apply QuadraticAlgebra.ext <;> rfl

theorem q4OfQM31Exact_qm31Equiv (x : FieldInstance54.QM31) :
    q4OfQM31Exact (qm31Equiv x) = MRep.symm x := by
  apply MRep.injective
  rw [Equiv.apply_symm_apply]
  have hrep := FieldInstanceVb.rep54 (q4OfQM31Exact (qm31Equiv x))
  rw [hrep]
  have hfin : ∀ a : FieldInstance54.M31,
      FieldInstance54.m31Res ⟨a.val, ZMod.val_lt a⟩ = a := fun a => Fin.ext rfl
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp only [FieldInstance54.limbsToQM31, q4OfQM31Exact, f4OfM31,
      qm31Equiv, RingEquiv.refl_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact hfin _

theorem q4OfQM31Exact_eq_mrep_symm (y : QM31Exact) :
    q4OfQM31Exact y = MRep.symm (qm31Equiv.symm y) := by
  conv_lhs => rw [← qm31Equiv.apply_symm_apply y]
  exact q4OfQM31Exact_qm31Equiv (qm31Equiv.symm y)

theorem qm31Equiv_mrep (q : Q4) :
    q4OfQM31Exact (qm31Equiv (MRep q)) = q := by
  rw [q4OfQM31Exact_qm31Equiv, Equiv.symm_apply_apply]

theorem qm31Equiv_mrep_of_q4_eq {y : QM31Exact} {q : Q4} (h : q4OfQM31Exact y = q) :
    qm31Equiv.symm y = MRep q := by
  rw [← h, q4OfQM31Exact_eq_mrep_symm, Equiv.apply_symm_apply]

theorem e5OfWideExact_wideEquiv (z : FieldInstance54.WideE) :
    e5OfWideExact (wideEquiv z) = PTOP.Satisfier.ext.symm z := by
  apply PTOP.Satisfier.ext.injective
  rw [Equiv.apply_symm_apply]
  have hext : PTOP.Satisfier.ext (e5OfWideExact (wideEquiv z)) =
      FieldInstanceVb.ext54 (e5OfWideExact (wideEquiv z)) := rfl
  rw [hext]
  have hfin : ∀ a : FieldInstance54.M31,
      FieldInstance54.m31Res ⟨a.val, ZMod.val_lt a⟩ = a := fun a => Fin.ext rfl
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp only [FieldInstanceVb.ext54, FieldInstance54.wideLimbEquiv,
      FieldInstance54.limbsToQM31, e5OfWideExact, f4OfM31, wideEquiv, RingEquiv.refl_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact hfin _

theorem e5OfWideExact_eq_ext_symm (w : WideExact) :
    e5OfWideExact w = PTOP.Satisfier.ext.symm (wideEquiv.symm w) := by
  conv_lhs => rw [← wideEquiv.apply_symm_apply w]
  exact e5OfWideExact_wideEquiv (wideEquiv.symm w)

theorem wideEquiv_ext_of_e5_eq {w : WideExact} {e : E5} (h : e5OfWideExact w = e) :
    wideEquiv.symm w = PTOP.Satisfier.ext e := by
  rw [← h, e5OfWideExact_eq_ext_symm, Equiv.apply_symm_apply]

/-! ## 2. Static PVSim Protocol Template & Layout (Zero Payment/Witness Dependence) -/

/-- The static PVSim public template shared by every compiled payment (`(PR c).g = pvG`). -/
def pvG : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22 :=
  Compile.publicTemplate Compile.unissuedPublic

theorem pvG_eq_PR_g (c : CompiledPayment) : (PR c).g = pvG := rfl

theorem pvG_inactive : pvG.inactive = modelInactiveCode.erase modelPivot := rfl

theorem pvG_order : pvG.order = PTOP.TracePhysP.coefficientChart := rfl

theorem pvPivot_not_mem_inactive : modelPivot ∉ pvG.inactive := by
  rw [pvG_inactive]
  exact Finset.notMem_erase _ _

theorem pvShape : PTOP.TraceModelP.PublicShape modelPivot pvG :=
  (Compile.template_terminal_shape Compile.unissuedPublic).toSelectedShape.toPublicShape

/-- Static `PTOP.ComposeArithmetic23P.TraceLayoutObligation23` for `pvG`, independent of payment/witness `c`. -/
def pvLayout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 modelPivot pvG
    (PTOP.TraceModelP.elig modelPivot pvG) (PTOP.TraceModelP.depR modelPivot pvG) :=
  let hcount : PTOP.TraceReadsP.CountShape pvG := by
    constructor
    change ((R0P.copyInactiveRows.image PTOP.TraceModelP.physicalRow).erase modelPivot).card = 809
    have hmem : modelPivot ∈ R0P.copyInactiveRows.image PTOP.TraceModelP.physicalRow :=
      Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, HonestHelperW2.row0_inactive⟩, rfl⟩
    have he := Finset.card_erase_add_one hmem
    have hpi : Function.Injective PTOP.TraceModelP.physicalRow := PTOP.TracePhysP.physEquiv.injective
    rw [Finset.card_image_of_injective _ hpi] at he
    have hcard : R0P.copyInactiveRows.card = 810 := PTOP.TraceLayoutFixtureP.inactive_count
    omega
  let L := PTOP.TracePhysLayoutP.layout23 modelPivot pvG pvShape pvPivot_not_mem_inactive hcount
  { phys := L.phys
    dependent := L.dependent
    position := L.position
    columnMajor := L.columnMajor
    withinLane := L.withinLane
    paddingOrder := L.paddingOrder
    paddingIncreasing := L.paddingIncreasing }

theorem pvLayout_phys : pvLayout.phys = PTOP.TracePhysP.physEquiv := rfl

/-- Any two `TraceLayoutObligation23` structures on `pvG` sharing `phys = PTOP.TracePhysP.physEquiv`
are equal (uniqueness of strictly monotone bijections to `Fin N`). -/
theorem traceLayoutObligation23_eq_of_phys
    (L1 L2 : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 modelPivot pvG
      (PTOP.TraceModelP.elig modelPivot pvG) (PTOP.TraceModelP.depR modelPivot pvG))
    (h1 : L1.phys = PTOP.TracePhysP.physEquiv) (h2 : L2.phys = PTOP.TracePhysP.physEquiv) :
    L1 = L2 := by
  have hkey_inj : ∀ x y : TraceDraw18 (PTOP.TraceModelP.elig modelPivot pvG) (PTOP.TraceModelP.depR modelPivot pvG),
      x.1.val * 1024 + (PTOP.TracePhysP.physEquiv.symm x.2.val).val =
        y.1.val * 1024 + (PTOP.TracePhysP.physEquiv.symm y.2.val).val → x = y := by
    intro x y hk
    have hxlt : (PTOP.TracePhysP.physEquiv.symm x.2.val).val < 1024 := (PTOP.TracePhysP.physEquiv.symm x.2.val).isLt
    have hylt : (PTOP.TracePhysP.physEquiv.symm y.2.val).val < 1024 := (PTOP.TracePhysP.physEquiv.symm y.2.val).isLt
    have h1eq : x.1 = y.1 := Fin.ext (by omega)
    have h2eq : x.2.val = y.2.val := PTOP.TracePhysP.physEquiv.symm.injective (Fin.ext (by omega))
    cases x; cases y; dsimp at h1eq h2eq; subst h1eq
    congr; exact Subtype.ext h2eq
  have hkey_mono : ∀ (L : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 modelPivot pvG
      (PTOP.TraceModelP.elig modelPivot pvG) (PTOP.TraceModelP.depR modelPivot pvG)),
      L.phys = PTOP.TracePhysP.physEquiv →
      StrictMono (fun i : Fin 3773 =>
        let x := L.position.symm i
        x.1.val * 1024 + (PTOP.TracePhysP.physEquiv.symm x.2.val).val) := by
    intro L hL i j hij
    set x := L.position.symm i
    set y := L.position.symm j
    have hlt_pos : (L.position x).val < (L.position y).val := by
      simpa [x, y] using hij
    by_contra hge
    push_neg at hge
    change y.1.val * 1024 + (PTOP.TracePhysP.physEquiv.symm y.2.val).val ≤
      x.1.val * 1024 + (PTOP.TracePhysP.physEquiv.symm x.2.val).val at hge
    have hxlt : (PTOP.TracePhysP.physEquiv.symm x.2.val).val < 1024 := (PTOP.TracePhysP.physEquiv.symm x.2.val).isLt
    have hylt : (PTOP.TracePhysP.physEquiv.symm y.2.val).val < 1024 := (PTOP.TracePhysP.physEquiv.symm y.2.val).isLt
    by_cases h1lt : y.1.val < x.1.val
    · have := L.columnMajor y x h1lt; omega
    · by_cases h1eq : y.1.val = x.1.val
      · have hxy1 : y.1 = x.1 := Fin.ext h1eq
        have h2le : (PTOP.TracePhysP.physEquiv.symm y.2.val).val ≤ (PTOP.TracePhysP.physEquiv.symm x.2.val).val := by omega
        by_cases h2lt : (PTOP.TracePhysP.physEquiv.symm y.2.val).val < (PTOP.TracePhysP.physEquiv.symm x.2.val).val
        · have := L.withinLane y x hxy1 (by rwa [hL]); omega
        · have hxy : x = y := hkey_inj x y (by omega)
          rw [hxy] at hlt_pos; exact Nat.lt_irrefl _ hlt_pos
      · omega
  have hpos_symm : L1.position.symm = L2.position.symm := by
    have hkeys := strictMono_eq_of_range_eq (hkey_mono L1 h1) (hkey_mono L2 h2) (by
      intro v; constructor
      · rintro ⟨i, rfl⟩
        exact ⟨L2.position (L1.position.symm i), by dsimp only; rw [Equiv.symm_apply_apply]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨L1.position (L2.position.symm j), by dsimp only; rw [Equiv.symm_apply_apply]⟩)
    apply Equiv.ext
    intro i
    exact hkey_inj _ _ (congrFun hkeys i)
  have hpos : L1.position = L2.position := by
    apply Equiv.ext
    intro x
    apply L2.position.symm.injective
    rw [Equiv.symm_apply_apply, ← hpos_symm, Equiv.symm_apply_apply]
  have hpad_mono : ∀ (L : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 modelPivot pvG
      (PTOP.TraceModelP.elig modelPivot pvG) (PTOP.TraceModelP.depR modelPivot pvG)),
      L.phys = PTOP.TracePhysP.physEquiv →
      StrictMono (fun i : Fin 809 => (PTOP.TracePhysP.physEquiv.symm (L.paddingOrder i).val).val) := by
    intro L hL i j hij
    have := L.paddingIncreasing i j hij
    rwa [hL] at this
  have hpad : L1.paddingOrder = L2.paddingOrder := by
    have hvals := strictMono_eq_of_range_eq (hpad_mono L1 h1) (hpad_mono L2 h2) (by
      intro v; constructor
      · rintro ⟨i, rfl⟩
        exact ⟨L2.paddingOrder.symm (L1.paddingOrder i), by rw [Equiv.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨L1.paddingOrder.symm (L2.paddingOrder j), by rw [Equiv.apply_symm_apply]⟩)
    apply Equiv.ext
    intro i
    exact Subtype.ext (PTOP.TracePhysP.physEquiv.symm.injective (Fin.ext (congrFun hvals i)))
  rcases L1 with ⟨p1, d1, pos1, cm1, wl1, po1, pi1⟩
  rcases L2 with ⟨p2, d2, pos2, cm2, wl2, po2, pi2⟩
  dsimp at h1 h2 hpos hpad
  subst hpos; subst hpad
  have hphys_eq : p1 = p2 := h1.trans h2.symm
  subst hphys_eq
  rfl

theorem protocolLayout_eq_pvLayout (c : CompiledPayment) :
    protocolLayout (PR c) = pvLayout :=
  traceLayoutObligation23_eq_of_phys (protocolLayout (PR c)) pvLayout rfl pvLayout_phys

/-! ## 3. Geometry Bridges (`allInactive`, `depR`, `elig ⊆ MaskCell`, `honestTrace` cols `≥ 16`) -/

theorem allInactive_pvG :
    allInactive modelPivot pvG = R0P.copyInactiveRows.image PTOP.TracePhysP.physEquiv := by
  rw [allInactive_of_inactive_eq pvG pvG_inactive]
  rfl

theorem mem_allInactive_pvG_iff (r : Fin 1024) :
    PTOP.TracePhysP.physEquiv r ∈ allInactive modelPivot pvG ↔ ¬ R0P.CopyActiveRow r := by
  rw [allInactive_pvG, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hbeq⟩
    have hbr : b = r := PTOP.TracePhysP.physEquiv.injective hbeq
    subst hbr
    exact (Finset.mem_filter.mp hb).2
  · intro hinact
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinact⟩, rfl⟩

theorem emittedDepRow_eq_1023 (l : Fin 16) : emittedDepRow l = (1023 : Fin 1024) := by
  unfold emittedDepRow
  apply le_antisymm
  · exact Fin.le_iff_val_le_val.mpr
      (Nat.le_of_lt_succ ((emittedDepCandidates l).max' (emittedDepCandidates_nonempty l)).isLt)
  · apply Finset.le_max'
    have hmem : (1023 : Fin 1024) ∈ PTOP.TraceModelP.depCandidates modelPivot pvG l := by
      rw [PTOP.TraceModelP.depCandidates, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change PTOP.TraceLinkP.eligible 1023 l.val
        rw [← forestCellFreeNat_iff_eligible 1023 l.val (by omega) l.isLt]
        revert l; decide
      · rw [show PTOP.TraceModelP.physicalRow (1023 : Fin 1024) = PTOP.TracePhysP.physEquiv 1023 from rfl,
            mem_allInactive_pvG_iff]
        exact AspisRefine.HonestOpeningCausalW14.row1023_inactive
    rwa [emittedDepCandidates_eq_model pvG pvG_inactive l]

theorem depR_pvG (l : Fin 16) :
    PTOP.TraceModelP.depR modelPivot pvG l = PTOP.TracePhysP.physEquiv (1023 : Fin 1024) := by
  rw [← emittedDepRow_eq_modelDepR pvG pvG_inactive l, emittedDepRow_eq_1023 l]
  rfl

private theorem freeFrom_path_aux (m l : Fin 16)
    (h : (!(((m.val == 1 || m.val == 5 || m.val == 9 || m.val == 13) && decide (l.val ≤ 8)) ||
        (m.val == 2 || m.val == 6 || m.val == 10 || m.val == 14))) = true) :
    (if m.val = 1 ∨ m.val = 5 ∨ m.val = 9 ∨ m.val = 13 then 9
     else if m.val = 2 ∨ m.val = 6 ∨ m.val = 10 ∨ m.val = 14 then 16 else 0) ≤ l.val := by
  revert m l h; decide

private theorem freeFrom_late_aux (k l : Fin 16)
    (h : forestCellFreeNat (1008 + k.val) l.val = true) :
    HonestMaskReads.freeFrom (1008 + k.val) ≤ l.val := by
  revert k l h; decide

private theorem forestCellFreeNat_imp_freeFrom (r : Fin 1024) (l : Fin 16)
    (h : forestCellFreeNat r.val l.val = true) :
    HonestMaskReads.freeFrom r.val ≤ l.val := by
  by_cases h912 : r.val < 912
  · unfold HonestMaskReads.freeFrom
    simp only [h912, ↓reduceIte]
    have h13 : 13 ≤ r.val % 16 := by
      unfold forestCellFreeNat at h
      simp only [h912, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    simp only [h13, ↓reduceIte]
    exact Nat.zero_le _
  · by_cases h1008 : r.val < 1008
    · unfold HonestMaskReads.freeFrom
      simp only [h912, h1008, ↓reduceIte]
      unfold forestCellFreeNat forestPathAuxUsedNat at h
      simp only [h912, h1008, ↓reduceIte] at h
      exact freeFrom_path_aux ⟨r.val % 16, Nat.mod_lt _ (by omega)⟩ l h
    · have hk : r.val - 1008 < 16 := by omega
      have hrk : r.val = 1008 + (⟨r.val - 1008, hk⟩ : Fin 16).val := by dsimp; omega
      rw [hrk] at h ⊢
      exact freeFrom_late_aux ⟨r.val - 1008, hk⟩ l h

theorem elig_imp_maskCell (l : Fin 16) (r : Fin 1024)
    (h : PTOP.TracePhysP.physEquiv r ∈ PTOP.TraceModelP.elig modelPivot pvG l) :
    HonestMaskReads.MaskCell ⟨l.val, by omega⟩ r := by
  have hr_elig : PTOP.TraceLinkP.eligible r.val l.val := by
    have hmem : PTOP.TracePhysP.physEquiv r ∈ PTOP.TraceModelP.eligR pvG l :=
      Finset.mem_of_mem_erase h
    rw [PTOP.TraceModelP.eligR, Finset.mem_image] at hmem
    obtain ⟨j, hj, hjeq⟩ := hmem
    have hjr : j = r := PTOP.TracePhysP.physEquiv.injective hjeq
    subst hjr
    exact (Finset.mem_filter.mp hj).2
  have hf := (forestCellFreeNat_iff_eligible r.val l.val r.isLt l.isLt).mpr hr_elig
  left
  exact ⟨l.isLt, forestCellFreeNat_imp_freeFrom r l hf⟩

theorem honestTrace_high_zero
    (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (c : Fin 29) (b : Fin 1024) (hc : 16 ≤ c.val) :
    NonVacuityW12.honestTrace x w hwh.1 c b = 0 := by
  have hlt16 : ¬ c.val < 16 := by omega
  have hlt11 : ¬ c.val < 11 := by omega
  have hle12 : ¬ c.val ≤ 12 := by omega
  have hle15 : ¬ c.val ≤ 15 := by omega
  have hne0 : c.val ≠ 0 := by omega
  have hne1 : c.val ≠ 1 := by omega
  have hne10 : c.val ≠ 10 := by omega
  have hnot210 : ¬ (2 ≤ c.val ∧ c.val < 10) := by omega
  have hnotle8 : ¬ c.val ≤ 8 := by omega
  unfold NonVacuityW12.honestTrace
  have hmatch : ∀ (v : R0P.Variant) (hv : x.variant = v),
      (match hv' : v with
       | .withdrawal => AspisRefine.HonestCopyHelper.traceOf x w hwh.1.1.1.1 (hv.trans hv')
       | .privateTransfer => AspisRefine.HonestCopyHelper.traceOfT x w hwh.1.1.1 (hv.trans hv')) c b = 0 := by
    intro v hv
    cases v with
    | withdrawal =>
      dsimp only
      unfold AspisRefine.HonestCopyHelper.traceOf AspisRefine.HonestDigestPlacement.traceG
        AspisRefine.HonestBlockPlacement.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ c b (Or.inl hc)]
      simp only [AspisRefine.HonestBlockPlacement.seed, hlt16, false_and, ↓reduceDIte]
      unfold AspisRefine.HonestLinkedTrace.traceG AspisRefine.HonestMembershipTrace.trace
        AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ c b (Or.inl hc)]
      simp only [AspisRefine.HonestScheduleTrace.seed, AspisRefine.HonestNodeTrace.seed,
        AspisRefine.HonestPathTrace.fill, hlt16, hne0, hnotle8, ↓reduceDIte, ↓reduceIte,
        ite_self, dite_eq_ite]
      unfold AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
      simp only [hne0, hne1, hnot210, hne10, ↓reduceDIte, ↓reduceIte, ite_self, dite_eq_ite]
      simp only [AspisRefine.HonestValueTrace.putValuesOf, hlt11, hle12, hle15,
        and_false, false_and, ↓reduceIte]
      simp [AspisRefine.HonestAssetTrace.seed, hne1]
    | privateTransfer =>
      dsimp only
      unfold AspisRefine.HonestCopyHelper.traceOfT AspisRefine.HonestDigestPlacement.traceT
        AspisRefine.HonestBlockPlacement.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ c b (Or.inl hc)]
      simp only [AspisRefine.HonestBlockPlacement.seed, hlt16, false_and, ↓reduceDIte]
      unfold AspisRefine.HonestLinkedTrace.traceT AspisRefine.HonestMembershipTrace.trace
        AspisRefine.HonestNodeTrace.trace AspisRefine.HonestScheduleTrace.trace
      rw [AspisRefine.HonestPoseidonTrace.preserves _ c b (Or.inl hc)]
      simp only [AspisRefine.HonestScheduleTrace.seed, AspisRefine.HonestNodeTrace.seed,
        AspisRefine.HonestPathTrace.fill, hlt16, hne0, hnotle8, ↓reduceDIte, ↓reduceIte,
        ite_self, dite_eq_ite]
      unfold AspisRefine.HonestLinkedTrace.innerT AspisRefine.HonestLinkedTrace.putOutT
        AspisRefine.HonestLinkedTrace.innerG AspisRefine.HonestLinkedTrace.putPairG
      simp only [hne0, hne1, hnot210, hne10, ↓reduceDIte, ↓reduceIte, ite_self, dite_eq_ite]
      simp only [AspisRefine.HonestValueTrace.putValuesOf, hlt11, hle12, hle15,
        and_false, false_and, ↓reduceIte]
      simp [AspisRefine.HonestAssetTrace.seed, hne1]
  exact hmatch x.variant rfl

/-! ## 4. Exact PVSim-Derived `CoinSlicer` (`slicerOfPVSim`) -/

/-- Dummy-payload `Ready21` carrying ONLY the oracle-derived `maskStreamOf` and `dStreamOf`
(zero witness dependence; `readyPair23` reads ONLY `maskWords` and `dWords`). -/
def ready21OfRun (H : Bytes → State) (ctx : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    Ready21 where
  payload := fun _ => []
  maskWords := (maskStreamOf H ctx sec).value.getD []
  dWords := (dStreamOf H ctx sec).value.getD []

/-- The decoded `(A, B)` pair from PVSim's `readyPair23` on `(maskStreamOf, dStreamOf)`. -/
def pvPairOfRun (H : Bytes → State) (ctx : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :=
  readyPair23 modelPivot pvG MBase pvLayout MWords MTower (ready21OfRun H ctx sec)

/-- Exact `AttemptRandomness` unpacked from `pvPairOfRun` (zero witness dependence). -/
def randOfPVSim (H : Bytes → State) (ctx : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) :
    AttemptRandomness :=
  let p := pvPairOfRun H ctx sec
  { maskNonce := sec.nonce
    m := fun c r =>
      if hc : c.val < 16 then
        let c16 : Fin 16 := ⟨c.val, hc⟩
        ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG c16) (p.2.1 c16)
          (PTOP.TracePhysP.physEquiv r) : MBase) : MF).re.re
      else if c.val < 26 then
        (balancedAt modelPivot pvG.inactive
          (PTOP.ConcreteSources.aSource MBase 10 p.1 c) (PTOP.TracePhysP.physEquiv r)).re.re
      else 0
    gCol := fun r =>
      qm31Equiv (balancedAt modelPivot pvG.inactive
        (PTOP.ConcreteSources.aSource MBase 10 p.1 27) (PTOP.TracePhysP.physEquiv r))
    dRaw := fun r =>
      qm31Equiv (PTOP.ConcreteSources.aSource MBase 10 p.1 28 (PTOP.TracePhysP.physEquiv r))
    padDraws := fun r =>
      qm31Equiv (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
        (PTOP.TracePhysP.physEquiv r))
    salts := saltsOfRun H ctx sec }

/-- Exact PVSim-derived `CoinSlicer` for G32's `wAttemptFull`. -/
def slicerOfPVSim (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets) : CoinSlicer where
  slice := fun _ k8 => randOfPVSim H (runOf k8).1 (runOf k8).2

theorem readyPair23_ready21OfRun_eq_restrict
    (H : Bytes → State) (enc : PVSim.Prelude.Encoder) (w : PVSim.Prelude.Witness)
    (ctx : PVSim.Prelude.Context) (sec : PVSim.Prelude.Secrets) (store : PVSim.Prelude.Store)
    (readyRaw : PVSim.Prelude.Ready)
    (hacc : (PVSim.Prelude.material H enc w ctx sec store).outcome = .Accepted readyRaw) :
    readyPair23 modelPivot pvG MBase pvLayout MWords MTower (ready21OfRun H ctx sec) =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw) := by
  have hm_eq : (maskStreamOf H ctx sec).value.getD [] = (restrictReady21 readyRaw).maskWords ∧
      (dStreamOf H ctx sec).value.getD [] = (restrictReady21 readyRaw).dWords := by
    unfold PVSim.Prelude.material at hacc
    unfold maskStreamOf maskSeedOf dStreamOf dSeedOf
    cases hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H (PVSim.Prelude.maskFrame ctx sec.root)) 21345 PVSim.Prelude.initial).value with
    | none => simp [hm] at hacc
    | some ms =>
      simp only [hm] at hacc
      cases hd : (PVSim.Prelude.stream H true
        (PVSim.Prelude.answer H (.dSeed (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame ctx))
          (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame ctx sec.root))))
        4096 PVSim.Prelude.initial).value with
      | none => simp [hd] at hacc
      | some ds =>
        simp only [hd, PVSim.Prelude.Outcome.Accepted.injEq] at hacc
        subst hacc
        exact ⟨rfl, rfl⟩
  unfold readyPair23 readySources23 parseRaw23
  have hm1 : (ready21OfRun H ctx sec).maskWords = (restrictReady21 readyRaw).maskWords := hm_eq.1
  have hm2 : (ready21OfRun H ctx sec).dWords = (restrictReady21 readyRaw).dWords := hm_eq.2
  rw [hm1, hm2]

theorem slicerOfPVSim_of_material_accepted
    (H : Bytes → State) (enc : PVSim.Prelude.Encoder) (w : PVSim.Prelude.Witness)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (readyRaw : PVSim.Prelude.Ready)
    (hacc : (PVSim.Prelude.material H enc w (runOf k8).1 (runOf k8).2 store).outcome = .Accepted readyRaw) :
    ¬ RefusedMaskSampler (msOfRun H runOf) coins k8 ∧
    ¬ RefusedDSampler (msOfRun H runOf) coins k8 ∧
    ((slicerOfPVSim H runOf).slice coins k8).maskNonce = (runOf k8).2.nonce ∧
    ((slicerOfPVSim H runOf).slice coins k8).salts 0 = readyRaw.c1Salt ∧
    ((slicerOfPVSim H runOf).slice coins k8).salts 1 = readyRaw.c2Salt ∧
    (∀ i, ((slicerOfPVSim H runOf).slice coins k8).salts 2 i =
      PVSim.Prelude.answer H (PVSim.Prelude.saltFrame H (runOf k8).1 (runOf k8).2.saltSeed 0x72 i)) ∧
    pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw) := by
  have hbase := slicerOfRun_of_material_accepted H enc w runOf store coins k8 readyRaw hacc
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2, ?_⟩
  exact readyPair23_ready21OfRun_eq_restrict H enc w (runOf k8).1 (runOf k8).2 store readyRaw hacc

/-! ## 5. Stage 5 Cell-for-Cell Equalities (All 29 Columns & `padQ`) -/

private theorem embed_rere_of_mem_mbase {x : MF} (hx : x ∈ MBase) :
    FieldInstanceVb.embed x.re.re = x := by
  obtain ⟨t, rfl⟩ := (FieldInstanceVb.mem_baseF x).mp hx
  simp

private theorem sum_image_physEquiv {α : Type} [AddCommMonoid α]
    (s : Finset (Fin 1024)) (f : TraceRows → α) :
    ∑ r ∈ s.image PTOP.TracePhysP.physEquiv, f r = ∑ j ∈ s, f (PTOP.TracePhysP.physEquiv j) := by
  rw [Finset.sum_image]
  intro a _ b _ h
  exact PTOP.TracePhysP.physEquiv.injective h

private theorem erase_image_physEquiv (s : Finset (Fin 1024)) (a : Fin 1024) :
    (s.image PTOP.TracePhysP.physEquiv).erase (PTOP.TracePhysP.physEquiv a) =
      (s.erase a).image PTOP.TracePhysP.physEquiv := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, b, hb, rfl⟩
    exact ⟨b, ⟨fun h => hne (congrArg PTOP.TracePhysP.physEquiv h), hb⟩, rfl⟩
  · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
    exact ⟨fun h => hne (PTOP.TracePhysP.physEquiv.injective h), b, hb, rfl⟩

private theorem balanceAt_apply {K : Type} [Field K]
    (I : Finset TraceRows) (d : TraceRows) (v : Column K 10) (x : TraceRows) :
    balanceAt I d v x = if x = d then -(∑ j ∈ I.erase d, v j) else v x := rfl

private theorem inactiveLAt_apply {K : Type} [Field K]
    (piv : TraceRows) (I : Finset TraceRows) (v : Column K 10) :
    inactiveLAt piv I v = v piv + ∑ j ∈ I, v j := by
  simp only [inactiveLAt, LinearMap.coe_mk, AddHom.coe_mk]

private theorem eligibleColumn_apply {K : Type} [AddCommGroup K]
    (S : Finset TraceRows) (b : {r // r ∈ S} → K) (x : TraceRows) :
    eligibleColumn S b x = if hr : x ∈ S then b ⟨x, hr⟩ else 0 := by
  simp only [eligibleColumn, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private theorem balancedAt_apply {K : Type} [Field K]
    (piv : TraceRows) (I : Finset TraceRows) (v : Column K 10) (x : TraceRows) :
    balancedAt piv I v x = if x = piv then -(∑ j ∈ I, v j) else v x := by
  simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk]

private theorem balanceColumnsAt_apply {K : Type} [Field K]
    (piv : TraceRows) (I : Finset TraceRows) (C : Columns K 10) (l : Fin 29) (x : TraceRows) :
    balanceColumnsAt piv I C l x = balancedAt piv I (C l) x := by
  simp only [balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private def preMF (c : CompiledPayment) (l : Fin 29) (row : TraceRows) : MF :=
  (WR c).pre l row

private theorem columnsAt23_PR_eq (c : CompiledPayment) (r : Ready21) (lam chi : MF) :
    columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant r lam chi =
    columnsAt23 modelPivot pvG MBase pvLayout MWords MTower
      (preMF c) (WR c).index (WR c).variant r lam chi := by
  rw [protocolLayout_eq_pvLayout c]
  rfl

private theorem padding23_PR_eq (c : CompiledPayment) (r : Ready21) :
    padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep r =
    padding23 modelPivot pvG MBase pvLayout MWords MTower MRep r := by
  rw [protocolLayout_eq_pvLayout c]
  rfl

attribute [local irreducible] pvG

-- expensive: simp/rw on the unfolded balance statement hits the recursion limit
set_option maxRecDepth 2048 in
private theorem balanceAt_allInactive_eq_g32
    (dep : Fin 1024) (f : Fin 1024 → MF) (r : Fin 1024) :
    balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv dep)
      (fun row => f (PTOP.TracePhysP.physEquiv.symm row)) (PTOP.TracePhysP.physEquiv r) =
    if r = dep then -(∑ j ∈ R0P.copyInactiveRows.erase dep, f j) else f r := by
  rw [balanceAt_apply]
  by_cases hrd : r = dep
  · subst hrd
    simp only [↓reduceIte]
    rw [allInactive_pvG, erase_image_physEquiv, sum_image_physEquiv]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.symm_apply_apply]
  · have hne : PTOP.TracePhysP.physEquiv r ≠ PTOP.TracePhysP.physEquiv dep :=
      fun h => hrd (PTOP.TracePhysP.physEquiv.injective h)
    simp only [hne, hrd, ↓reduceIte, Equiv.symm_apply_apply]

-- expensive: simp/rw on the unfolded masked-trace statement hits the recursion limit
set_option maxRecDepth 2048 in
/-- **Stage 5(a) — Base Trace Columns `0..15`**:
G32's `rustMaskedTrace T rand.m` equals PVSim's `columnsAt23` cell-for-cell on all 16 base columns
and all 1,024 physical rows. -/
theorem rustMaskedTrace_eq_columnsAt23_base
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (lam chi : MF) (l : Fin 16) (r : Fin 1024) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let rand := (slicerOfPVSim H runOf).slice coins k8
    FieldInstanceVb.embed (rustMaskedTrace T rand.m ⟨l.val, by omega⟩ r) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) := by
  dsimp only
  rw [columnsAt23_PR_eq]
  set T := NonVacuityW12.honestTrace x w hwh.1
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set p := readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  have hpre_T : ∀ j : Fin 1024, preMF c ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv j) =
      FieldInstanceVb.embed (T ⟨l.val, by omega⟩ j) := by
    intro j
    change (WR c).pre ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv j) = _
    rw [WR_pre, hpre_of_preOf39 c.compiled l j]
    have htr : absM31PA ((c.compiled.semantic_c1.c1.val[l.val]!).val[j.val]!) =
        T ⟨l.val, by omega⟩ j := htrace l j
    have hlt16 : l.val < c.compiled.semantic_c1.c1.val.length := by
      have hlen : c.compiled.semantic_c1.c1.val.length = 16 := by
        simpa using c.compiled.semantic_c1.c1.property
      omega
    have hval_eq : c.compiled.semantic_c1.c1[l.val]! = c.compiled.semantic_c1.c1.val[l.val]! := by
      change (c.compiled.semantic_c1.c1.val.getD l.val default) = (c.compiled.semantic_c1.c1.val[l.val]!)
      simp only [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt16, Option.getD_some]
    change (((c.compiled.semantic_c1.c1[l.val]!).val[j.val]!.val : Nat) : MF) = _
    rw [hval_eq, ← htr]
    have hcast : (((c.compiled.semantic_c1.c1.val[l.val]!).val[j.val]!.val : Nat) : MF) =
        FieldInstanceVb.embed (absM31PA ((c.compiled.semantic_c1.c1.val[l.val]!).val[j.val]!)) := by
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [FieldInstanceVb.embed, absM31PA]
    exact hcast
  have hM0 : ∀ j : Fin 1024,
      FieldInstanceVb.embed (HonestMaskReads.maskedBy T rand.m ⟨l.val, by omega⟩ j) =
        preMF c ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv j) +
        ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l)
          (PTOP.TracePhysP.physEquiv j) : MBase) : MF) := by
    intro j
    unfold HonestMaskReads.maskedBy
    by_cases hm : HonestMaskReads.MaskCell ⟨l.val, by omega⟩ j
    · rw [if_pos hm, map_add, hpre_T j]
      congr 1
      have hrand_m : rand.m ⟨l.val, by omega⟩ j =
          ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l)
            (PTOP.TracePhysP.physEquiv j) : MBase) : MF).re.re := by
        simp only [rand, slicerOfPVSim, randOfPVSim, l.isLt, ↓reduceDIte, hp_eq, p]
      rw [hrand_m]
      exact embed_rere_of_mem_mbase
        (eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l)
          (PTOP.TracePhysP.physEquiv j)).property
    · rw [if_neg hm, hpre_T j]
      have hnotelig : PTOP.TracePhysP.physEquiv j ∉ PTOP.TraceModelP.elig modelPivot pvG l :=
        fun helig => hm (elig_imp_maskCell l j helig)
      have hzero : ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l)
          (PTOP.TracePhysP.physEquiv j) : MBase) : MF) = 0 := by
        simp [eligibleColumn, hnotelig]
      rw [hzero, add_zero]
  -- Simplify RHS `columnsAt23` on base lane `l < 16`
  have hcol_rhs :
      columnsAt23 modelPivot pvG MBase pvLayout MWords MTower
        (preMF c) (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) =
      balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
        (fun row => preMF c ⟨l.val, by omega⟩ row +
          ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF))
        (PTOP.TracePhysP.physEquiv r) := by
    unfold columnsAt23 sourceColumns
    have ha0 : aColumns (balanceColumnsAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1))
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) = 0 := by
      unfold aColumns aLane; rw [if_neg (by dsimp only; omega)]; rfl
    have hb_eq : bColumns (balanceColumnsAt modelPivot pvG.inactive
        (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi +
         PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
           (PTOP.TraceModelP.depR modelPivot pvG) p.2))
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) =
      balancedAt modelPivot pvG.inactive
        (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi ⟨l.val, by omega⟩ +
         PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
           (PTOP.TraceModelP.depR modelPivot pvG) p.2 ⟨l.val, by omega⟩) (PTOP.TracePhysP.physEquiv r) := by
      unfold bColumns aLane
      rw [if_neg (by dsimp only; omega)]
      exact balanceColumnsAt_apply _ _ _ _ _
    change aColumns (balanceColumnsAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1))
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) +
      bColumns (balanceColumnsAt modelPivot pvG.inactive
        (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi +
         PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
           (PTOP.TraceModelP.depR modelPivot pvG) p.2))
        ⟨l.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) = _
    rw [ha0, zero_add, hb_eq]
    have hwit : witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi ⟨l.val, by omega⟩ =
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
          (preMF c ⟨l.val, by omega⟩) := by
      funext row
      unfold witnessAt23
      rw [if_neg (show (⟨l.val, by omega⟩ : Fin 29) ≠ 26 by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      rw [adjusted_trace_column, depR_pvG l]
    have hb2 : PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
        (PTOP.TraceModelP.depR modelPivot pvG) p.2 ⟨l.val, by omega⟩ =
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
          (fun row => ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF)) := by
      have htr := PTOP.ConcreteSources2Pivot.trace_eq modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
        (PTOP.TraceModelP.depR modelPivot pvG) p.2 l
      rw [depR_pvG l] at htr
      have hu : (⟨l.val, by omega⟩ : Fin 29) = uLane ⟨l.val, by omega⟩ := by
        unfold uLane; simp [l.isLt]
      rw [hu, htr]
      funext row
      rw [balanceAt_apply, balanceAt_apply]
      split_ifs <;> simp [map_neg, map_sum]
    rw [hwit, hb2]
    have hsum_bal : ∀ v1 v2 : Column MF 10,
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023) v1 +
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023) v2 =
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023) (fun row => v1 row + v2 row) :=
      fun v1 v2 => (map_add (balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)) v1 v2).symm
    rw [hsum_bal]
    have h1023_mem : PTOP.TracePhysP.physEquiv (1023 : Fin 1024) ∈ allInactive modelPivot pvG :=
      (mem_allInactive_pvG_iff 1023).mpr AspisRefine.HonestOpeningCausalW14.row1023_inactive
    have hbal_id : balancedAt modelPivot pvG.inactive
        (balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
          (fun row => preMF c ⟨l.val, by omega⟩ row +
            ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF))) =
        balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
          (fun row => preMF c ⟨l.val, by omega⟩ row +
            ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF)) := by
      have hzero : inactiveLAt modelPivot pvG.inactive
          (balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 1023)
            (fun row => preMF c ⟨l.val, by omega⟩ row +
              ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF))) = 0 := by
        rw [PTOP.ConcreteSources2Pivot.inactive_sum modelPivot pvG pvPivot_not_mem_inactive]
        exact PTOP.ConcreteSources2.sum_balanceAt _ _ h1023_mem _
      funext row
      rw [balancedAt_apply]
      split_ifs with hpiv
      · subst hpiv
        rw [inactiveLAt_apply] at hzero
        exact (eq_neg_of_add_eq_zero_left hzero).symm
      · rfl
    exact congrFun hbal_id (PTOP.TracePhysP.physEquiv r)
  rw [hcol_rhs]
  have hbal_eq := balanceAt_allInactive_eq_g32 1023
    (fun j => FieldInstanceVb.embed (HonestMaskReads.maskedBy T rand.m ⟨l.val, by omega⟩ j)) r
  have hfun_eq : (fun row => preMF c ⟨l.val, by omega⟩ row +
      ((eligibleColumn (PTOP.TraceModelP.elig modelPivot pvG l) (p.2.1 l) row : MBase) : MF)) =
      (fun row => FieldInstanceVb.embed (HonestMaskReads.maskedBy T rand.m ⟨l.val, by omega⟩
        (PTOP.TracePhysP.physEquiv.symm row))) := by
    funext row
    have h := (hM0 (PTOP.TracePhysP.physEquiv.symm row)).symm
    simpa only [Equiv.apply_symm_apply] using h
  rw [hfun_eq, hbal_eq]
  unfold rustMaskedTrace balancedC1Trace
  dsimp only
  simp only [l.isLt, ↓reduceDIte]
  split_ifs with hr
  · simp [map_neg, map_sum]
  · rfl

/-- **Stage 5(b) — Mask-Only Columns `16..25`**:
G32's `rustMaskedTrace T rand.m` equals PVSim's `columnsAt23` cell-for-cell on all 10 mask-only
columns and all 1,024 physical rows. -/
theorem rustMaskedTrace_eq_columnsAt23_maskOnly
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (lam chi : MF) (cc : Fin 10) (r : Fin 1024) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let rand := (slicerOfPVSim H runOf).slice coins k8
    FieldInstanceVb.embed (rustMaskedTrace T rand.m ⟨16 + cc.val, by omega⟩ r) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
        ⟨16 + cc.val, by omega⟩ (PTOP.TracePhysP.physEquiv r) := by
  dsimp only
  rw [columnsAt23_PR_eq]
  set T := NonVacuityW12.honestTrace x w hwh.1
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set p := readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  set idx : Fin 29 := ⟨16 + cc.val, by omega⟩
  have hidx_val : idx.val = 16 + cc.val := rfl
  have hmc : HonestMaskReads.MaskCell idx r := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hT0 : T idx r = 0 := honestTrace_high_zero x w hwh idx r (by omega)
  have hlhs : rustMaskedTrace T rand.m idx r = rand.m idx r := by
    unfold rustMaskedTrace balancedC1Trace HonestMaskReads.maskedBy
    simp only [show ¬ idx.val < 16 by omega, ↓reduceDIte, hmc, ↓reduceIte, hT0, zero_add]
  rw [hlhs]
  have hrhs : columnsAt23 modelPivot pvG MBase pvLayout MWords MTower
      (preMF c) (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
      idx (PTOP.TracePhysP.physEquiv r) =
      balancedAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1 idx)
        (PTOP.TracePhysP.physEquiv r) := by
    unfold columnsAt23 sourceColumns
    change aColumns (balanceColumnsAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1))
        idx (PTOP.TracePhysP.physEquiv r) +
      bColumns (balanceColumnsAt modelPivot pvG.inactive _) idx (PTOP.TracePhysP.physEquiv r) = _
    have hb0 : bColumns (balanceColumnsAt modelPivot pvG.inactive
        (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi +
         PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
           (PTOP.TraceModelP.depR modelPivot pvG) p.2))
        idx (PTOP.TracePhysP.physEquiv r) = 0 := by
      unfold bColumns aLane; rw [if_pos (by omega)]; rfl
    rw [hb0, add_zero]
    unfold aColumns aLane; rw [if_pos (by omega)]
    exact balanceColumnsAt_apply _ _ _ _ _
  rw [hrhs]
  have hrand_m : rand.m idx r =
      (balancedAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1 idx)
        (PTOP.TracePhysP.physEquiv r)).re.re := by
    simp only [rand, slicerOfPVSim, randOfPVSim, show ¬ idx.val < 16 by omega,
      show idx.val < 26 by omega, ↓reduceDIte, ↓reduceIte, hp_eq, p]
  rw [hrand_m]
  have hmem : balancedAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1 idx)
      (PTOP.TracePhysP.physEquiv r) ∈ MBase := by
    have htyped := PTOP.ConcreteSources.aTyped_concrete MBase 10 p.1 idx (by omega)
    rw [balancedAt_apply]
    split_ifs
    · exact neg_mem (sum_mem fun j _ => htyped j)
    · exact htyped _
  exact embed_rere_of_mem_mbase hmem

/-- **Stage 5(c) — `g` Column (Lane 27)**:
G32's `rand.gCol` equals PVSim's `columnsAt23 ... 27` cell-for-cell on all 1,024 physical rows. -/
theorem gCol_eq_columnsAt23
    (c : CompiledPayment)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (lam chi : MF) (r : Fin 1024) :
    let rand := (slicerOfPVSim H runOf).slice coins k8
    qm31Equiv.symm (rand.gCol r) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
        27 (PTOP.TracePhysP.physEquiv r) := by
  dsimp only
  rw [columnsAt23_PR_eq]
  set p := readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  have hlhs : qm31Equiv.symm (((slicerOfPVSim H runOf).slice coins k8).gCol r) =
      balancedAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1 27)
        (PTOP.TracePhysP.physEquiv r) := by
    simp only [slicerOfPVSim, randOfPVSim, hp_eq, p, RingEquiv.symm_apply_apply]
  rw [hlhs]
  unfold columnsAt23 sourceColumns
  change _ = aColumns (balanceColumnsAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1))
      27 (PTOP.TracePhysP.physEquiv r) +
    bColumns (balanceColumnsAt modelPivot pvG.inactive _) 27 (PTOP.TracePhysP.physEquiv r)
  have hb0 : bColumns (balanceColumnsAt modelPivot pvG.inactive
      (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi +
       PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
         (PTOP.TraceModelP.depR modelPivot pvG) p.2))
      27 (PTOP.TracePhysP.physEquiv r) = 0 := by
    unfold bColumns aLane; rw [if_pos (by omega)]; rfl
  rw [hb0, add_zero]
  unfold aColumns aLane; rw [if_pos (by omega)]
  exact (balanceColumnsAt_apply _ _ _ _ _).symm

/-- **Stage 5(d) — `d` Column (Lane 28)**:
G32's `balancedD rand.dRaw` equals PVSim's `columnsAt23 ... 28` cell-for-cell on all 1,024 rows. -/
theorem balancedD_eq_columnsAt23
    (c : CompiledPayment)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (lam chi : MF) (r : Fin 1024) :
    let rand := (slicerOfPVSim H runOf).slice coins k8
    qm31Equiv.symm (balancedD rand.dRaw r) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
        28 (PTOP.TracePhysP.physEquiv r) := by
  dsimp only
  rw [columnsAt23_PR_eq]
  set p := readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  have hrhs : columnsAt23 modelPivot pvG MBase pvLayout MWords MTower
      (preMF c) (WR c).index (WR c).variant (restrictReady21 readyRaw) lam chi
      28 (PTOP.TracePhysP.physEquiv r) =
      balancedAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1 28)
        (PTOP.TracePhysP.physEquiv r) := by
    unfold columnsAt23 sourceColumns
    change aColumns (balanceColumnsAt modelPivot pvG.inactive (PTOP.ConcreteSources.aSource MBase 10 p.1))
        28 (PTOP.TracePhysP.physEquiv r) +
      bColumns (balanceColumnsAt modelPivot pvG.inactive _) 28 (PTOP.TracePhysP.physEquiv r) = _
    have hb0 : bColumns (balanceColumnsAt modelPivot pvG.inactive
        (witnessAt23 modelPivot pvG (preMF c) (WR c).index (WR c).variant lam chi +
         PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
           (PTOP.TraceModelP.depR modelPivot pvG) p.2))
        28 (PTOP.TracePhysP.physEquiv r) = 0 := by
      unfold bColumns aLane; rw [if_pos (by omega)]; rfl
    rw [hb0, add_zero]
    unfold aColumns aLane; rw [if_pos (by omega)]
    exact balanceColumnsAt_apply _ _ _ _ _
  rw [hrhs]
  unfold balancedD HonestHelperW2.balancePad
  rw [balancedAt_apply]
  have hraw : ∀ j : Fin 1024,
      qm31Equiv.symm (((slicerOfPVSim H runOf).slice coins k8).dRaw j) =
        PTOP.ConcreteSources.aSource MBase 10 p.1 28 (PTOP.TracePhysP.physEquiv j) := by
    intro j
    simp only [slicerOfPVSim, randOfPVSim, hp_eq, p, RingEquiv.symm_apply_apply]
  have hpiv : PTOP.TracePhysP.physEquiv r = modelPivot ↔ r = 0 := by
    change PTOP.TracePhysP.physEquiv r = PTOP.TracePhysP.physEquiv 0 ↔ r = 0
    exact PTOP.TracePhysP.physEquiv.injective.eq_iff
  by_cases hr0 : r = 0
  · rw [if_pos hr0, if_pos (hpiv.mpr hr0), map_sub, map_zero, zero_sub, map_sum]
    have hset : pvG.inactive = (R0P.copyInactiveRows.erase 0).image PTOP.TracePhysP.physEquiv := by
      ext y
      rw [pvG_inactive, Finset.mem_erase, Finset.mem_image]
      simp only [modelInactiveCode, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hne, b, hb, rfl⟩
        exact ⟨b, ⟨fun h0 => hne (by rw [h0]), hb⟩, rfl⟩
      · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
        exact ⟨fun h0 => hne (PTOP.TracePhysP.physEquiv.injective h0), b, hb, rfl⟩
    rw [hset, sum_image_physEquiv]
    exact congrArg Neg.neg (Finset.sum_congr (by ext j; simp only [Finset.mem_erase]) fun j _ => hraw j)
  · rw [if_neg hr0, if_neg (fun h => hr0 (hpiv.mp h))]
    exact hraw r

/-- **Stage 5(e) — H1 Padding (`padQ`, Lane 26 Padding)**:
G32's `HonestHelperW2.samplePad rand.padDraws` equals PVSim's `padding23` on all 1,024 rows. -/
theorem samplePad_eq_padding23
    (c : CompiledPayment)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (r : Fin 1024) :
    let rand := (slicerOfPVSim H runOf).slice coins k8
    qm31Equiv.symm (HonestHelperW2.samplePad rand.padDraws r) =
      MRep ((padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)).values r) := by
  dsimp only
  rw [padding23_PR_eq]
  set p := readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  have hrhs : MRep ((padding23 modelPivot pvG MBase pvLayout MWords MTower MRep
      (restrictReady21 readyRaw)).values r) =
      balanceAt (allInactive modelPivot pvG) modelPivot
        (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2)
        (PTOP.TracePhysP.physEquiv r) := by
    unfold padding23
    dsimp only
    rw [Equiv.apply_symm_apply, pvLayout_phys, balanceColumnsAt_apply]
    have hbal_p26 : balancedAt modelPivot pvG.inactive
        (PTOP.ConcreteSources2Pivot.bSource2 modelPivot pvG MBase (PTOP.TraceModelP.elig modelPivot pvG)
          (PTOP.TraceModelP.depR modelPivot pvG) p.2 26) =
        balanceAt (allInactive modelPivot pvG) modelPivot
          (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2) := by
      rw [PTOP.ConcreteSources2Pivot.padding_eq]
      have h0_mem : modelPivot ∈ allInactive modelPivot pvG :=
        (mem_allInactive_pvG_iff 0).mpr HonestHelperW2.row0_inactive
      have hzero : inactiveLAt modelPivot pvG.inactive
          (balanceAt (allInactive modelPivot pvG) modelPivot
            (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2)) = 0 := by
        rw [PTOP.ConcreteSources2Pivot.inactive_sum modelPivot pvG pvPivot_not_mem_inactive]
        exact PTOP.ConcreteSources2.sum_balanceAt _ _ h0_mem _
      funext row
      rw [balancedAt_apply]
      split_ifs with hpiv
      · subst hpiv
        rw [inactiveLAt_apply] at hzero
        exact (eq_neg_of_add_eq_zero_left hzero).symm
      · rfl
    exact congrFun hbal_p26 (PTOP.TracePhysP.physEquiv r)
  rw [hrhs]
  have hraw : ∀ j : Fin 1024,
      qm31Equiv.symm (((slicerOfPVSim H runOf).slice coins k8).padDraws j) =
        eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
          (PTOP.TracePhysP.physEquiv j) := by
    intro j
    simp only [slicerOfPVSim, randOfPVSim, hp_eq, p, RingEquiv.symm_apply_apply]
  have hdrawn : ∀ j : Fin 1024,
      qm31Equiv.symm (HonestHelperW2.drawnPad (((slicerOfPVSim H runOf).slice coins k8).padDraws) j) =
        eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
          (PTOP.TracePhysP.physEquiv j) := by
    intro j
    unfold HonestHelperW2.drawnPad
    by_cases hcond : ¬ R0P.CopyActiveRow j ∧ j ≠ 0
    · rw [if_pos hcond, hraw j]
    · rw [if_neg hcond, map_zero]
      have hnotmem : PTOP.TracePhysP.physEquiv j ∉ (allInactive modelPivot pvG).erase modelPivot := by
        intro hmem
        rw [Finset.mem_erase, mem_allInactive_pvG_iff] at hmem
        apply hcond
        refine ⟨hmem.2, fun h0 => hmem.1 (by rw [h0]; rfl)⟩
      rw [eligibleColumn_apply, dif_neg hnotmem]
  unfold HonestHelperW2.samplePad HonestHelperW2.balancePad
  have hbal_eq := balanceAt_allInactive_eq_g32 0
    (fun j => eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
      (PTOP.TracePhysP.physEquiv j)) r
  have hfun_eq : eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2 =
      fun row => eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
        (PTOP.TracePhysP.physEquiv (PTOP.TracePhysP.physEquiv.symm row)) := by
    funext row; rw [Equiv.apply_symm_apply]
  have hmp : modelPivot = PTOP.TracePhysP.physEquiv 0 := rfl
  have hpiv0 : balanceAt (allInactive modelPivot pvG) modelPivot
      (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2)
      (PTOP.TracePhysP.physEquiv r) =
    balanceAt (allInactive modelPivot pvG) (PTOP.TracePhysP.physEquiv 0)
      (fun row => eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2
        (PTOP.TracePhysP.physEquiv (PTOP.TracePhysP.physEquiv.symm row)))
      (PTOP.TracePhysP.physEquiv r) := by
    rw [← hfun_eq]
    exact congrArg (fun d => balanceAt (allInactive modelPivot pvG) d
      (eligibleColumn ((allInactive modelPivot pvG).erase modelPivot) p.2.2)
      (PTOP.TracePhysP.physEquiv r)) hmp
  rw [hpiv0, hbal_eq]
  split_ifs with hr0
  · rw [map_sub, map_zero, zero_sub, map_sum]
    exact congrArg Neg.neg (Finset.sum_congr (by ext j; simp only [Finset.mem_erase]) fun j _ => hdrawn j)
  · exact hdrawn r

end CpAlign
end
