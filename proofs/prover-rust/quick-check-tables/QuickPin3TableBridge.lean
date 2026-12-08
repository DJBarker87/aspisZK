import QuickPin3TableCheck
import QuickPin3TableArith
import PlatformWord

/-! Thin line-node value bridge at `pin3`:
imports pre-checked `TABLE_A` / `TABLE_B` (`QuickPin3TableCheck`) and pure
field/Nat arithmetic (`QuickPin3TableArith`), and proves that for every
`idx < 2^18` under `PlatformWord64`,
`lineNodeWide platform idx = algebraMap QM31 WideE (2 * (embed (circlePower idx).re)^2 - 1)`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PTOP.QuickPin3

open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L PTOP.R2L.C
open AspisV8R15.ExactTowerBase

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private theorem prodBitsNat_eq_arith (acc : Nat × Nat) (steps : List (Nat × Nat)) (n : Nat) :
    prodBitsNat acc steps n = TableArith.prodBitsNat acc steps n := by
  induction steps generalizing acc n with
  | nil => rfl
  | cons s rest ih => exact ih _ _

private theorem table_a_entry_ofNat (i : Nat) (hi : i < 512) :
    let pA := fast_domain.TABLE_A.val[i]!
    absCM31 { a := pA.1, b := pA.2 } =
      TableArith.ofNatCM (TableArith.prodBitsNat TableArith.g0Lit TableArith.stepsALit i) := by
  intro pA
  have hlen : fast_domain.TABLE_A.val.length = 512 := fast_domain.TABLE_A.property
  have hlt : i < fast_domain.TABLE_A.val.length := by omega
  have hget := checkTableNat_getElem g0Lit stepsALit 0 fast_domain.TABLE_A.val table_a_check_eq i hlt
  simp only [Nat.zero_add] at hget
  have hpA : pA = fast_domain.TABLE_A.val[i]'hlt := getElem!_pos fast_domain.TABLE_A.val i hlt
  rw [← prodBitsNat_eq_arith]
  ext
  · simp only [absCM31, absM31, TableArith.ofNatCM, hpA, hget.1]; rfl
  · simp only [absCM31, absM31, TableArith.ofNatCM, hpA, hget.2]; rfl

private theorem table_b_entry_ofNat (j : Nat) (hj : j < 512) :
    let pB := fast_domain.TABLE_B.val[j]!
    absCM31 { a := pB.1, b := pB.2 } =
      TableArith.ofNatCM (TableArith.prodBitsNat (1, 0) TableArith.stepsBLit j) := by
  intro pB
  have hlen : fast_domain.TABLE_B.val.length = 512 := fast_domain.TABLE_B.property
  have hlt : j < fast_domain.TABLE_B.val.length := by omega
  have hget := checkTableNat_getElem (1, 0) stepsBLit 0 fast_domain.TABLE_B.val table_b_check_eq j hlt
  simp only [Nat.zero_add] at hget
  have hpB : pB = fast_domain.TABLE_B.val[j]'hlt := getElem!_pos fast_domain.TABLE_B.val j hlt
  rw [← prodBitsNat_eq_arith]
  ext
  · simp only [absCM31, absM31, TableArith.ofNatCM, hpB, hget.1]; rfl
  · simp only [absCM31, absM31, TableArith.ofNatCM, hpB, hget.2]; rfl

theorem fast_domain_fibre_point_val (platform : I1.PlatformWord64)
    (idx : Usize) (hidx : idx.val < 2 ^ 18) :
    ∃ p, fast_domain.fibre_point idx = ok p ∧ CanonM31 p.x ∧ CanonM31 p.y ∧
      absM31 p.x = (TableArith.circlePowerPin3 idx.val).re ∧
      absM31 p.y = (TableArith.circlePowerPin3 idx.val).im := by
  unfold fast_domain.fibre_point aspis_core.r0.domain.FibreIndex.get
  simp only [bind_ok, lift]
  let i := idx &&& 511#usize
  have hi_val : i.val = idx.val % 512 := by
    have hand : i.val = idx.val &&& (511#usize).val := BitVec.toNat_and _ _
    rw [hand, show (511#usize).val = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hi_lt : i.val < 512 := usize_and511_lt idx
  have hlenA : fast_domain.TABLE_A.val.length = 512 := fast_domain.TABLE_A.property
  have hidxA : Array.index_usize fast_domain.TABLE_A i = ok fast_domain.TABLE_A.val[i.val]! := by
    unfold Array.index_usize
    have hlt : i.val < fast_domain.TABLE_A.val.length := by omega
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos fast_domain.TABLE_A.val i.val hlt]
  let i1 := Std.Usize.wrapping_shr idx 9#u32
  have hi1_val : i1.val = idx.val / 512 :=
    PlatformWord.usize_wrapping_shr_val idx 9#u32 (by decide)
  have hi1_lt : i1.val < 512 := usize_shr9_lt platform idx hidx
  have hlenB : fast_domain.TABLE_B.val.length = 512 := fast_domain.TABLE_B.property
  have hidxB : Array.index_usize fast_domain.TABLE_B i1 = ok fast_domain.TABLE_B.val[i1.val]! := by
    unfold Array.index_usize
    have hlt : i1.val < fast_domain.TABLE_B.val.length := by omega
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos fast_domain.TABLE_B.val i1.val hlt]
  let pA := fast_domain.TABLE_A.val[i.val]!
  let pB := fast_domain.TABLE_B.val[i1.val]!
  have cA : CanonCM31 { a := pA.1, b := pA.2 } := table_a_entry_canon i.val hi_lt
  have cB : CanonCM31 { a := pB.1, b := pB.2 } := table_b_entry_canon i1.val hi1_lt
  obtain ⟨pt, hpt, cpt, hpt_val⟩ := cm31_mul_refines { a := pA.1, b := pA.2 } { a := pB.1, b := pB.2 } cA cB
  have hcm_eq : absCM31 pt = TableArith.circlePowerPin3 idx.val := by
    rw [hpt_val, table_a_entry_ofNat i.val hi_lt, table_b_entry_ofNat i1.val hi1_lt,
      hi_val, hi1_val, TableArith.tableA_mul_tableB_eq_circlePower]
  refine ⟨{ x := pt.a, y := pt.b }, ?_, cpt.1, cpt.2,
    congrArg (fun z : FieldInstance54.CM31 => z.re) hcm_eq,
    congrArg (fun z : FieldInstance54.CM31 => z.im) hcm_eq⟩
  have htvA : fast_domain.table_value pA = ok { a := pA.1, b := pA.2 } := rfl
  have htvB : fast_domain.table_value pB = ok { a := pB.1, b := pB.2 } := rfl
  rw [hidxA, bind_ok, htvA, bind_ok, hidxB, bind_ok, htvB, bind_ok, hpt, bind_ok]

theorem lineNodeVal_eq_native (platform : I1.PlatformWord64) (idx : Nat) (hidx : idx < 2 ^ 18) :
    lineNodeVal platform idx =
      2 * (TableArith.circlePowerPin3 idx).re * (TableArith.circlePowerPin3 idx).re - 1 := by
  have hlt : idx < 2 ^ UScalarTy.Usize.numBits :=
    PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)
  let u : Usize := Usize.ofNatCore idx hlt
  have hu : u.val = idx := Usize.ofNatCore_val_eq _
  have hu_lt : u.val < 2 ^ 18 := hu.symm ▸ hidx
  obtain ⟨p, hp, cpx, _, hpx, _⟩ := fast_domain_fibre_point_val platform u hu_lt
  obtain ⟨sq, hsq, csq, hsq_val⟩ := m31_mul_refines p.x p.x cpx cpx
  obtain ⟨dbl, hdbl, cdbl, hdbl_val⟩ := PTOP.R2L.C.m31_double_refines sq csq
  have c1 : CanonM31 aspis_core.field.M31.ONE := by
    unfold CanonM31 aspis_core.field.M31.ONE; decide
  obtain ⟨out, hout, _, hout_val⟩ := m31_sub_refines dbl aspis_core.field.M31.ONE cdbl c1
  have hln : fast_domain.line_node u = ok out := by
    unfold fast_domain.line_node
    rw [hp, bind_ok, hsq, bind_ok, hdbl, bind_ok, hout]
  have hspec := Classical.choose_spec (fast_domain_line_node_total platform u hu_lt)
  have heq : Classical.choose (fast_domain_line_node_total platform u hu_lt) = out :=
    Result.ok.injEq.mp (hspec.1.symm.trans hln)
  unfold lineNodeVal
  simp only [hidx, ↓reduceDIte]
  change absM31 (Classical.choose (fast_domain_line_node_total platform u hu_lt)) = _
  rw [heq, hout_val, hdbl_val, hsq_val, hpx, hu]
  have hone : absM31 aspis_core.field.M31.ONE = 1 := by
    simp [absM31, aspis_core.field.M31.ONE]
  rw [hone, mul_assoc]

theorem lineNodeWide_eq_interpolationNode (platform : I1.PlatformWord64)
    (idx : Nat) (hidx : idx < 2 ^ 18) :
    lineNodeWide platform idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (TableArith.circlePowerPin3 idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (TableArith.circlePowerPin3 idx).re - 1) := by
  unfold lineNodeWide
  rw [lineNodeVal_eq_native platform idx hidx, TableArith.embed_lineNode_eq]
  rfl

#print axioms lineNodeWide_eq_interpolationNode

end PTOP.QuickPin3
end
