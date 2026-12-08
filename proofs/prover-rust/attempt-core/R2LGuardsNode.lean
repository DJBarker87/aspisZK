import R2LBridge4AggOps

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem table_a_all_canon :
    fast_domain.TABLE_A.val.all (fun p => decide (p.1.val < 2147483647 ∧ p.2.val < 2147483647)) = true := by
  unfold fast_domain.TABLE_A
  simp only [Array.make_val]
  decide

private theorem table_b_all_canon :
    fast_domain.TABLE_B.val.all (fun p => decide (p.1.val < 2147483647 ∧ p.2.val < 2147483647)) = true := by
  unfold fast_domain.TABLE_B
  simp only [Array.make_val]
  decide

theorem table_a_entry_canon (i : Nat) (hi : i < 512) :
    CanonM31 (fast_domain.TABLE_A.val[i]!).1 ∧ CanonM31 (fast_domain.TABLE_A.val[i]!).2 := by
  have hlen : fast_domain.TABLE_A.val.length = 512 := fast_domain.TABLE_A.property
  have hlt : i < fast_domain.TABLE_A.val.length := by omega
  have hmem : fast_domain.TABLE_A.val[i]! ∈ fast_domain.TABLE_A.val := by
    rw [getElem!_pos fast_domain.TABLE_A.val i hlt]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp table_a_all_canon _ hmem
  simpa [CanonM31, AspisV8R15.ExactTowerBase.P] using of_decide_eq_true hall

theorem table_b_entry_canon (i : Nat) (hi : i < 512) :
    CanonM31 (fast_domain.TABLE_B.val[i]!).1 ∧ CanonM31 (fast_domain.TABLE_B.val[i]!).2 := by
  have hlen : fast_domain.TABLE_B.val.length = 512 := fast_domain.TABLE_B.property
  have hlt : i < fast_domain.TABLE_B.val.length := by omega
  have hmem : fast_domain.TABLE_B.val[i]! ∈ fast_domain.TABLE_B.val := by
    rw [getElem!_pos fast_domain.TABLE_B.val i hlt]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp table_b_all_canon _ hmem
  simpa [CanonM31, AspisV8R15.ExactTowerBase.P] using of_decide_eq_true hall

theorem usize_and511_lt (x : Usize) : (x &&& 511#usize).val < 512 := by
  have hand : (x &&& 511#usize).val = x.val &&& (511#usize).val := BitVec.toNat_and _ _
  rw [hand]
  have h511 : (511#usize).val = 2 ^ 9 - 1 := by decide
  rw [h511, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem usize_shr9_lt (_platform : I1.PlatformWord64) (x : Usize) (hx : x.val < 2 ^ 18) :
    (Std.Usize.wrapping_shr x 9#u32).val < 512 := by
  rw [PlatformWord.usize_wrapping_shr_val x 9#u32 (by decide)]
  change x.val / 2 ^ 9 < 512
  omega

/-- `fast_domain.fibre_point` is total and returns canonical `M31` coordinates on `[0, 2^18)`. -/
theorem fast_domain_fibre_point_total (platform : I1.PlatformWord64)
    (idx : Usize) (hidx : idx.val < 2 ^ 18) :
    ∃ p, fast_domain.fibre_point idx = ok p ∧ CanonM31 p.x ∧ CanonM31 p.y := by
  unfold fast_domain.fibre_point aspis_core.r0.domain.FibreIndex.get
  simp only [bind_ok, lift]
  let i := idx &&& 511#usize
  have hi_lt : i.val < 512 := usize_and511_lt idx
  have hlenA : fast_domain.TABLE_A.val.length = 512 := fast_domain.TABLE_A.property
  have hidxA : Array.index_usize fast_domain.TABLE_A i = ok fast_domain.TABLE_A.val[i.val]! := by
    unfold Array.index_usize
    have hlt : i.val < fast_domain.TABLE_A.val.length := by omega
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos fast_domain.TABLE_A.val i.val hlt]
  let i1 := Std.Usize.wrapping_shr idx 9#u32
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
  obtain ⟨pt, hpt, cpt, _⟩ := cm31_mul_refines { a := pA.1, b := pA.2 } { a := pB.1, b := pB.2 } cA cB
  refine ⟨{ x := pt.a, y := pt.b }, ?_, cpt.1, cpt.2⟩
  have htvA : fast_domain.table_value pA = ok { a := pA.1, b := pA.2 } := rfl
  have htvB : fast_domain.table_value pB = ok { a := pB.1, b := pB.2 } := rfl
  rw [hidxA, bind_ok, htvA, bind_ok, hidxB, bind_ok, htvB, bind_ok, hpt, bind_ok]

/-- `fast_domain.line_node` is total and returns a canonical `M31` on `[0, 2^18)`. -/
theorem fast_domain_line_node_total (platform : I1.PlatformWord64)
    (idx : Usize) (hidx : idx.val < 2 ^ 18) :
    ∃ node, fast_domain.line_node idx = ok node ∧ CanonM31 node := by
  obtain ⟨p, hp, cpx, _⟩ := fast_domain_fibre_point_total platform idx hidx
  obtain ⟨sq, hsq, csq, _⟩ := m31_mul_refines p.x p.x cpx cpx
  obtain ⟨dbl, hdbl, cdbl, _⟩ := m31_double_refines sq csq
  have c1 : CanonM31 aspis_core.field.M31.ONE := by
    unfold CanonM31 aspis_core.field.M31.ONE AspisV8R15.ExactTowerBase.P; decide
  obtain ⟨out, hout, cout, _⟩ := m31_sub_refines dbl aspis_core.field.M31.ONE cdbl c1
  refine ⟨out, ?_, cout⟩
  unfold fast_domain.line_node
  rw [hp, bind_ok, hsq, bind_ok, hdbl, bind_ok, hout]

private theorem lt_usize_size_of_lt_2_18 (_platform : I1.PlatformWord64)
    {n : Nat} (h : n < 2 ^ 18) : n < 2 ^ UScalarTy.Usize.numBits :=
  PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)

/-- The `FieldInstance54.M31` value computed by `fast_domain.line_node` at `idx < 2^18`. -/
def lineNodeVal (platform : I1.PlatformWord64) (idx : Nat) : FieldInstance54.M31 :=
  if h : idx < 2 ^ 18 then
    absM31 (Classical.choose (fast_domain_line_node_total platform
      (Usize.ofNatCore idx (lt_usize_size_of_lt_2_18 platform h)) h))
  else 0

/-- Embed `lineNodeVal platform idx` into `FieldInstance54.WideE` (`re = ⟨⟨val, 0⟩, ⟨0, 0⟩⟩`, `im = 0`)
    so that `PTOP.GuardModel.limb (node idx).re 0 = lineNodeVal platform idx`. -/
def lineNodeWide (platform : I1.PlatformWord64) (idx : Nat) : FieldInstance54.WideE :=
  ⟨⟨⟨lineNodeVal platform idx, 0⟩, ⟨0, 0⟩⟩, 0⟩

theorem line_node_eq_of_wide (platform : I1.PlatformWord64)
    (idx : Usize) (hidx : idx.val < 2 ^ 18) :
    ∃ node, fast_domain.line_node idx = ok node ∧ CanonM31 node ∧
      absM31 node = PTOP.GuardModel.limb (lineNodeWide platform idx.val).re 0 := by
  let idx' := Usize.ofNatCore idx.val (lt_usize_size_of_lt_2_18 platform hidx)
  have heq : idx' = idx := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
  have hspec := Classical.choose_spec (fast_domain_line_node_total platform idx' hidx)
  refine ⟨Classical.choose (fast_domain_line_node_total platform idx' hidx), ?_, hspec.2, ?_⟩
  · rw [← heq]; exact hspec.1
  · unfold lineNodeWide lineNodeVal PTOP.GuardModel.limb
    simp only [dif_pos hidx]
    rfl

#print axioms fast_domain_line_node_total
#print axioms line_node_eq_of_wide

end PTOP.R2L.C
end
