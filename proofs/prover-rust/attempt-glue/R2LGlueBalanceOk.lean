import R2LMaterialBalance
import R2LMaterialM31Balance
import Scan
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding
open PTOP.R2L.Material

private theorem bal_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

theorem m31_add_ok (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.add a b = ok c := by
  simp only [aspis_core.field.M31.add, lift, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_sub_ok (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.sub a b = ok c := by
  simp only [aspis_core.field.M31.sub, lift, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem cm31_add_ok (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.add a b = ok c := by
  unfold aspis_core.field.CM31.add
  obtain ⟨m, hm⟩ := m31_add_ok a.a b.a
  obtain ⟨m1, hm1⟩ := m31_add_ok a.b b.b
  exact ⟨{ a := m, b := m1 }, by simp [hm, hm1]⟩

theorem cm31_sub_ok (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.sub a b = ok c := by
  unfold aspis_core.field.CM31.sub
  obtain ⟨m, hm⟩ := m31_sub_ok a.a b.a
  obtain ⟨m1, hm1⟩ := m31_sub_ok a.b b.b
  exact ⟨{ a := m, b := m1 }, by simp [hm, hm1]⟩

theorem qm31_add_ok (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.add a b = ok c := by
  unfold aspis_core.field.QM31.add
  obtain ⟨c0, hc0⟩ := cm31_add_ok a.c0 b.c0
  obtain ⟨c1, hc1⟩ := cm31_add_ok a.c1 b.c1
  exact ⟨{ c0 := c0, c1 := c1 }, by simp [hc0, hc1]⟩

theorem qm31_sub_ok (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.sub a b = ok c := by
  unfold aspis_core.field.QM31.sub
  obtain ⟨c0, hc0⟩ := cm31_sub_ok a.c0 b.c0
  obtain ⟨c1, hc1⟩ := cm31_sub_ok a.c1 b.c1
  exact ⟨{ c0 := c0, c1 := c1 }, by simp [hc0, hc1]⟩

private theorem tableSum_ok {A : Type} (platform : I1.PlatformWord64)
    (add : A → A → Result A) (hadd : ∀ x y, ∃ z, add x y = ok z)
    (values : Slice A) (hvlen : values.val.length = 1024)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :
    ∀ n (sum : A) (row : Usize), row.val + n = 1024 →
      ∃ out, tableSum add values active dependent n sum row = ok out := by
  intro n
  induction n with
  | zero => intro sum row _; exact ⟨sum, rfl⟩
  | succ m ih =>
    intro sum row hrow
    have hlen_a : active.val.length = 1024 := by
      simp [show (1024#usize).val = 1024 from rfl]
    have hget_a : Aeneas.Std.Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Aeneas.Std.Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hstep : ∃ nxt, tableStep add sum (active.val[row.val]'(by omega)) row dependent values = ok nxt := by
      unfold tableStep
      cases active.val[row.val]'(by omega)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hne : (row != dependent) = true
        · simp only [hne, ↓reduceIte]
          have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
            unfold Slice.index_usize
            rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
          obtain ⟨z, hz⟩ := hadd sum (values.val[row.val]'(by omega))
          exact ⟨z, by rw [hget_v]; simp [hz]⟩
        · simp only [hne, ↓reduceIte]; exact ⟨sum, rfl⟩
      · exact ⟨sum, rfl⟩
    obtain ⟨nxt, hnxt⟩ := hstep
    have hrow1 := bal_usize_wrapping_add_val platform row 1#usize (by simp; omega)
    obtain ⟨out, hout⟩ := ih nxt (Usize.wrapping_add row 1#usize) (by rw [hrow1]; simp; omega)
    refine ⟨out, ?_⟩
    unfold tableSum
    rw [hget_a]; simp only [bind_ok]
    rw [hnxt]; simp only [bind_ok]
    exact hout

/-- `balanceM31Table` unconditionally succeeds whenever `values.val.length = 1024`,
`dependent.val < 1024`, and `active.val[dependent.val]! = false`. -/
theorem balanceM31Table_ok (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (dependent : Usize) (hdep : dependent.val < 1024)
    (active : Aeneas.Std.Array Bool 1024#usize) (hinact : active.val[dependent.val]! = false) :
    ∃ balanced, balanceM31Table values dependent active = ok (.Ok (), balanced) := by
  unfold balanceM31Table
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen])
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hlen_a : active.val.length = 1024 := by
    simp [show (1024#usize).val = 1024 from rfl]
  have hget_a : Aeneas.Std.Array.index_usize active dependent = ok false := by
    unfold Aeneas.Std.Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dependent.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  rw [hget_a]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨sum, hsum⟩ := tableSum_ok platform aspis_core.field.M31.add m31_add_ok
    values hvlen active dependent 1024 aspis_core.field.M31.ZERO 0#usize (by simp)
  rw [hsum]; simp only [bind_ok]
  obtain ⟨repl, hrepl⟩ := m31_sub_ok aspis_core.field.M31.ZERO sum
  rw [hrepl]; simp only [bind_ok]
  have hupd : ∃ u, Slice.update values dependent repl = ok u := by
    unfold Slice.update
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega : dependent.val < values.val.length)]
  obtain ⟨u, hu⟩ := hupd
  rw [hu]; exact ⟨u, by simp only [bind_ok]⟩

/-- `balanceTable` (QM31) unconditionally succeeds whenever `values.val.length = 1024`,
`dependent.val < 1024`, and `active.val[dependent.val]! = false`. -/
theorem balanceTable_ok (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (dependent : Usize) (hdep : dependent.val < 1024)
    (active : Aeneas.Std.Array Bool 1024#usize) (hinact : active.val[dependent.val]! = false) :
    ∃ balanced, balanceTable values dependent active = ok (.Ok (), balanced) := by
  unfold balanceTable
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen])
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hlen_a : active.val.length = 1024 := by
    simp [show (1024#usize).val = 1024 from rfl]
  have hget_a : Aeneas.Std.Array.index_usize active dependent = ok false := by
    unfold Aeneas.Std.Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dependent.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  rw [hget_a]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨sum, hsum⟩ := tableSum_ok platform aspis_core.field.QM31.add qm31_add_ok
    values hvlen active dependent 1024 aspis_core.field.QM31.ZERO 0#usize (by simp)
  rw [hsum]; simp only [bind_ok]
  obtain ⟨repl, hrepl⟩ := qm31_sub_ok aspis_core.field.QM31.ZERO sum
  rw [hrepl]; simp only [bind_ok]
  have hupd : ∃ u, Slice.update values dependent repl = ok u := by
    unfold Slice.update
    simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega : dependent.val < values.val.length)]
  obtain ⟨u, hu⟩ := hupd
  rw [hu]; exact ⟨u, by simp only [bind_ok]⟩

#print axioms balanceM31Table_ok
#print axioms balanceTable_ok

end PTOP.R2L.Glue
