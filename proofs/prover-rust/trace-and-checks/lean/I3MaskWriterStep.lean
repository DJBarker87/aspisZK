import I3MaskTables
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def writerStage {F : Type*} (initial values : Nat → F) (exponent : Nat → Nat) : Nat → Nat → F
  | 0,j => initial j
  | k+1,j => if j=exponent k then values k else writerStage initial values exponent k j

def maskWriterBody {n : Usize} (values : Array aspis_core.field.QM31 n)
    (exponents : Array U8 n) (iter : core.ops.range.Range Usize)
    (coefficients : Array aspis_core.field.QM31 27#usize) := do
  let (o,iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coefficients)
  | some column =>
    let q ← Array.index_usize values column
    let i ← lift (column &&& 3#usize)
    let q1 ← aspis_core.state_only_hiding.mul_tower_basis q i
    let i1 ← Array.index_usize exponents column
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let a ← Array.update coefficients i2 q1
    ok (cont (iter1,a))

theorem writer_body_some {n : Usize} (values : Array aspis_core.field.QM31 n)
    (exponents : Array U8 n) (iter iter1 : core.ops.range.Range Usize)
    (coefficients out : Array aspis_core.field.QM31 27#usize) (column : Usize)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (some column,iter1))
    (cv : ∀ y ∈ values.val, CanonQM31 y) (cc : ∀ y ∈ coefficients.val, CanonQM31 y)
    (success : maskWriterBody values exponents iter coefficients=ok (.cont (iter1,out))) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j, j<27 →
      absQM31 out[j]! = if j=(exponents[column.val]!).val
      then absQM31 values[column.val]!*towerBasis (column.val%4)
      else absQM31 coefficients[j]! := by
  unfold maskWriterBody at success
  simp only [hn,Bind.bind,bind_ok,lift] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨e,he,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have cq := I1.array_index_preserves CanonQM31 values cv column q hq
  obtain ⟨cq1,eq1⟩ := returned_total (tower_basis_refines q (column &&& 3#usize) cq
    (by rw [coordinate_mod]; omega)) hq1
  have eq : q=values[column.val]! := I2.index_read values column q hq
  have ee : e=exponents[column.val]! := I2.index_read exponents column e he
  let idx := core.convert.num.FromUsizeU8.from e
  have hi : idx.val=e.val := by
    change (UScalar.cast .Usize e).val=e.val
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have eb := e.bv.isLt
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    change e.val<2^System.Platform.numBits
    change e.val<256 at eb
    omega
  refine ⟨array_update_predicate CanonQM31 coefficients out idx q1 cc cq1 hb,?_⟩
  intro j hj
  by_cases hjidx : j=idx.val
  · rw [if_pos (by simpa only [hi,ee] using hjidx),hjidx]
    rw [I2.update_read_written coefficients out idx q1 (by
      simpa only [Array.length,Array.property,show (27#usize).val=27 from rfl] using (show idx.val<27 by omega)) hb]
    rw [eq1,eq,coordinate_mod]
  · rw [if_neg (by simpa only [hi,ee] using hjidx),I2.update_read_frame coefficients out idx q1 j
      (Ne.symm hjidx) hb]

#print axioms writer_body_some
end I3
