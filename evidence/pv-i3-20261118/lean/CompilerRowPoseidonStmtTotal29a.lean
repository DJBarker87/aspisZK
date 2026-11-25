import CompilerRowPoseidonStmtPerm29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-! Totality: the emitted statement-side permutation never fails.  Each straight-line function is shown to
return `ok` by rewriting every primitive (in-range indexing, update, reduction) to its `ok` form; no Poseidon
value is computed.  Loops use the decreasing-measure loop principle of the Aeneas library. -/

theorem spec_to_ok29 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ y, m = ok y ∧ p y := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp)

theorem idx_ex29 {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x := by
  unfold Array.index_usize
  have hl : a.val.length = n.val := a.property
  have e : a[i]? = some (a.val[i.val]'(by omega)) := by
    rw [Array.getElem?_Usize_eq]; exact List.getElem?_eq_getElem (by omega)
  rw [e]
  exact ⟨_, rfl⟩

theorem idx_ok29 {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i = ok (a[i.val]!) := by
  obtain ⟨x, hx⟩ := idx_ex29 a i h
  rw [hx, index_read _ _ _ hx]

theorem upd_ex29 {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    ∃ b, Array.update a i x = ok b := by
  unfold Array.update
  have hl : a.val.length = n.val := a.property
  have e : a[i]? = some (a.val[i.val]'(by omega)) := by
    rw [Array.getElem?_Usize_eq]; exact List.getElem?_eq_getElem (by omega)
  rw [e]
  exact ⟨_, rfl⟩

open Classical in
def updP29 {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) : Array α n :=
  if h : i.val < n.val then Classical.choose (upd_ex29 a i x h) else a

theorem upd_ok29 {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update a i x = ok (updP29 a i x) := by
  unfold updP29
  rw [dif_pos h]
  exact Classical.choose_spec (upd_ex29 a i x h)

theorem red_ex29 (x : U64) : ∃ y, aspis_core.field.M31.reduce_u62 x = ok y := by
  obtain ⟨y, he, _⟩ := reduce_u64_refines x
  exact ⟨y, by simp only [aspis_core.field.M31.reduce_u62, he, bind_ok]⟩

def redP29 (x : U64) : U32 := Classical.choose (red_ex29 x)

theorem red_ok29 (x : U64) : aspis_core.field.M31.reduce_u62 x = ok (redP29 x) :=
  Classical.choose_spec (red_ex29 x)

theorem mul_ex29 (a b : U32) : ∃ z, aspis_core.field.M31.mul a b = ok z := by
  simp only [aspis_core.field.M31.mul, lift, bind_ok]
  obtain ⟨y, he, _⟩ := reduce_u64_refines (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨y, by rw [he, bind_ok]⟩

theorem add_ex29 (a b : U32) : ∃ z, aspis_core.field.M31.add a b = ok z := by
  simp only [aspis_core.field.M31.add, lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem pow5_ex29 (x : U32) : ∃ z, aspis_statement.poseidon2.pow5 x = ok z := by
  unfold aspis_statement.poseidon2.pow5
  obtain ⟨a, ha⟩ := mul_ex29 x x
  rw [ha, bind_ok]
  obtain ⟨b, hb⟩ := mul_ex29 a a
  rw [hb, bind_ok]
  exact mul_ex29 b x

theorem mat4_ex29 (a b c d : U32) : ∃ m, aspis_statement.poseidon2.mat4_lazy_values a b c d = ok m := by
  simp only [aspis_statement.poseidon2.mat4_lazy_values, lift, bind_ok, red_ok29]
  exact ⟨_, rfl⟩

def mat4P29 (a b c d : U32) : Array U32 4#usize := Classical.choose (mat4_ex29 a b c d)

theorem mat4_ok29 (a b c d : U32) : aspis_statement.poseidon2.mat4_lazy_values a b c d = ok (mat4P29 a b c d) :=
  Classical.choose_spec (mat4_ex29 a b c d)

theorem ext_ex29 (state : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.external_linear_lazy state = ok res := by
  unfold aspis_statement.poseidon2.external_linear_lazy
  simp (disch := first | decide | simp) only [lift, bind_ok, idx_ok29, upd_ok29, red_ok29, mat4_ok29]
  exact ⟨_, rfl⟩

theorem int_ex29 (state : Array U32 16#usize) :
    ∃ res, aspis_statement.poseidon2.internal_linear_lazy state = ok res := by
  unfold aspis_statement.poseidon2.internal_linear_lazy
  simp (disch := first | decide | simp) only [lift, bind_ok, idx_ok29, upd_ok29, red_ok29]
  exact ⟨_, rfl⟩

#print axioms ext_ex29
#print axioms int_ex29
#print axioms pow5_ex29
end I2
