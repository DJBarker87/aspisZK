import AspisPreparedMulRefine
import AspisSemanticFrontierBytes
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

theorem usize_sub_no_wrap (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hx : x.val < (UScalar.size UScalarTy.Usize) := x.hSize
  have hy : y.val < (UScalar.size UScalarTy.Usize) := y.hSize
  have he : x.val + ((UScalar.size UScalarTy.Usize) - y.val) = x.val - y.val + (UScalar.size UScalarTy.Usize) := by omega
  rw [he, Nat.add_mod]
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega : x.val-y.val < (UScalar.size UScalarTy.Usize))]

/-- The common source recurrence of the semantic, Poseidon and mask Horner loops.
The fixed-size source-loop identities below expose no arithmetic implementation. -/
def hornerLoop {n : Usize} (a : Array aspis_core.field.QM31 n)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    Result aspis_core.field.QM31 :=
  loop (fun (c, i) => do
    if i > 0#usize then
      let j ← lift (Usize.wrapping_sub i 1#usize)
      let q ← aspis_core.field.PreparedQm31Multiplier.mul p c
      let x ← Array.index_usize a j
      let c' ← aspis_core.field.QM31.add q x
      Result.ok (ControlFlow.cont (c', j))
    else Result.ok (ControlFlow.done c)) (c, i)

/-- Preparation and all bounded Horner evaluations, with the arithmetic
multiplier invariant established in this proof rather than assumed. -/
theorem prepared_horner_refines (theta : aspis_core.field.QM31) (ht : CanonQM31 theta) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new theta = .ok p ∧
      ∀ (n : Usize) (a : Array aspis_core.field.QM31 n)
        (c : aspis_core.field.QM31) (i : Usize),
        (∀ x ∈ a.val, CanonQM31 x) → CanonQM31 c → i.val ≤ n.val →
        ∃ z, hornerLoop a p c i = .ok z ∧ CanonQM31 z ∧
          absQM31 z = (a.val.take i.val).foldr
            (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c) := by
  obtain ⟨p, hp, hmul⟩ := prepared_qm31_multiplier_refines theta ht
  refine ⟨p, hp, ?_⟩
  intro n a c i ha hc hi
  have run : ∀ k (i : Usize) (c : aspis_core.field.QM31),
      i.val = k → CanonQM31 c → i.val ≤ n.val →
      ∃ z, hornerLoop a p c i = .ok z ∧ CanonQM31 z ∧
        absQM31 z = (a.val.take i.val).foldr
          (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c) := by
    intro k
    induction k with
    | zero =>
      intro i c hi hc hb
      refine ⟨c, ?_, hc, by simp [hi]⟩
      unfold hornerLoop
      rw [loop.eq_1]
      simp [hi, UScalar.lt_equiv, Aeneas.Std.uncurry]
    | succ k ih =>
      intro i c hik hc hb
      let j := Usize.wrapping_sub i 1#usize
      have hj : j.val = k := by
        dsimp only [j]
        rw [usize_sub_no_wrap i 1#usize (by scalar_tac)]
        scalar_tac
      have hja : j.val < a.val.length := by have := a.property; omega
      let x := a.val[j.val]'hja
      have hx : CanonQM31 x := ha x (List.getElem_mem hja)
      obtain ⟨q, hq, cq, eq⟩ := hmul c hc
      obtain ⟨c', hc', cc', ec'⟩ := qm31_add_refines q x cq hx
      obtain ⟨z, hz, cz, ez⟩ := ih j c' hj cc' (by omega)
      refine ⟨z, ?_, cz, ?_⟩
      · have hbody : (do
            if i > 0#usize then
              let j ← lift (Usize.wrapping_sub i 1#usize)
              let q ← aspis_core.field.PreparedQm31Multiplier.mul p c
              let x ← Array.index_usize a j
              let c' ← aspis_core.field.QM31.add q x
              Result.ok (ControlFlow.cont (c', j))
            else Result.ok (ControlFlow.done c)) = Result.ok (ControlFlow.cont (c', j)) := by
          have hgt : i > 0#usize := by scalar_tac
          have hidx : Array.index_usize a j = Result.ok x := by
            simp only [Array.index_usize, Array.getElem?_Usize_eq,
              List.getElem?_eq_getElem hja]
            rfl
          simp only [hgt, ↓reduceIte, Aeneas.Std.lift, bind_ok, bind_tc_ok]
          change (do
            let q ← aspis_core.field.PreparedQm31Multiplier.mul p c
            let x ← Array.index_usize a j
            let c' ← aspis_core.field.QM31.add q x
            Result.ok (ControlFlow.cont (c', j))) = _
          simp only [hq, bind_ok, bind_tc_ok, hidx, hc']

        unfold hornerLoop
        rw [loop.eq_1]
        simp only [Aeneas.Std.uncurry, hbody, bind_ok, bind_tc_ok]
        exact hz
      · rw [ez, ec', eq]
        have ht : a.val.take i.val = a.val.take j.val ++ [x] := by
          have he : i.val = j.val + 1 := by omega
          rw [he, List.take_succ_eq_append_getElem hja]
        rw [ht, List.foldr_append]
        rfl
  exact run i.val i c rfl hc hi

/-- Exact complementary index-domain behavior after legitimate preparation.
The first out-of-range coefficient read aborts; coefficient contents are unused. -/
theorem prepared_horner_outside (theta c : aspis_core.field.QM31)
    (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (n : Usize) (a : Array aspis_core.field.QM31 n) (i : Usize) (hi : n.val < i.val) :
    (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
        hornerLoop a p c i) = Result.fail .arrayOutOfBounds := by
  obtain ⟨p, hp, hm⟩ := prepared_qm31_multiplier_refines theta ht
  obtain ⟨q, hq, cq, eq⟩ := hm c hc
  let j := Usize.wrapping_sub i 1#usize
  have hj : j.val = i.val - 1 := by
    dsimp only [j]
    rw [usize_sub_no_wrap i 1#usize (by scalar_tac)]
    scalar_tac
  have ha : a.val.length ≤ j.val := by have := a.property; omega
  have hidx : Array.index_usize a j = Result.fail .arrayOutOfBounds := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_none ha]
  simp only [j] at hidx
  have hgt : i > 0#usize := by scalar_tac
  simp only [hp, bind_ok, bind_tc_ok]
  unfold hornerLoop
  rw [loop.eq_1]
  simp only [Aeneas.Std.uncurry, hgt, ↓reduceIte,
    Aeneas.Std.lift, hq, hidx, bind_ok, bind_tc_ok, bind_fail]

#print axioms prepared_horner_outside
#print axioms usize_sub_no_wrap
#print axioms prepared_horner_refines
end AspisRefine.Semantic
