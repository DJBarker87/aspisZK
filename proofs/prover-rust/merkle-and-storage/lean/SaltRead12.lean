import SpongeBank12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem note_c2r_read12 (platform : I1.PlatformWord64) value asset salt out
    (h : note_c2r value asset salt = ok out) :
    ∀ k, k < 8 → out[k]! = if k = 0 then value else if k = 1 then asset else salt[k-2]! := by
  unfold note_c2r at h
  apply from_fn_indexed 8#usize note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = if j=0 then value else if j=1 then asset else salt[j-2]!)
    (fun c => c = (value,asset,salt)) (value,asset,salt) out rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
    note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
  by_cases zero : i.val = 0
  · have ei : i = 0#usize := UScalar.eq_of_val_eq zero
    simp only [ei,↓reduceIte] at hh
    cases Result.ok_injective hh
    simp [zero]
  · by_cases one : i.val = 1
    · have ei : i = 1#usize := UScalar.eq_of_val_eq one
      simp only [ei,show ¬1#usize=0#usize from (by decide),↓reduceIte] at hh
      cases Result.ok_injective hh
      simp [one]
    · have e0 : i ≠ 0#usize := by intro h; have v := congrArg UScalar.val h; exact zero v
      have e1 : i ≠ 1#usize := by intro h; have v := congrArg UScalar.val h; exact one v
      simp only [e0,e1,↓reduceIte,lift,bind_ok] at hh
      obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      have sub : (i.wrapping_sub 2#usize).val = i.val-2 := by
        exact wrap_sub_small platform i 2#usize (by change 2 ≤ i.val; omega)
      exact ⟨by simpa only [zero,one,↓reduceIte,sub] using index_read _ _ _ ha,rfl⟩

theorem note_c3r_read12 salt out (h : note_c3r salt = ok out) :
    ∀ k, k < 8 → out[k]! = if k = 0 then salt[6]! else if k = 1 then salt[7]! else 0#u32 := by
  unfold note_c3r at h
  apply from_fn_indexed 8#usize note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = if j=0 then salt[6]! else if j=1 then salt[7]! else 0#u32)
    (fun c => c = salt) salt out rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
    note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
  by_cases zero : i = 0#usize
  · simp only [zero,↓reduceIte] at hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    exact ⟨by simpa only [zero,show (0#usize).val=0 from rfl,show (6#usize).val=6 from rfl,↓reduceIte] using index_read _ _ _ ha,rfl⟩
  · by_cases one : i = 1#usize
    · simp only [one,show ¬1#usize=0#usize from (by decide),↓reduceIte] at hh
      obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      exact ⟨by simpa only [one,show (1#usize).val=1 from rfl,show (7#usize).val=7 from rfl,show ¬(1:Nat)=0 from (by decide),↓reduceIte] using index_read _ _ _ ha,rfl⟩
    · simp only [zero,one,↓reduceIte] at hh
      cases Result.ok_injective hh
      have z : i.val ≠ 0 := by intro e; exact zero (UScalar.eq_of_val_eq e)
      have o : i.val ≠ 1 := by intro e; exact one (UScalar.eq_of_val_eq e)
      simp [z,o]

#print axioms note_c2r_read12
#print axioms note_c3r_read12
end I2
