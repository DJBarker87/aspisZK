import I3EvaluationExact
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def limbWord (q : aspis_core.field.QM31) (l : Nat) : U32 :=
  match l with
  | 0 => q.c0.a
  | 1 => q.c0.b
  | 2 => q.c1.a
  | _ => q.c1.b

theorem wide_word (w : U32) : (core.convert.num.FromU64U32.from w).val=w.val := by
  change (UScalar.cast .U64 w).val=w.val
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hw := w.bv.isLt
  change w.val<2^32 at hw
  change w.val<2^64
  omega

theorem boundary_word_add (v : U64) (w : U32) (hs : v.val+w.val<2^64) :
    (U64.wrapping_add v (core.convert.num.FromU64U32.from w)).val=v.val+w.val := by
  rw [U64.wrapping_add_val_eq,wide_word,UScalar.size_def]
  exact Nat.mod_eq_of_lt hs

theorem boundary_word_initial (w : U32) :
    (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from w)).val=2*w.val := by
  rw [U64.wrapping_mul_val_eq,wide_word,UScalar.size_def]
  apply Nat.mod_eq_of_lt
  have hw := w.bv.isLt
  change w.val<2^32 at hw
  change 2*w.val<2^64
  omega

theorem boundary_limb_update (limbs out : Array U64 4#usize) (idx : Usize) (v : U64) (w : U32)
    (read : Array.index_usize limbs idx=ok v)
    (write : Array.update limbs idx (U64.wrapping_add v (core.convert.num.FromU64U32.from w))=ok out)
    (hi : idx.val<4) (safe : v.val+w.val<2^64) : ∀ l : Fin 4,
    out[l.val]!.val=if l.val=idx.val then limbs[l.val]!.val+w.val else limbs[l.val]!.val := by
  intro l
  by_cases he : l.val=idx.val
  · rw [ite_eq_left he,he,I2.update_read_written limbs out idx _
      (by simpa only [Array.length,Array.property,show (4#usize).val=4 from rfl] using hi) write,
      boundary_word_add v w safe,←I2.index_read limbs idx v read]
  · rw [ite_eq_right he,I2.update_read_frame limbs out idx _ l.val (Ne.symm he) write]

#print axioms wide_word
#print axioms boundary_word_add
#print axioms boundary_word_initial
#print axioms boundary_limb_update
end I3
