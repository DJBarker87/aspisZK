import R0P.Semantics

/-! Forward path-row assignment from actual Boolean directions and digest
sequences. The sibling side remains explicit input; no node hash is reduced.
This proves the local path family only, before copy-link composition. -/
set_option autoImplicit false
namespace AspisRefine.HonestPathTrace
open R0P
variable {K : Type} [Field K]

/-- Inverse of the existing level-to-row layout, defined on all rows. -/
def level (b : Fin 1024) : Fin 24 :=
  ⟨((b.val/16 - 57)*4 + b.val%16/4)%24, Nat.mod_lt _ (by omega)⟩

def fill (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Trace K := fun c b =>
  if 57 ≤ b.val/16 ∧ b.val/16 < 63 then
    if b.val%4 = 1 then
      if c.val = 0 then (if (path (level b)).1 then 1 else 0)
      else if hc : c.val ≤ 8 then cur (level b) ⟨c.val-1, by omega⟩ else A c b
    else if b.val%4 = 2 then
      if hc : c.val < 16 then
        if hl : c.val < 8 then
          if (path (level b)).1 then (path (level b)).2 ⟨c.val, by omega⟩
          else cur (level b) ⟨c.val, by omega⟩
        else if (path (level b)).1 then cur (level b) ⟨c.val-8, by omega⟩
          else (path (level b)).2 ⟨c.val-8, by omega⟩
      else A c b
    else A c b
  else A c b

theorem level_succ (b : Fin 1024) (hb : PathRow b) : level (succRow b) = level b := by
  apply Fin.ext
  unfold PathRow at hb
  have hlt : b.val+1 < 1024 := by omega
  have hd : (b.val+1)/16 = b.val/16 := by omega
  have hm : (b.val+1)%16/4 = b.val%16/4 := by omega
  simp only [level, succRow, Nat.mod_eq_of_lt hlt, hd, hm]

theorem path_holds (pub : Public K) (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (fill A cur path) := by
  rw [path_holds_iff]
  intro b hb
  have hb' := hb
  unfold PathRow at hb'
  have hmod : b.val%4 = 1 := by omega
  have hlt : b.val+1 < 1024 := by omega
  have hd : (b.val+1)/16 = b.val/16 := by omega
  have hm : (b.val+1)%4 = 2 := by omega
  have hl := level_succ b hb
  have hsupport : 57 ≤ b.val/16 ∧ b.val/16 < 63 := ⟨hb'.1, hb'.2.1⟩
  have hs : 57 ≤ (succRow b).val/16 ∧ (succRow b).val/16 < 63 := by
    simpa only [succRow, Nat.mod_eq_of_lt hlt, hd] using hsupport
  have hsm : (succRow b).val%4 = 2 := by
    simpa only [succRow, Nat.mod_eq_of_lt hlt] using hm
  have hsnot : (succRow b).val%4 ≠ 1 := by omega
  cases hp : (path (level b)).1 <;>
    simp only [fill, if_pos hsupport, if_pos hmod, Fin.val_zero, if_pos rfl,
      hp, Bool.false_eq_true, if_false, if_true, sub_self, mul_zero,
      zero_mul, true_and, one_mul, sub_zero, zero_sub,
      hs, hsm, hsnot, hl]
  all_goals
    constructor <;> intro i
    all_goals
      have hi := i.isLt
      simp [fill, hsupport, hmod, hs, hsm, hsnot, hl, hp,
        Fin.val_castAdd, Fin.val_castLE, Fin.val_natAdd, Fin.val_addNat,
        show i.val+1 ≠ 0 by omega, show i.val+1 ≤ 8 by omega,
        show i.val+8 < 16 by omega, show ¬ i.val+8 < 8 by omega,
        show i.val < 16 by omega]

theorem preserves_values (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024)
    (hb : 1008 ≤ b.val) : fill A cur path c b = A c b := by
  have h : ¬ (57 ≤ b.val/16 ∧ b.val/16 < 63) := by omega
  simp only [fill, if_neg h]

#print axioms level_succ
#print axioms path_holds
#print axioms preserves_values
end AspisRefine.HonestPathTrace
