import compose5.Read
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open processor V2.Funds5P.InitState
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


def allKeys := Array.make 20#usize [keyAt s 0,keyAt s 1,keyAt s 2,keyAt s 3,keyAt s 4,keyAt s 5,keyAt s 6,keyAt s 7,keyAt s 8,keyAt s 9,keyAt s 10,keyAt s 11,keyAt s 12,keyAt s 13,keyAt s 14,keyAt s 15,keyAt s 16,keyAt s 17,keyAt s 18,pk s (Array.repeat 32#usize 0#u8)]
theorem indexed (i : Usize) (hi : i.val < 19) :
    Array.index_usize (allKeys s) i = .ok (keyAt s ⟨i.val,hi⟩) := by
  let j : Slot := ⟨i.val,hi⟩
  have lookup : ∀ n : Slot, (allKeys s).val[n.val]? = some (keyAt s n) := by
    intro n
    fin_cases n <;> rfl
  unfold Array.index_usize
  rw [show (allKeys s)[i]? = _ from lookup j]

theorem uniqueLoop (eq : PoolPubkeyEqRow) (fuel : Nat) (i j : Usize)
    (top : j.val ≤ 20) (less : i.val < j.val) (bound : i.val * 21 + j.val + fuel ≥ 420) :
    keys_repeat_loop (allKeys s) 19#usize false i j = .ok false := by
  have one : (1#usize).val = 1 := rfl
  induction fuel generalizing i j with
  | zero =>
    have i19 : ¬ (i < 19#usize) := by
      change ¬ (i.val < 19)
      omega
    unfold keys_repeat_loop
    rw [loop]
    unfold keys_repeat_loop.body
    simp [i19]
  | succ k ih =>
    unfold keys_repeat_loop
    rw [loop]
    unfold keys_repeat_loop.body
    by_cases hi : i < 19#usize
    · have li : i.val < 19 := hi
      by_cases hj : j < 19#usize
      · have lj : j.val < 19 := hj
        obtain ⟨b,r,hb⟩ := eq (keyAt s ⟨i.val,li⟩) (keyAt s ⟨j.val,lj⟩)
        have no : b = false := by
          cases b
          · rfl
          · have bad := congrArg Fin.val (injective s (hb.mp rfl))
            exact False.elim ((Nat.ne_of_lt less) bad)
        rw [no] at r
        have add := usize_wrapping_add_val j 1#usize (by scalar_tac)
        have next := ih i (Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega)
        unfold keys_repeat_loop keys_repeat_loop.body at next
        simp only [bind_ok,lift] at next
        simp only [Bool.false_eq_true,↓reduceIte,hi,hj,indexed s i li,indexed s j lj,
          bind_ok,r,lift]
        exact next
      · have lj : ¬ j.val < 19 := hj
        have add := usize_wrapping_add_val i 1#usize (by scalar_tac)
        have add2 := usize_wrapping_add_val (Usize.wrapping_add i 1#usize) 1#usize (by scalar_tac)
        have next := ih (Usize.wrapping_add i 1#usize)
          (Usize.wrapping_add (Usize.wrapping_add i 1#usize) 1#usize) (by omega) (by omega) (by omega)
        unfold keys_repeat_loop keys_repeat_loop.body at next
        simp only [bind_ok,lift] at next
        simp only [Bool.false_eq_true,↓reduceIte,hi,hj,bind_ok,lift]
        exact next
    · simp [hi]

theorem uniqueAccounts (eq : PoolPubkeyEqRow) :
    processor.require_unique_accounts (inputs s h) = .ok (.Ok ()) := by
  have get (i : Slot) (n : Usize) (e : n.val = i.val) :
      account_key_or_zero (inputs s h) n = .ok (keyAt s i) := by
    have lt : n < 19#usize := by change n.val < 19; rw [e]; exact i.isLt
    unfold account_key_or_zero
    rw [inputSize,ite_eq_left lt,position s h i n e,bind_ok]; rfl
  have last : account_key_or_zero (inputs s h) 19#usize = .ok (pk s (Array.repeat 32#usize 0#u8)) := by
    unfold account_key_or_zero
    rw [inputSize,ite_eq_right (by decide),mk s]
  have loopOk : keys_repeat (allKeys s) 19#usize = .ok false :=
    uniqueLoop s eq 420 0#usize 1#usize (by decide) (by decide) (by decide)
  unfold allKeys at loopOk
  unfold require_unique_accounts
  simp only [inputSize,UNIQUE_ACCOUNTS_MAX,show ¬ (19#usize > 20#usize) by decide,
    ↓reduceIte,bind_ok,get 0 0#usize rfl,
    get 1 1#usize rfl,
    get 2 2#usize rfl,
    get 3 3#usize rfl,
    get 4 4#usize rfl,
    get 5 5#usize rfl,
    get 6 6#usize rfl,
    get 7 7#usize rfl,
    get 8 8#usize rfl,
    get 9 9#usize rfl,
    get 10 10#usize rfl,
    get 11 11#usize rfl,
    get 12 12#usize rfl,
    get 13 13#usize rfl,
    get 14 14#usize rfl,
    get 15 15#usize rfl,
    get 16 16#usize rfl,
    get 17 17#usize rfl,
    get 18 18#usize rfl,last,loopOk,Bool.false_eq_true]

#print axioms uniqueAccounts
end V2.Compose.Step3.Capture
