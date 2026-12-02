import AspisWithdrawPage20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Eighteen account keys, then two zero pads: the unique-account scan array of the relayer Pool. -/
def UniqueKeys20 (a : Fin 18 → solana_account_info.AccountInfo) (zero : solana_pubkey.Pubkey) :
    Array solana_pubkey.Pubkey 20#usize :=
  Array.make 20#usize ((List.ofFn fun i : Fin 18 => (a i).key) ++ [zero,zero]) (by simp)

theorem keys_index_ok20 (keys : Array solana_pubkey.Pubkey 20#usize) (i : Usize) (h : i.val < 20) :
    ∃ p, Array.index_usize keys i = .ok p := by
  have len : keys.val.length = 20 := by have := keys.property; simpa using this
  unfold Array.index_usize
  have hi : i.val < keys.val.length := by omega
  refine ⟨keys.val[i.val]'hi, ?_⟩
  simp [List.getElem?_eq_getElem hi]

/-- Completeness of the duplicate scan, for any key array whose scanned prefix has pairwise distinct
keys: the loop runs to its end and reports no repeat. Generic in the array and in the account count
(at most 20), so no row of the quadratic scan is unrolled. -/
theorem keys_repeat_loop_false20
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 20#usize) (count : Usize) (hc : count.val ≤ 20)
    (distinct : ∀ (i j : Usize) (p q : solana_pubkey.Pubkey), i.val < j.val → j.val < count.val →
      Array.index_usize keys i = .ok p → Array.index_usize keys j = .ok q → p ≠ q) :
    ∀ (m : Nat) (left right : Usize), (count.val - left.val) * 32 + (count.val + 1 - right.val) = m →
      left.val ≤ count.val → left.val + 1 ≤ right.val → right.val ≤ count.val + 1 →
      processor.keys_repeat_loop keys count false left right = .ok false := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro left right hm hl hr1 hr2
    unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
    have hs : 32 < Usize.size := by scalar_tac
    unfold processor.keys_repeat_loop
    rw [loop]
    dsimp only
    by_cases hlc : left < count
    · have hlcv : left.val < count.val := hlc
      by_cases hrc : right < count
      · have hrcv : right.val < count.val := hrc
        have hn : (Usize.wrapping_add right 1#usize).val = right.val + 1 := by
          rw [Usize.wrapping_add_val_eq]; simpa using Nat.mod_eq_of_lt (show right.val + 1 < Usize.size by omega)
        obtain ⟨p, hp⟩ := keys_index_ok20 keys left (by omega)
        obtain ⟨q, hq⟩ := keys_index_ok20 keys right (by omega)
        have hne : p ≠ q := distinct left right p q (by omega) hrcv hp hq
        have hcmp : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok false := by
          simp [eqRow, hne]
        have hbody : processor.keys_repeat_loop.body keys count false left right =
            .ok (ControlFlow.cont (false, left, Usize.wrapping_add right 1#usize)) := by
          simp [processor.keys_repeat_loop.body, hlc, hrc, hp, hq, hcmp, lift, bind_ok]
        rw [hbody]
        simp only [bind_ok]
        exact ih ((count.val - left.val) * 32 + (count.val + 1 - (right.val + 1))) (by omega)
          left (Usize.wrapping_add right 1#usize) (by rw [hn]) hl (by rw [hn]; omega) (by rw [hn]; omega)
      · have hn1 : (Usize.wrapping_add left 1#usize).val = left.val + 1 := by
          rw [Usize.wrapping_add_val_eq]; simpa using Nat.mod_eq_of_lt (show left.val + 1 < Usize.size by omega)
        have hn2 : (Usize.wrapping_add (Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
          rw [Usize.wrapping_add_val_eq, hn1]; simpa using Nat.mod_eq_of_lt (show left.val + 1 + 1 < Usize.size by omega)
        have hbody : processor.keys_repeat_loop.body keys count false left right =
            .ok (ControlFlow.cont (false, Usize.wrapping_add left 1#usize,
              Usize.wrapping_add (Usize.wrapping_add left 1#usize) 1#usize)) := by
          simp [processor.keys_repeat_loop.body, hlc, hrc, lift, bind_ok]
        rw [hbody]
        simp only [bind_ok]
        have hrcv : ¬ right.val < count.val := fun h => hrc h
        exact ih ((count.val - (left.val + 1)) * 32 + (count.val + 1 - (left.val + 2))) (by omega)
          (Usize.wrapping_add left 1#usize) (Usize.wrapping_add (Usize.wrapping_add left 1#usize) 1#usize)
          (by rw [hn1, hn2]) (by rw [hn1]; omega) (by rw [hn1, hn2]) (by rw [hn2]; omega)
    · have hbody : processor.keys_repeat_loop.body keys count false left right = .ok (ControlFlow.done false) := by
        simp [processor.keys_repeat_loop.body, hlc]
      rw [hbody]
      simp [bind_ok]

theorem unique_seventeen20 (a : Fin 18 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry18 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  have scan : processor.keys_repeat (UniqueKeys20 a zero) 18#usize = .ok false := by
    unfold processor.keys_repeat
    refine keys_repeat_loop_false20 eqRow (UniqueKeys20 a zero) 18#usize (by simp) ?_ _ 0#usize 1#usize rfl
      (by simp) (by simp) (by simp)
    intro i j p q hij hj hp hq
    have hi18 : i.val < 18 := by simp at hj; omega
    have hj18 : j.val < 18 := by simpa using hj
    have get : ∀ (k : Usize) (hk : k.val < 18) (r : solana_pubkey.Pubkey),
        Array.index_usize (UniqueKeys20 a zero) k = .ok r → r = (a ⟨k.val,hk⟩).key := by
      intro k hk r hr
      unfold Array.index_usize UniqueKeys20 at hr
      simp only [Array.make_val, Array.getElem?_Usize_eq] at hr
      have hk' : k.val < 18 := hk
      have e : ((List.ofFn fun i : Fin 18 => (a i).key) ++ [zero,zero])[k.val]? = some (a ⟨k.val,hk⟩).key := by
        rw [List.getElem?_append_left (by simpa using hk'), List.getElem?_ofFn]
        simp [hk']
      rw [e] at hr
      exact (Result.ok_injective hr).symm
    rw [get i hi18 p hp, get j hj18 q hq]
    intro same
    have := unique same
    simp [Fin.ext_iff] at this
    omega
  have count : Slice.len (Entry18 a) = 18#usize := by
    apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  unfold processor.require_unique_accounts
  rw [count]
  have eqA : UniqueKeys20 a zero = Array.make 20#usize [(a 0).key,(a 1).key,(a 2).key,(a 3).key,(a 4).key,(a 5).key,(a 6).key,(a 7).key,(a 8).key,(a 9).key,(a 10).key,(a 11).key,(a 12).key,(a 13).key,(a 14).key,(a 15).key,(a 16).key,(a 17).key,zero,zero] := by
    unfold UniqueKeys20; congr 1
  rw [eqA] at scan
  unfold processor.keys_repeat at scan
  simp [processor.keys_repeat,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry18,Slice.len,Slice.index_usize,ctor,scan]

#print axioms keys_repeat_loop_false20
#print axioms unique_seventeen20
end AspisRefine.BorrowFix20
end
