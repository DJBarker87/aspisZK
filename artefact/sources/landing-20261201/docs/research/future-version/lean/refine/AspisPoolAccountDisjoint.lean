import AspisPoolUniqueKeys
import Mathlib.Tactic.IntervalCases

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

 theorem account_index_bound (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (a : solana_account_info.AccountInfo)
    (h : Slice.index_usize accounts i = .ok a) : i.val < accounts.val.length := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i he
    have hn := List.getElem?_eq_some_iff.mp he
    exact hn.1

private theorem key_or_zero_read (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (a : solana_account_info.AccountInfo) (key : solana_pubkey.Pubkey)
    (h : processor.account_key_or_zero accounts i = .ok key)
    (ha : Slice.index_usize accounts i = .ok a) : key = a.key := by
  have hb := account_index_bound accounts i a ha
  unfold processor.account_key_or_zero at h
  have ht : i < Slice.len accounts := by simpa using hb
  rw [ite_eq_left ht,ha,bind_ok] at h
  exact (Result.ok_injective h).symm

/-- Source duplicate-key validation, including its 20-account bound, implies
key disjointness at all distinct readable positions. -/
theorem unique_accounts_disjoint
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (h : processor.require_unique_accounts accounts = .ok (.Ok ())) :
    ∀ (i j : Usize) (a b : solana_account_info.AccountInfo), i ≠ j →
      Slice.index_usize accounts i = .ok a → Slice.index_usize accounts j = .ok b →
      a.key ≠ b.key := by
  unfold processor.require_unique_accounts at h
  source_head h
  split at h
  · simp at h
  · rename_i bound
    have hc : (Slice.len accounts).val ≤ 20 := by
      simpa [processor.UNIQUE_ACCOUNTS_MAX] using bound
    obtain ⟨k0,hk0,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k1,hk1,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k2,hk2,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k3,hk3,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k4,hk4,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k5,hk5,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k6,hk6,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k7,hk7,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k8,hk8,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k9,hk9,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k10,hk10,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k11,hk11,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k12,hk12,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k13,hk13,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k14,hk14,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k15,hk15,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k16,hk16,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k17,hk17,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k18,hk18,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨k19,hk19,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨repeated,hscan,h⟩ := bind_ok_inv _ _ _ h
    cases repeated with
    | true => simp at h
    | false =>
      let keys := Array.make 20#usize [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19]
      have hlookup : ∀ i a, Slice.index_usize accounts i = .ok a →
          Array.index_usize keys i = .ok a.key := by
        intro i a hi
        have hb := account_index_bound accounts i a hi
        have hn : i.val < 20 := by
          simp only [Slice.len,Usize.ofNatCore_val_eq] at hc
          omega
        interval_cases he : i.val
        · have hei : i = 0#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 0#usize a k0 hk0 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 1#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 1#usize a k1 hk1 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 2#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 2#usize a k2 hk2 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 3#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 3#usize a k3 hk3 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 4#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 4#usize a k4 hk4 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 5#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 5#usize a k5 hk5 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 6#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 6#usize a k6 hk6 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 7#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 7#usize a k7 hk7 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 8#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 8#usize a k8 hk8 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 9#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 9#usize a k9 hk9 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 10#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 10#usize a k10 hk10 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 11#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 11#usize a k11 hk11 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 12#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 12#usize a k12 hk12 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 13#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 13#usize a k13 hk13 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 14#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 14#usize a k14 hk14 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 15#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 15#usize a k15 hk15 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 16#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 16#usize a k16 hk16 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 17#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 17#usize a k17 hk17 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 18#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 18#usize a k18 hk18 hi
          simp [keys,Array.index_usize,Array.make,hk]
        · have hei : i = 19#usize := UScalar.eq_of_val_eq (by simpa using he)
          subst i
          have hk := key_or_zero_read accounts 19#usize a k19 hk19 hi
          simp [keys,Array.index_usize,Array.make,hk]
      have distinct := keys_repeat_false eqContract keys (Slice.len accounts) hc hscan
      intro i j a b hij ha hb
      have hi := account_index_bound accounts i a ha
      have hj := account_index_bound accounts j b hb
      by_cases lt : i.val < j.val
      · exact distinct i j lt (by simpa using hj) a.key b.key
          (hlookup i a ha) (hlookup j b hb)
      · have lt' : j.val < i.val := by
          have ne : i.val ≠ j.val := fun he => hij (UScalar.eq_of_val_eq he)
          omega
        exact Ne.symm (distinct j i lt' (by simpa using hi) b.key a.key
          (hlookup j b hb) (hlookup i a ha))

#print axioms account_index_bound
#print axioms unique_accounts_disjoint
end AspisRefine.Pool
