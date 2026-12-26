import OpeningScan
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

open scoped Classical
def scanned (x : Bytes) :=
  wordsOK (slice x 8040 2080) 2080 ∧ wordsOK (slice x 10152 2800) 2800 ∧
    openSuffix (slice x 12952 19488) 0

theorem canonical_scan (b : Slice U8) (bound : 32440 ≤ b.val.length) :
    canonical_scan_f5 b = Result.ok (if scanned (bytes b.val) then .Ok () else .Err .Parse) := by
  obtain ⟨s,es,ls,hs⟩ := region b 8040#usize 10120#usize 2080 (by simp) (by simp; omega)
  obtain ⟨t,et,lt,ht⟩ := region b 10152#usize 12952#usize 2800 (by simp) (by simp; omega)
  obtain ⟨o,eo,lo,ho⟩ := region b 12952#usize 32440#usize 19488 (by simp) bound
  have rest := opening_scan o lo 0#usize (by decide)
  unfold openRange at rest
  simp only [canonical_scan_f5,ood_start,folded_start,round1_start,openings_start,nodes_start,
    QUERIES,es,et,eo,bind_ok,scan_canonical s _ ls (by decide),scan_canonical t _ lt (by decide),
    decide_eq_true_eq,rest,hs,ht,ho,UScalar.ofNatCore_val_eq]
  by_cases a : wordsOK (slice (bytes b.val) 8040 2080) 2080
  · rw [ite_eq_left a]
    by_cases c : wordsOK (slice (bytes b.val) 10152 2800) 2800
    · rw [ite_eq_left c]
      by_cases d : openSuffix (slice (bytes b.val) 12952 19488) 0
      · rw [ite_eq_left d,ite_eq_left (show scanned (bytes b.val) from ⟨a,c,d⟩)]
      · rw [ite_eq_right d,ite_eq_right (show ¬scanned (bytes b.val) from fun e => d e.2.2)]
    · rw [ite_eq_right c,ite_eq_right (show ¬scanned (bytes b.val) from fun e => c e.2.1)]
  · rw [ite_eq_right a,ite_eq_right (show ¬scanned (bytes b.val) from fun e => a e.1)]

theorem opening_words (x : Bytes) (h : scanned x) (j : ℕ) (hj : j < 21) :
    wordsOK (slice x (12952+928*j) 672) 672 ∧
    wordsOK (slice x (12952+928*j+736) 160) 160 := by
  have e := h.2.2 j (Nat.zero_le _) hj
  simpa only [openWords,slice,List.drop_take,List.drop_drop,List.take_take,
    min_eq_left (show 672 ≤ 19488-928*j by omega),
    min_eq_left (show 160 ≤ 19488-(928*j+736) by omega),Nat.add_assoc] using e

#print axioms canonical_scan
#print axioms opening_words
end
end V2.Refine
