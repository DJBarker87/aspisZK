import AspisFirstScanned

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Complementary raw word domain: a short suffix aborts, including addresses
outside the array before any wrapping addition is executed. -/
theorem first_scanned_word_oob (q : Array U8 608#usize) (n : Usize)
    (hn : 608 ≤ n.val+3) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call
      q n = Result.fail .arrayOutOfBounds := by
  have lr : q.val.length = 608 := by simp
  by_cases h : n.val < 608
  · have ha (k : Usize) (hk : k.val ≤ 3) :
        (Usize.wrapping_add n k).val = n.val+k.val := by
      apply geometry_small_add
      omega
    simp (disch := omega) [aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call,
      Array.index_usize,Aeneas.Std.lift,ha 1#usize (by decide),
      ha 2#usize (by decide),ha 3#usize (by decide),lr]
    cases q.val[n.val+1]? <;> cases q.val[n.val+2]? <;> simp only [bind_fail,bind_ok]
  · simp (disch := omega) [aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call,
      Array.index_usize,lr]

theorem first_scanned_word_cases (q : Array U8 608#usize) (n : Usize) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k.closure.Insts.CoreOpsFunctionFnTupleUsizeM31.call q n =
      if n.val+3 < 608 then Result.ok (firstRawWord q n.val) else Result.fail .arrayOutOfBounds := by
  by_cases h : n.val+3 < 608
  · simp only [h,ite_true,first_scanned_word q n h]
  · simp only [h,ite_false,first_scanned_word_oob q n (by omega)]

/-- The complementary four-limb domain is exactly an abort. -/
theorem first_scanned_k_oob (q : Array U8 608#usize) (n : Usize)
    (hn : 608 ≤ n.val+15) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q n = Result.fail .arrayOutOfBounds := by
  by_cases h0 : n.val+3 < 608
  · have ha (k : Usize) (hk : k.val ≤ 12) :
        (Usize.wrapping_add n k).val = n.val+k.val := by
      apply geometry_small_add
      omega
    have h4 := ha 4#usize (by decide)
    have h8 := ha 8#usize (by decide)
    have h12 := ha 12#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at h4 h8 h12
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k
    simp only [bind_lift,first_scanned_word q n h0,bind_ok,
      first_scanned_word_cases,h4,h8,h12]
    split_ifs <;> simp_all only [bind_ok,bind_fail] <;> omega
  · simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k,
      first_scanned_word_oob q n (by omega),bind_fail]

/-- Whole emitted address domain, with no canonicality or platform axiom. -/
theorem first_scanned_k_cases (q : Array U8 608#usize) (n : Usize) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q n =
      if n.val+15 < 608 then Result.ok (firstRawK q n.val) else Result.fail .arrayOutOfBounds := by
  by_cases h : n.val+15 < 608
  · simp only [h,ite_true,first_scanned_k q n h]
  · simp only [h,ite_false,first_scanned_k_oob q n (by omega)]

/-- A checked decoder that accepted these very bytes determines the raw
reader's canonical result. Caller obligation: connect its actual scan view
to firstRawBytes, and prove the address belongs to the opening layout. -/
theorem first_scanned_same_bytes (q : Array U8 608#usize) (n : Usize)
    (hn : n.val+15 < 608) (x : aspis_core.field.QM31)
    (scan : aspis_core.field.QM31.from_le_bytes (firstRawBytes q n.val) = Result.ok (some x)) :
    CanonQM31 x ∧ aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q n = Result.ok x := by
  classical
  have he := Result.ok_injective (scan.symm.trans (first_scanned_decoder q n.val))
  by_cases hc : CanonQM31 (firstRawK q n.val)
  · have hx : x = firstRawK q n.val := by simpa only [firstCheckedK,hc,ite_true,Option.some.injEq] using he
    subst x
    exact ⟨hc,first_scanned_k q n hn⟩
  · simp only [firstCheckedK,hc,ite_false] at he
    cases he

#print axioms first_scanned_word_oob
#print axioms first_scanned_word_cases
#print axioms first_scanned_k_oob
#print axioms first_scanned_k_cases
#print axioms first_scanned_same_bytes
end AspisRefine
