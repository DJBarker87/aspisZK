import TreeParent
import ContinuedRemaining
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem value_limit_eq : aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
  unfold aspis_statement.spend.VALUE_LIMIT
  rfl

theorem value_below_limit (x : U32) (h : ¬ x ≥ 1073741824#u32) : CanonM x := by
  have hx : ¬ 1073741824 ≤ x.val := by simpa [UScalar.le_equiv] using h
  unfold CanonM
  omega

theorem common_input_value_return pool domain seq anchor nf asset input ctx
    (h : pair_trace.validate_common pool domain seq anchor nf asset input ctx = ok (.Ok ())) :
    CanonM input.value := by
  unfold pair_trace.validate_common at h
  simp only [bind_tc_eq, lift, bind_ok, value_limit_eq] at h
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b2, _, h⟩ := bind_returns _ _ _ h
  cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b3, _, h⟩ := bind_returns _ _ _ h
  cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b4, _, h⟩ := bind_returns _ _ _ h
  cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b5, _, h⟩ := bind_returns _ _ _ h
  cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b6, _, h⟩ := bind_returns _ _ _ h
  cases b6 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨it, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨⟨b7, unit⟩, _, h⟩ := bind_returns _ _ _ h
  change (if b7 then _ else _) =
    (ok (core.result.Result.Ok ()) : Result (core.result.Result Unit pair_trace.PoolV1PairTraceErrorV1)) at h
  cases b7 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  apply value_below_limit
  assumption

#print axioms common_input_value_return
end I1
