import AspisFinalEqualityOuter
import AspisFinalEqualityDigits

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Complete emitted equality_tables: the 64-entry table and all three digit
tables, in bit-zero-first model order. Canonicality is preserved. -/
theorem final_equality_tables_refines (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) :
    ∃ (eq : FinalEqTable) (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize),
      equality_tables r = Result.ok (eq,digits) ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val) ∧
        absQM31 (finalEqAt eq k.val) =
          eqw (RingHom.id QM31Exact) (r.val.map absQM31) k.val) ∧
      ∀ (d : Fin 3) (k : Fin 4),
        CanonQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) ∧
        absQM31 ((digits.val[d.val]'(by simp)).val[k.val]'(by simp)) =
          eqw (RingHom.id QM31Exact)
            [absQM31 (finalChallengeAt r (2*d.val)),
             absQM31 (finalChallengeAt r (2*d.val+1))] k.val := by
  obtain ⟨eq,he,ce,ee⟩ := final_equality_outer r cr
  obtain ⟨digits,hd,ed⟩ := final_equality_digits r cr
  refine ⟨eq,digits,?_,fun k => ⟨ce k,ee k⟩,ed⟩
  have joined := congrArg (fun (x : Result FinalEqTable) => do
    let eq ← x
    let digits ← core.array.from_fn 3#usize
      equality_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQM314 r
    Result.ok (eq,digits)) he
  simpa only [equality_tables,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,bind_tc_ok,hd] using joined

/-- Map the table's field value to the extension field used by final sumcheck. -/
theorem final_eqw_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (rs : List K) (j : Nat) :
    e (eqw (RingHom.id K) rs j) = eqw e rs j := by
  induction rs generalizing j with
  | nil => simp [eqw]
  | cons r rs ih =>
    simp only [eqw,map_mul,ih,RingHom.id_apply]
    split_ifs <;> simp

#print axioms final_equality_tables_refines
#print axioms final_eqw_map
end AspisRefine
