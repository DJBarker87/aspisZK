import AspisRR158Roots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Every deterministic execution is a positive atom of the same lazy law. -/
theorem execution_atom (P : Program I A O) (tab : Table I A) (H : I → A)
    (agree : ∀ a v, tab a = some v → H a = v) :
    ∃ w : ℚ, ((eval H P).2,w) ∈ Round155.outputs P tab ∧
      w = (1 / (Fintype.card A : ℚ)) ^ firstReads tab (eval H P).1 := by
  induction P generalizing tab with
  | done o => exact ⟨1,List.mem_cons_self,by simp [eval,firstReads]⟩
  | ask a next ih =>
    cases ht : tab a with
    | some v =>
      have eq := agree a v ht
      obtain ⟨w,mem,weight⟩ := ih v tab agree
      refine ⟨w,?_,?_⟩
      · simpa only [eval,eq,Round155.outputs,ht] using mem
      · have unchanged : put tab a v = tab := by
          funext b
          by_cases same : b = a
          · subst b; simp [put,ht]
          · simp [put,same]
        simpa only [eval,eq,firstReads,ht,Option.some_ne_none,ite_false,zero_add,unchanged] using weight
    | none =>
      have ag : ∀ b v, put tab a (H a) b = some v → H b = v := by
        intro b v hit
        by_cases eq : b = a
        · subst b; simpa only [put,ite_true,Option.some.injEq] using hit
        · exact agree b v (by simpa only [put,if_neg eq] using hit)
      obtain ⟨w,mem,weight⟩ := ih (H a) (put tab a (H a)) ag
      refine ⟨w / (Fintype.card A : ℚ),?_,?_⟩
      · simp only [Round155.outputs,ht,List.mem_flatMap,List.mem_map,eval]
        exact ⟨H a,by simp,((eval H (next (H a))).2,w),mem,rfl⟩
      · simp only [eval,firstReads,ht,ite_true,weight]
        rw [pow_add,pow_one]
        ring

/-- One execution with score one gives a numerical lower bound, including
cached reads and every adaptive branch of the original query tree. -/
theorem atom_bound (P : Program I A O) (H : I → A) (E : O → Prop)
    (hit : E (eval H P).2) :
    (1 / (Fintype.card A : ℚ)) ^ firstReads emptyTable (eval H P).1 ≤
      lazyMean P emptyTable (fun r => if E r.2 then 1 else 0) := by
  obtain ⟨w,mem,weight⟩ := execution_atom P emptyTable H (by intro a v bad; cases bad)
  rw [← Round155.outputs_score P emptyTable (fun o : O => if E o then (1:ℚ) else 0)]
  have nonneg := Round155.outputs_nonnegative P emptyTable
  have bound : w * (if E (eval H P).2 then (1:ℚ) else 0) ≤
      ((Round155.outputs P emptyTable).map (fun ow => ow.2 * if E ow.1 then (1:ℚ) else 0)).sum := by
    apply List.single_le_sum
    · intro q hq
      obtain ⟨ow,hm,rfl⟩ := List.mem_map.mp hq
      exact mul_nonneg (nonneg ow hm) (by split <;> norm_num)
    · exact List.mem_map.mpr ⟨_,mem,rfl⟩
  simpa only [if_pos hit,mul_one,weight] using bound

theorem atom_positive (P : Program I A O) (H : I → A) (E : O → Prop)
    (hit : E (eval H P).2) :
    0 < lazyMean P emptyTable (fun r => if E r.2 then (1:ℚ) else 0) := by
  apply lt_of_lt_of_le _ (atom_bound P H E hit)
  exact pow_pos (div_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)) _

#print axioms execution_atom
#print axioms atom_bound
#print axioms atom_positive
end AspisRR.Round158
end
