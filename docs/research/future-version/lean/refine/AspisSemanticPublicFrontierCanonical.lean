import AspisSemanticPublicCanonical
import AspisSemanticFrontierBytes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] r0.Public.public_bytes.fields
/-- Each of the twenty source frontier calls checks its complete eight-cell digest. -/
theorem public_frontier_canonical (out out' : alloc.vec.Vec U8) (f : FrontierArray)
    (h : r0.Public.public_bytes.frontier out f=.ok (.Ok (),out')) :
    ∀ j, ∀ x ∈ (arrayAt f j).val, CanonM31 x := by
  unfold r0.Public.public_bytes.frontier at h
  rw [array_index_at f 0#usize (by scalar_tac)] at h
  simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
  obtain ⟨⟨r0,o0⟩,hf0,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err e =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok u =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
    rw [array_index_at f 1#usize (by scalar_tac)] at h
    simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
    obtain ⟨⟨r1,o1⟩,hf1,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok u =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
      rw [array_index_at f 2#usize (by scalar_tac)] at h
      simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
      obtain ⟨⟨r2,o2⟩,hf2,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r2 with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
      | Ok u =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
        rw [array_index_at f 3#usize (by scalar_tac)] at h
        simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
        obtain ⟨⟨r3,o3⟩,hf3,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r3 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
        | Ok u =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
          rw [array_index_at f 4#usize (by scalar_tac)] at h
          simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
          obtain ⟨⟨r4,o4⟩,hf4,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r4 with
          | Err e =>
            simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
          | Ok u =>
            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
            rw [array_index_at f 5#usize (by scalar_tac)] at h
            simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
            obtain ⟨⟨r5,o5⟩,hf5,h⟩ := Relation.bind_ok_inv _ _ _ h
            cases r5 with
            | Err e =>
              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
            | Ok u =>
              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
              rw [array_index_at f 6#usize (by scalar_tac)] at h
              simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
              obtain ⟨⟨r6,o6⟩,hf6,h⟩ := Relation.bind_ok_inv _ _ _ h
              cases r6 with
              | Err e =>
                simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
              | Ok u =>
                simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                rw [array_index_at f 7#usize (by scalar_tac)] at h
                simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                obtain ⟨⟨r7,o7⟩,hf7,h⟩ := Relation.bind_ok_inv _ _ _ h
                cases r7 with
                | Err e =>
                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                | Ok u =>
                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                  rw [array_index_at f 8#usize (by scalar_tac)] at h
                  simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                  obtain ⟨⟨r8,o8⟩,hf8,h⟩ := Relation.bind_ok_inv _ _ _ h
                  cases r8 with
                  | Err e =>
                    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                  | Ok u =>
                    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                    rw [array_index_at f 9#usize (by scalar_tac)] at h
                    simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                    obtain ⟨⟨r9,o9⟩,hf9,h⟩ := Relation.bind_ok_inv _ _ _ h
                    cases r9 with
                    | Err e =>
                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                    | Ok u =>
                      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                      rw [array_index_at f 10#usize (by scalar_tac)] at h
                      simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                      obtain ⟨⟨r10,o10⟩,hf10,h⟩ := Relation.bind_ok_inv _ _ _ h
                      cases r10 with
                      | Err e =>
                        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                      | Ok u =>
                        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                        rw [array_index_at f 11#usize (by scalar_tac)] at h
                        simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                        obtain ⟨⟨r11,o11⟩,hf11,h⟩ := Relation.bind_ok_inv _ _ _ h
                        cases r11 with
                        | Err e =>
                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                        | Ok u =>
                          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                          rw [array_index_at f 12#usize (by scalar_tac)] at h
                          simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                          obtain ⟨⟨r12,o12⟩,hf12,h⟩ := Relation.bind_ok_inv _ _ _ h
                          cases r12 with
                          | Err e =>
                            simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                          | Ok u =>
                            simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                            rw [array_index_at f 13#usize (by scalar_tac)] at h
                            simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                            obtain ⟨⟨r13,o13⟩,hf13,h⟩ := Relation.bind_ok_inv _ _ _ h
                            cases r13 with
                            | Err e =>
                              simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                            | Ok u =>
                              simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                              rw [array_index_at f 14#usize (by scalar_tac)] at h
                              simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                              obtain ⟨⟨r14,o14⟩,hf14,h⟩ := Relation.bind_ok_inv _ _ _ h
                              cases r14 with
                              | Err e =>
                                simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                              | Ok u =>
                                simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                rw [array_index_at f 15#usize (by scalar_tac)] at h
                                simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                                obtain ⟨⟨r15,o15⟩,hf15,h⟩ := Relation.bind_ok_inv _ _ _ h
                                cases r15 with
                                | Err e =>
                                  simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                                | Ok u =>
                                  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                  rw [array_index_at f 16#usize (by scalar_tac)] at h
                                  simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                                  obtain ⟨⟨r16,o16⟩,hf16,h⟩ := Relation.bind_ok_inv _ _ _ h
                                  cases r16 with
                                  | Err e =>
                                    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                                  | Ok u =>
                                    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                    rw [array_index_at f 17#usize (by scalar_tac)] at h
                                    simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                                    obtain ⟨⟨r17,o17⟩,hf17,h⟩ := Relation.bind_ok_inv _ _ _ h
                                    cases r17 with
                                    | Err e =>
                                      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                                    | Ok u =>
                                      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                      rw [array_index_at f 18#usize (by scalar_tac)] at h
                                      simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                                      obtain ⟨⟨r18,o18⟩,hf18,h⟩ := Relation.bind_ok_inv _ _ _ h
                                      cases r18 with
                                      | Err e =>
                                        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                                      | Ok u =>
                                        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                        rw [array_index_at f 19#usize (by scalar_tac)] at h
                                        simp only [lift,bind_tc_eq,bind_ok,uncurry] at h
                                        obtain ⟨⟨r19,o19⟩,hf19,h⟩ := Relation.bind_ok_inv _ _ _ h
                                        cases r19 with
                                        | Err e =>
                                          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
                                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
                                        | Ok u =>
                                          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
                                          intro j x hx
                                          have hj : j.val<20 := j.isLt
                                          fin_cases j
                                          · have hc := public_fields_canonical _ _ _ hf0
                                            simp only [Array.to_slice,Slice.from_val,show (0#usize).val=0 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf1
                                            simp only [Array.to_slice,Slice.from_val,show (1#usize).val=1 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf2
                                            simp only [Array.to_slice,Slice.from_val,show (2#usize).val=2 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf3
                                            simp only [Array.to_slice,Slice.from_val,show (3#usize).val=3 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf4
                                            simp only [Array.to_slice,Slice.from_val,show (4#usize).val=4 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf5
                                            simp only [Array.to_slice,Slice.from_val,show (5#usize).val=5 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf6
                                            simp only [Array.to_slice,Slice.from_val,show (6#usize).val=6 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf7
                                            simp only [Array.to_slice,Slice.from_val,show (7#usize).val=7 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf8
                                            simp only [Array.to_slice,Slice.from_val,show (8#usize).val=8 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf9
                                            simp only [Array.to_slice,Slice.from_val,show (9#usize).val=9 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf10
                                            simp only [Array.to_slice,Slice.from_val,show (10#usize).val=10 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf11
                                            simp only [Array.to_slice,Slice.from_val,show (11#usize).val=11 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf12
                                            simp only [Array.to_slice,Slice.from_val,show (12#usize).val=12 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf13
                                            simp only [Array.to_slice,Slice.from_val,show (13#usize).val=13 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf14
                                            simp only [Array.to_slice,Slice.from_val,show (14#usize).val=14 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf15
                                            simp only [Array.to_slice,Slice.from_val,show (15#usize).val=15 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf16
                                            simp only [Array.to_slice,Slice.from_val,show (16#usize).val=16 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf17
                                            simp only [Array.to_slice,Slice.from_val,show (17#usize).val=17 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf18
                                            simp only [Array.to_slice,Slice.from_val,show (18#usize).val=18 from rfl] at hc
                                            exact hc x hx
                                          · have hc := public_fields_canonical _ _ _ hf19
                                            simp only [Array.to_slice,Slice.from_val,show (19#usize).val=19 from rfl] at hc
                                            exact hc x hx

#print axioms public_frontier_canonical
end AspisRefine.Semantic
