import AspisFirstCoefficients
import AspisFirstQueryView

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Extract the actual successful subcalls of fold_sums. No field refinement,
allocation success, model acceptance or accumulator equation is a premise. -/
theorem first_batch_calls (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (geometry : verifier.QueryGeometry)
    (sums : verifier.candidate.one_tx.FoldSums)
    (accepted : verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = Result.ok (.Ok sums)) :
    openings.val.length = 18304 ∧
    ∃ coeff zero base firstB ex0 ex1 ex2 firstX a lhs second right rhs,
      verifier.candidate.one_tx.coefficients rho geometry = Result.ok (.Ok coeff) ∧
      fast_pairing.EbyKDot.new = Result.ok zero ∧
      verifier.candidate.one_tx.base_lanes_tight openings (alloc.vec.Vec.deref coeff.circle) = Result.ok (.Ok base) ∧
      verifier.candidate.one_tx.first_fold_base (Array.make 4#usize [zero,zero,zero,zero]) g
        (alloc.vec.Vec.deref base) = Result.ok (.Ok (),firstB) ∧
      verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 0#usize = Result.ok (.Ok ex0) ∧
      verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 1#usize = Result.ok (.Ok ex1) ∧
      verifier.candidate.one_tx.extension_lane openings (alloc.vec.Vec.deref coeff.circle) 2#usize = Result.ok (.Ok ex2) ∧
      verifier.candidate.one_tx.first_fold_extension firstB g (Array.make 3#usize [ex0,ex1,ex2]) = Result.ok (.Ok (),firstX) ∧
      verifier.candidate.one_tx.finish_e4 firstX = Result.ok a ∧
      verifier.candidate.one_tx.cubic (alpha.val[0]'(by simp)) a = Result.ok lhs ∧
      verifier.candidate.one_tx.second_fold openings queries coeff geometry
        (Array.make 4#usize [zero,zero,zero,zero]) zero = Result.ok (.Ok (),second,right) ∧
      fast_pairing.EbyKDot.finish right = Result.ok rhs ∧ sums.lhs1 = lhs ∧ sums.rhs1 = rhs := by
  have mul : Usize.wrapping_mul compact.QUERIES 832#usize = 18304#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [compact.QUERIES,UScalar.ofNatCore_val_eq]
    · simpa only [compact.QUERIES,UScalar.ofNatCore_val_eq] using (by decide : 22*832 < 4294967296)
  have ar (i : Usize) (hi : i.val < 2) : Array.index_usize alpha i =
      Result.ok (alpha.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
  unfold verifier.candidate.one_tx.fold_sums at accepted
  simp! only [Parser.opening_bytes,bind_ok,bind_lift,mul,verifier.candidate.one_tx.Hook.note,
    ar 0#usize (by decide),ar 1#usize (by decide),UScalar.ofNatCore_val_eq] at accepted
  by_cases hl : Slice.len openings = 18304#usize
  · simp only [hl,bne_self_eq_false,Bool.false_eq_true,ite_false] at accepted
    have len : openings.val.length = 18304 := by
      have hh := congrArg UScalar.val hl
      simpa only [Slice.len_val,UScalar.ofNatCore_val_eq] using hh
    obtain ⟨r,hc,accepted⟩ := (first_bind_return _ _ _).mp accepted
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at accepted
    | Ok coeff =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
      obtain ⟨zero,hzero,accepted⟩ := (first_bind_return _ _ _).mp accepted
      obtain ⟨rb,hbase,accepted⟩ := (first_bind_return _ _ _).mp accepted
      cases rb with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at accepted
      | Ok base =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
        obtain ⟨⟨r2,firstB⟩,hfirstB,accepted⟩ := (first_bind_return _ _ _).mp accepted
        cases r2 with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at accepted
        | Ok unit2 =>
          cases unit2
          simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
          obtain ⟨r3,hex0,accepted⟩ := (first_bind_return _ _ _).mp accepted
          cases r3 with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at accepted
          | Ok ex0 =>
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
            obtain ⟨r4,hex1,accepted⟩ := (first_bind_return _ _ _).mp accepted
            cases r4 with
            | Err err =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at accepted
            | Ok ex1 =>
              simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
              obtain ⟨r5,hex2,accepted⟩ := (first_bind_return _ _ _).mp accepted
              cases r5 with
              | Err err =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at accepted
              | Ok ex2 =>
                simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
                obtain ⟨⟨r6,firstX⟩,hfirstX,accepted⟩ := (first_bind_return _ _ _).mp accepted
                cases r6 with
                | Err err =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at accepted
                | Ok unit6 =>
                  cases unit6
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
                  obtain ⟨a,ha,accepted⟩ := (first_bind_return _ _ _).mp accepted
                  obtain ⟨lhs,hlhs,accepted⟩ := (first_bind_return _ _ _).mp accepted
                  obtain ⟨⟨r7,second,right⟩,hsecond,accepted⟩ := (first_bind_return _ _ _).mp accepted
                  cases r7 with
                  | Err err =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at accepted
                  | Ok unit7 =>
                    cases unit7
                    simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
                    obtain ⟨a1,_,accepted⟩ := (first_bind_return _ _ _).mp accepted
                    obtain ⟨rhs2,_,accepted⟩ := (first_bind_return _ _ _).mp accepted
                    obtain ⟨rhs,hrhs,accepted⟩ := (first_bind_return _ _ _).mp accepted
                    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at accepted
                    subst sums
                    exact ⟨len,coeff,zero,base,firstB,ex0,ex1,ex2,firstX,a,lhs,second,right,rhs,
                      hc,hzero,hbase,hfirstB,hex0,hex1,hex2,hfirstX,ha,hlhs,hsecond,hrhs,rfl,rfl⟩
  · simp [hl] at accepted

#print axioms first_batch_calls
end AspisRefine
