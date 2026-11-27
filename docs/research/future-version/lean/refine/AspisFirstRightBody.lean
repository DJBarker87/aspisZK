import AspisFirstRightIndex
import AspisFirstEDot
import AspisFirstHeap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Every returned nonterminal query either rejects before the right update,
or advances exactly once and performs the canonical right dot update.
No second-fold arithmetic identity or second-dot bound is assumed. -/
theorem first_right_body (openings : Slice U8) (queries : Array U32 22#usize)
    (coeff : aspis_r1_cost_probe.verifier.candidate.one_tx.Coefficients)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (second : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (right : aspis_r1_cost_probe.fast_pairing.EbyKDot) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 22)
    (hlen : (i.val+1)*832 ≤ openings.val.length)
    (scan : FirstRightScan (Parser.byteSlice openings (i.val*832) 832))
    (lp : i.val < coeff.rho.val.length)
    (cp : CanonQM31 (coeff.rho.val[i.val]'lp))
    (hn : right.count.val < 4096) (hb : FirstEBound right) :
    ∃ next right1, next.val = i.val+1 ∧ right1.count.val = right.count.val+1 ∧
      FirstEBound right1 ∧
      firstEValue right1 = firstEValue right+
        firstRightValue (Parser.byteSlice openings (i.val*832) 832)
          ⟨(queries.val[i.val]'(by simp; omega)).val%4,Nat.mod_lt _ (by decide)⟩ *
          algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (coeff.rho.val[i.val]'lp)) ∧
      ∀ flow, aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body
        openings queries coeff geometry ⟨i,e⟩ second right = Result.ok flow →
        (∃ err s, flow = .done (.Err err,s,right)) ∨
          ∃ s, flow = .cont (⟨next,e⟩,s,right1) := by
  let q := Parser.byteSlice openings (i.val*832) 832
  have lq : q.val.length = 832 := Parser.byteSlice_length _ _ _ (by omega)
  obtain ⟨v,hv,cv⟩ := first_right_array q (by rw [lq]; omega) scan
  let qi := queries.val[i.val]'(by simp; omega)
  obtain ⟨slot,hslot,eslot⟩ := first_right_slot qi
  have bs : slot.val < 4 := by rw [eslot]; exact Nat.mod_lt _ (by decide)
  let x := v.val[slot.val]'(by simp; omega)
  obtain ⟨right1,hpush,n1,b1,v1⟩ := first_e_push right x (coeff.rho.val[i.val]'lp)
    (cv ⟨slot.val,bs⟩).1 cp hn hb
  have hpush1 : aspis_r1_cost_probe.verifier.candidate.one_tx.push_e right x (coeff.rho.val[i.val]'lp) =
      Result.ok (.Ok (),right1) := by
    simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.push_e,hpush,bind_ok]
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  refine ⟨next,right1,en,n1,b1,?_,?_⟩
  · rw [v1,(cv ⟨slot.val,bs⟩).2]
    simp only [q,qi,eslot]
  · intro flow h
    have iq : Array.index_usize queries i = Result.ok qi := by
      simp [Array.index_usize,qi,show i.val < 22 by omega]
    have ip : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
        coeff.rho i = Result.ok (coeff.rho.val[i.val]'lp) := by
      simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,lp]
    have ar (j : Usize) (hj : j.val < 4) : Array.index_usize v j =
        Result.ok (v.val[j.val]'(by simp; omega)) := by simp [Array.index_usize,hj]
    dsimp only [q] at hv
    dsimp only [x] at hpush1
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold_loop.body at h
    simp! only [ht,bind_ok,Parser.opening_bytes,bind_lift,
      first_right_query_range openings i (by omega) hlen,hv,
      ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
      iq,hslot,ar slot bs,ip,hpush1,core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨u,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨w,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨d1,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨d2,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨line,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨a,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨lx,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨ly,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨p1,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨p2,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨⟨ek,back⟩,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨we4,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨q1,_,h⟩ := (first_bind_return _ _ _).mp h
    obtain ⟨⟨r,ek1⟩,_,h⟩ := (first_bind_return _ _ _).mp h
    cases r with
    | Err err =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,core.convert.FromSame.from,bind_tc_eq,pure_tc_eq,Result.ok.injEq] at h
      exact Or.inl ⟨err,_,h.symm⟩
    | Ok unit =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨⟨ek2,back1⟩,_,h⟩ := (first_bind_return _ _ _).mp h
      obtain ⟨we5,_,h⟩ := (first_bind_return _ _ _).mp h
      obtain ⟨⟨r1,ek3⟩,_,h⟩ := (first_bind_return _ _ _).mp h
      cases r1 with
      | Err err =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame,core.convert.FromSame.from,bind_tc_eq,pure_tc_eq,Result.ok.injEq] at h
        exact Or.inl ⟨err,_,h.symm⟩
      | Ok unit =>
        simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨⟨ek4,back2⟩,_,h⟩ := (first_bind_return _ _ _).mp h
        obtain ⟨we6,_,h⟩ := (first_bind_return _ _ _).mp h
        obtain ⟨q2,_,h⟩ := (first_bind_return _ _ _).mp h
        obtain ⟨⟨r2,ek5⟩,_,h⟩ := (first_bind_return _ _ _).mp h
        cases r2 with
        | Err err =>
          simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame,core.convert.FromSame.from,bind_tc_eq,pure_tc_eq,Result.ok.injEq] at h
          exact Or.inl ⟨err,_,h.symm⟩
        | Ok unit =>
          simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          obtain ⟨⟨ek6,back3⟩,_,h⟩ := (first_bind_return _ _ _).mp h
          obtain ⟨we7,_,h⟩ := (first_bind_return _ _ _).mp h
          obtain ⟨⟨r3,ek7⟩,_,h⟩ := (first_bind_return _ _ _).mp h
          cases r3 with
          | Err err =>
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame,core.convert.FromSame.from,bind_tc_eq,pure_tc_eq,Result.ok.injEq] at h
            exact Or.inl ⟨err,_,h.symm⟩
          | Ok unit =>
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
            simp! only [iq,bind_ok,bind_lift,hslot,ar slot bs,ip,hpush1,
              core.result.Result.Insts.CoreOpsTry.branch,Result.ok.injEq] at h
            exact Or.inr ⟨_,h.symm⟩

#print axioms first_right_body
end AspisRefine
