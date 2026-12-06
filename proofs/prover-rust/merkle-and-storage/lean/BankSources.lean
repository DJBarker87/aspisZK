import BankRead
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem bank_step_source iter pt st lt iter1 k pt1 st1 lt1
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k,iter1))
    (h : merged_banks_loop.body iter pt st lt = ok (.cont (iter1,pt1,st1,lt1))) :
    pt1 = pt ∧ ∃ b x, late_row k = ok b ∧ physicalSource pt k b = ok x := by
  unfold merged_banks_loop.body at h
  rw [hn] at h
  simp only [bind_ok] at h
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok] at h
    obtain ⟨x,hx,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s,_,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨l,_,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact ⟨rfl,false,x,hb,by simpa only [physicalSource,Bool.false_eq_true,↓reduceIte] using hx⟩
  | true =>
    simp only [↓reduceIte,bind_ok] at h
    obtain ⟨s,_,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨⟨pt2,y⟩,hy,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r,hr,hy⟩ := I1.bind_returns _ _ _ hy
    obtain ⟨block,hblock,hy⟩ := I1.bind_returns _ _ _ hy
    obtain ⟨a,ha,hy⟩ := I1.bind_returns _ _ _ hy
    obtain ⟨localRow,hlocal,hy⟩ := I1.bind_returns _ _ _ hy
    simp only [lift,bind_ok] at hy
    obtain ⟨c,hc,hy⟩ := I1.bind_returns _ _ _ hy
    obtain ⟨z,hz,hy⟩ := I1.bind_returns _ _ _ hy
    cases Result.ok_injective hy
    obtain ⟨l,_,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact ⟨rfl,true,y,hb,by
      simp only [physicalSource,↓reduceIte,hr,hblock,ha,hlocal,hc,hz,bind_ok]⟩

/-- Existence of the consumed selector and source at each visited address of this
successful loop. No external contract or result from another execution is used. -/
theorem bank_loop_sources pt st lt stOut ltOut
    (h : merged_banks_loop {start := 0#usize,«end» := 16384#usize} pt st lt = ok (stOut,ltOut)) :
    ∀ k : Usize, k.val < 16384 → ∃ b x, late_row k = ok b ∧ physicalSource pt k b = ok x := by
  apply I1.loop_return_invariant
    (fun p => merged_banks_loop.body p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.1 = pt ∧ p.1.end.val = 16384 ∧ p.1.start.val ≤ 16384 ∧
      ∀ k : Usize, k.val < p.1.start.val → ∃ b x, late_row k = ok b ∧ physicalSource pt k b = ok x)
    (fun _ => ∀ k : Usize, k.val < 16384 → ∃ b x, late_row k = ok b ∧ physicalSource pt k b = ok x)
    ?_ ({start := 0#usize,«end» := 16384#usize},pt,st,lt)
    ⟨rfl,by simp,by simp,by intro k hk; simp at hk⟩ (stOut,ltOut) h
  rintro ⟨iter,pt0,st,lt⟩ ⟨hp,he,hs,hi⟩ res hh
  dsimp only at hp he hs hi
  subst pt0
  have original := hh
  unfold merged_banks_loop.body at hh
  obtain ⟨⟨o,iter1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    intro k hk
    exact hi k (by rw [bank_next_none iter iter1 he hs hn]; exact hk)
  | some i =>
    obtain ⟨b,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨st1,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨⟨pt1,y⟩,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨lt1,_,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨ei,en,ee,elt⟩ := bank_next_some iter iter1 i he hs hn
    have source := bank_step_source iter pt st lt iter1 i pt1 st1 lt1 hn original
    change pt1 = pt ∧ iter1.end.val = 16384 ∧ iter1.start.val ≤ 16384 ∧ _
    refine ⟨source.1,by simpa [ee] using he,by omega,?_⟩
    intro k hk
    change k.val < iter1.start.val at hk
    by_cases hi' : k = i
    · subst k; exact source.2
    · have hne : k.val ≠ i.val := by intro eq; exact hi' (UScalar.eq_of_val_eq eq)
      exact hi k (by have ev := congrArg UScalar.val ei; omega)

#print axioms bank_loop_sources
end I2
