import I3PreparedProductStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase I3SumProducts
set_option backward.isDefEq.respectTransparency false

theorem prepared_products_loop (left : ThreePrepared) (right : ThreeQ) (v : Nat → QM31Exact)
    (cr : ∀ q ∈ right.val, CanonQM31 q) (hp : ∀ k : Fin 3, PreparedQ left[k.val]! (v k.val))
    (out : Array (Array U64 3#usize) 3#usize)
    (success : aspis_core.field.qm31_sum_products3_prepared_loop0
      {start:=0#usize,«end»:=3#usize} left right (Array.repeat 3#usize (Array.repeat 3#usize 0#u64))=ok out) :
    PreparedOuterInvariant out v right 3 := by
  apply I1.loop_return_invariant
    (fun s => aspis_core.field.qm31_sum_products3_prepared_loop0.body left right s.1 s.2)
    (fun s => s.1.end.val=3 ∧ s.1.start.val ≤ 3 ∧ PreparedOuterInvariant s.2 v right s.1.start.val)
    (fun b => PreparedOuterInvariant b v right 3)
    ?_ ({start:=0#usize,«end»:=3#usize},Array.repeat 3#usize (Array.repeat 3#usize 0#u64))
    (by
      refine ⟨rfl,by decide,?_⟩
      intro r hr c hc
      interval_cases r <;> interval_cases c <;> simp [matrixCell,rowCell,preparedChannelDot]) out success
  rintro ⟨it,b⟩ ⟨he,hs,eb⟩ flow hh
  dsimp only at he hs eb
  unfold aspis_core.field.qm31_sum_products3_prepared_loop0.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := small_next_none 3 (by decide) it it1 he hs hn
    cases Result.ok_injective hh
    simpa only [hd] using eb
  | some k =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 3 (by decide) it it1 k he hs hn
    have hk : k.val < 3 := by simpa [ek] using hlt
    simp only [lift,bind_ok] at hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sum,hsum,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨m0,hm0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨m1,hm1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨m2,hm2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hb1,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have cq := I1.array_index_preserves CanonQM31 right cr k q hq
    have hidx := I2.array_index_known12 left k left[k.val]! (by simpa only [Array.length,Array.property,show (3#usize).val=3 from rfl] using hk) rfl
    have step := prepared_product_step left k left[k.val]! (v k.val) (hp ⟨k.val,hk⟩) hidx q cq sum m0 m1 m2
      hsum hm0 hm1 hm2 b b1 k.val (by omega) (by simpa only [ek] using fun r hr c hc => (eb r hr c hc).1) hb1
    refine ⟨by rw [ee]; exact he,by rw [ek1]; omega,?_⟩
    intro r hr c hc
    obtain ⟨bound,read⟩ := step r hr c hc
    rw [ek] at bound read
    refine ⟨by rw [ek1]; exact bound,?_⟩
    rw [read,(eb r hr c hc).2,ek1,preparedChannelDot_succ]
    have eq := I2.index_read right k q hq
    rw [eq,ek]

#print axioms prepared_products_loop
end I3
