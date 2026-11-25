import I3DotIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_chunk_loop (weights : Slice aspis_core.field.QM31) (values : Slice U32)
    (iter : core.ops.range.Range Usize) (out : Array U64 4#usize)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cv : ∀ m ∈ values.val, CanonM31 m)
    (hs : iter.start.val ≤ iter.end.val) (he : iter.end.val ≤ 7)
    (hc : iter.end.val-iter.start.val ≤ 4)
    (hw : iter.end.val ≤ weights.val.length) (hv : iter.end.val ≤ values.val.length)
    (success : aspis_core.field.qm31_m31_dot_loop1_loop0 iter weights values
      (Array.repeat 4#usize 0#u64)=ok out) :
    ∀ l : Fin 4, out[l.val]!.val=dotChunkSum weights values iter.start.val (iter.end.val-iter.start.val) l.val := by
  apply I1.loop_return_invariant
    (fun s => aspis_core.field.qm31_m31_dot_loop1_loop0.body weights values s.1 s.2)
    (fun s => s.1.end=iter.end ∧ iter.start.val ≤ s.1.start.val ∧ s.1.start.val ≤ iter.end.val ∧
      ∀ l : Fin 4, s.2[l.val]!.val=dotChunkSum weights values iter.start.val (s.1.start.val-iter.start.val) l.val)
    (fun b => ∀ l : Fin 4, b[l.val]!.val=dotChunkSum weights values iter.start.val (iter.end.val-iter.start.val) l.val)
    ?_ (iter,Array.repeat 4#usize 0#u64) (by
      refine ⟨rfl,le_rfl,hs,?_⟩
      intro l
      fin_cases l  <;> simp [dotChunkSum]) out success
  rintro ⟨it,b⟩ ⟨eit,hsit,heit,eb⟩ flow hh
  dsimp only at eit hsit heit eb
  have hh0 := hh
  unfold aspis_core.field.qm31_m31_dot_loop1_loop0.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := dot_next_none it it1 (by simpa [eit] using heit) (by simpa [eit] using he) hn
    simp only [bind_ok,lift] at hh
    cases Result.ok_injective hh
    intro l
    simpa [hd,eit] using eb l
  | some k =>
    obtain ⟨ek,ek1,ee,hlt⟩ := dot_next_some it it1 k (by simpa [eit] using heit) (by simpa [eit] using he) hn
    simp only [bind_ok,lift] at hh
    obtain ⟨m,hm,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x0,r0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,u0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x1,r1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2,u1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x2,r2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b3,u2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x3,r3,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b4,u3,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have cq := I1.slice_index_preserves CanonQM31 weights k q cw hq
    have cm := I1.slice_index_preserves CanonM31 values k m cv hm
    have hraw : ∀ l : Fin 4, b[l.val]!.val ≤ (it.start.val-iter.start.val)*(P-1)^2 := by
      intro l
      rw [eb l]
      exact dotChunkSum_bound weights values iter.start.val (it.start.val-iter.start.val) l cw cv (by omega) (by omega)
    have en : it.start.val-iter.start.val ≤ 3 := by rw [eit] at hlt; omega
    have eout := dot_raw4_updates b b1 b2 b3 b4 q m x0 x1 x2 x3 (it.start.val-iter.start.val)
      cq cm en hraw r0 u0 r1 u1 r2 u2 r3 u3
    refine ⟨ee.trans eit,by rw [ek1]; omega,by rw [ek1]; rw [eit] at hlt; omega,?_⟩
    intro l
    have eq := slice_index_read_i3 weights k q hq
    have em := slice_index_read_i3 values k m hm
    rw [eout l,eb l,ek1,show it.start.val+1-iter.start.val=(it.start.val-iter.start.val)+1 by omega,
      dotChunkSum_succ,eq,em,ek,show iter.start.val+(it.start.val-iter.start.val)=it.start.val by omega]

#print axioms dot_chunk_loop
end I3
