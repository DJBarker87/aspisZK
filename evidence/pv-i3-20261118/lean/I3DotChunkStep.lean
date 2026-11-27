import I3DotRawUpdates
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_chunk_step (weights : Slice aspis_core.field.QM31) (values : Slice U32)
    (iter iter1 : core.ops.range.Range Usize) (index : Usize) (before out : Array U64 4#usize) (n : Nat)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cv : ∀ m ∈ values.val, CanonM31 m)
    (hn : n≤3) (hb : ∀ l : Fin 4, before[l.val]!.val≤n*(P-1)^2)
    (hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (some index,iter1))
    (success : aspis_core.field.qm31_m31_dot_loop1_loop0.body weights values iter before=ok (.cont (iter1,out))) :
    ∃ q m, Slice.index_usize weights index=ok q ∧ Slice.index_usize values index=ok m ∧
      ∀ l : Fin 4, out[l.val]!.val=before[l.val]!.val+(limbWord q l.val).val*m.val := by
  unfold aspis_core.field.qm31_m31_dot_loop1_loop0.body at success
  simp only [hnext,bind_ok,lift] at success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b1,u0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b2,u1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b3,u2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨x3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b4,u3,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have cq := I1.slice_index_preserves CanonQM31 weights index q cw hq
  have cm := I1.slice_index_preserves CanonM31 values index m cv hm
  exact ⟨q,m,hq,hm,dot_raw4_updates before b1 b2 b3 out q m x0 x1 x2 x3 n cq cm hn hb r0 u0 r1 u1 r2 u2 r3 u3⟩

#print axioms dot_chunk_step
end I3
