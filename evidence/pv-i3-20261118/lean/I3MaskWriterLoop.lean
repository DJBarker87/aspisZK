import I3MaskWriterStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem mask_writer_loop {n : Usize} (values : Array aspis_core.field.QM31 n)
    (exponents : Array U8 n) (initial out : Array aspis_core.field.QM31 27#usize)
    (hn : n.val≤28) (cv : ∀ y ∈ values.val, CanonQM31 y)
    (ci : ∀ y ∈ initial.val, CanonQM31 y)
    (success : loop (fun s => maskWriterBody values exponents s.1 s.2)
      ({start:=0#usize,«end»:=n},initial)=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j, j<27 → absQM31 out[j]! =
      writerStage (fun j => absQM31 initial[j]!)
        (fun i => absQM31 values[i]!*towerBasis (i%4))
        (fun i => (exponents[i]!).val) n.val j := by
  let stage := writerStage (fun j => absQM31 initial[j]!)
    (fun i => absQM31 values[i]!*towerBasis (i%4)) (fun i => (exponents[i]!).val)
  apply I1.loop_return_invariant
    (fun s => maskWriterBody values exponents s.1 s.2)
    (fun s => s.1.end.val=n.val ∧ s.1.start.val≤n.val ∧
      (∀ y ∈ s.2.val, CanonQM31 y) ∧ ∀ j, j<27 → absQM31 s.2[j]! =stage s.1.start.val j)
    (fun b => (∀ y ∈ b.val, CanonQM31 y) ∧ ∀ j, j<27 → absQM31 b[j]! =stage n.val j) ?_
    ({start:=0#usize,«end»:=n},initial)
    (by exact ⟨rfl,by simp,ci,by intro j _; rfl⟩) out success
  rintro ⟨it,b⟩ ⟨he,hs,cb,eb⟩ cf hh
  dsimp only at he hs cb eb
  have hbody := hh
  unfold maskWriterBody at hh
  obtain ⟨⟨o,it1⟩,hnext,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have hend := small_next_none n.val hn it it1 he hs hnext
    exact ⟨cb,by intro j hj; simpa only [hend] using eb j hj⟩
  | some k =>
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [Bind.bind,lift,bind_ok] at hh
    obtain ⟨q1,hq1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨e,hindex,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hupdate,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hk,hstart,hend,hlt⟩ := small_next_some n.val hn it it1 k he hs hnext
    obtain ⟨cb1,eb1⟩ := writer_body_some values exponents it it1 b b1 k hnext cv cb hbody
    refine ⟨by simpa only [hend] using he,by omega,cb1,?_⟩
    intro j hj
    rw [eb1 j hj,hstart]
    change (if j=(exponents[k.val]!).val then absQM31 values[k.val]!*towerBasis (k.val%4)
      else absQM31 b[j]!) =
      if j=(exponents[it.start.val]!).val then absQM31 values[it.start.val]!*towerBasis (it.start.val%4)
      else stage it.start.val j
    rw [hk,eb j hj]

#print axioms mask_writer_loop
end I3
