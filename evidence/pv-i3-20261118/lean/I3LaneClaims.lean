import I3LaneCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev QColumns := Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize

def ColumnShape (columns : QColumns) : Prop :=
  ∀ v ∈ columns.val, v.length=1024 ∧ ∀ y ∈ v.val, CanonQM31 y

def lanePolynomial (columns : QColumns) (p : Fin 10 → Polynomial QM31Exact) (l : Fin 29) : Polynomial QM31Exact :=
  mlePolynomial (fun r => absQM31 (columns[l.val]!).val[r]!) p

theorem lane_claims_polynomial (platform : I1.PlatformWord64)
    (columns : QColumns) (point : Array aspis_core.field.QM31 10#usize)
    (claims : Array aspis_core.field.QM31 29#usize)
    (hcols : ColumnShape columns) (hpoint : ∀ y ∈ point.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 point[i.val]!)
    (success : host_semantic.lane_claims columns point=ok (.Ok claims)) :
    (∀ y ∈ claims.val, CanonQM31 y) ∧ ∀ l : Fin 29,
      absQM31 claims[l.val]! =(lanePolynomial columns p l).eval x := by
  apply I1.loop_return_invariant
    (fun s => host_semantic.lane_claims_loop.body columns point s.1 s.2)
    (fun s => s.2.val≤29 ∧ (∀ y ∈ s.1.val, CanonQM31 y) ∧
      ∀ l : Fin 29, l.val<s.2.val → absQM31 s.1[l.val]! =(lanePolynomial columns p l).eval x)
    (fun r => match r with
      | .Err _ => True
      | .Ok c => (∀ y ∈ c.val, CanonQM31 y) ∧ ∀ l : Fin 29,
        absQM31 c[l.val]! =(lanePolynomial columns p l).eval x) ?_
    (Array.repeat 29#usize aspis_core.field.QM31.ZERO,0#usize)
    (by dsimp only; exact ⟨by simp,I1.array_repeat_preserves CanonQM31 29#usize _ qm31_zero_canon,by intro l hl; simp at hl⟩)
    (.Ok claims) success
  rintro ⟨b,k⟩ ⟨hk,hb,hvals⟩ cf hh
  dsimp only at hk hb hvals
  unfold host_semantic.lane_claims_loop.body at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<29 := hlt
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨o,ho,hh⟩ := I1.bind_returns _ _ _ hh
    cases o with
    | none =>
      cases Result.ok_injective hh
      trivial
    | some value =>
      obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
      simp only [lift,bind_ok] at hh
      cases Result.ok_injective hh
      dsimp only
      have shape : v.length=1024 ∧ ∀ y ∈ v.val, CanonQM31 y :=
        I1.array_index_preserves _ columns hcols k v hv
      obtain ⟨cv,pv⟩ := lane_cell_polynomial platform v point value shape.1 shape.2 hpoint p x hp ho
      have hnext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
        simpa only [show (1#usize).val=1 from rfl] using
          I2.wrap_add_small platform k 1#usize (by simp; omega)
      refine ⟨by omega,array_update_predicate CanonQM31 b b' k value hb cv hu,?_⟩
      intro l hl
      by_cases he : l.val=k.val
      · rw [he,I2.update_read_written b b' k value
          (by simpa only [Array.length,Array.property,show (29#usize).val=29 from rfl] using hkv) hu]
        have hcol : columns[l.val]! =v := by rw [he]; exact (I2.index_read columns k v hv).symm
        unfold lanePolynomial
        rw [hcol]
        exact pv
      · rw [I2.update_read_frame b b' k value l.val (Ne.symm he) hu]
        exact hvals l (by omega)
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<29 := hnot
    have he : k.val=29 := by omega
    exact ⟨hb,fun l => hvals l (by omega)⟩

#print axioms lane_claims_polynomial
end I3
