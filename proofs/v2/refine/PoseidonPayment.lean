import ResidualLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def LocalValues (sel : Poseidon24SelectorsF) (l : Vector24) :=
  ∀ i : Usize, i.val < 11 → ∃ q, Array.index_usize sel.local i = Result.ok q ∧
    CanonF q ∧ absF q = l i.val

theorem payment_poseidon (s nextState flipState : State24) (x y t : Quintic)
    (sel : Poseidon24SelectorsF) (z next flipped l : Vector24)
    (hs : Represents24 s z) (hn : Represents24 nextState next)
    (hf : Represents24 flipState flipped)
    (hx : CanonF x) (hy : CanonF y) (ht : CanonF t)
    (vx : absF x = z 24) (vy : absF y = z 25) (vt : absF t = z 26)
    (cb : CanonF sel.block) (loc : LocalValues sel l) :
    ∃ out, evaluate_poseidon24_quad_f ⟨s,nextState,flipState,Array.make 3#usize [x,y,t]⟩ sel =
      Result.ok out ∧ SevenPrefix out (evaluatePoseidon24Quad l (absF sel.block) z next flipped) 7 := by
  obtain ⟨q0,e0,c0,v0⟩ := loc 0#usize (by decide)
  obtain ⟨q1,e1,c1,v1⟩ := loc 1#usize (by decide)
  obtain ⟨q2,e2,c2,v2⟩ := loc 2#usize (by decide)
  obtain ⟨q3,e3,c3,v3⟩ := loc 3#usize (by decide)
  obtain ⟨q4,e4,c4,v4⟩ := loc 4#usize (by decide)
  obtain ⟨q5,e5,c5,v5⟩ := loc 5#usize (by decide)
  obtain ⟨q6,e6,c6,v6⟩ := loc 6#usize (by decide)
  obtain ⟨q7,e7,c7,v7⟩ := loc 7#usize (by decide)
  obtain ⟨q8,e8,c8,v8⟩ := loc 8#usize (by decide)
  obtain ⟨q9,e9,c9,v9⟩ := loc 9#usize (by decide)
  obtain ⟨q10,e10,c10,v10⟩ := loc 10#usize (by decide)
  obtain ⟨_,a1,h1,r1⟩ := f_add _ _ c1 c9
  obtain ⟨b,a2,h2,r2⟩ := f_add _ _ h1 c10
  obtain ⟨_,a3,h3,r3⟩ := f_add _ _ c2 c3
  obtain ⟨_,a4,h4,r4⟩ := f_add _ _ h3 c4
  obtain ⟨c,a5,h5,r5⟩ := f_add _ _ h4 c5
  obtain ⟨_,a6,h6,r6⟩ := f_add _ _ c6 c7
  obtain ⟨d,a7,h7,r7⟩ := f_add _ _ h6 c8
  have hw : Weighted l q0 b c d :=
    ⟨c0,h2,h5,h7,v0,by rw [r2,r1,v1,v9,v10]; rfl,by rw [r5,r4,r3,v2,v3,v4,v5]; rfl,
      by rw [r7,r6,v6,v7,v8]; rfl⟩
  obtain ⟨lead,el,rl⟩ := eval_leading_refines _ _ _ _ hs hf
  obtain ⟨fo,ef,rf⟩ := eval_full_refines s z l _ _ _ hs c1 c9 c10 v1 v9 v10
  obtain ⟨qo,aux,eq,rq,ca,ra⟩ := eval_quad_refines s z l _ _ _ _ x y t hs c2 c3 c4 c5
    v2 v3 v4 v5 hx hy ht vx vy vt
  obtain ⟨dbl,ed,rd⟩ := eval_double_refines s z l _ _ _ hs c6 c7 c8 v6 v7 v8
  obtain ⟨blk,eb,vb,hb⟩ := build_multiplier _ cb
  obtain ⟨_,_,_,out,run,m1,m2,wr,ok⟩ := seven_residuals hn rl rf rq rd hw hb ca ra
  rw [vb] at ok
  refine ⟨out,?_,ok⟩
  simp only [evaluate_poseidon24_quad_f,bind_ok,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,
    a1,a2,a3,a4,a5,a6,a7,el,ef,eq,ed,eb]
  change Aeneas.Std.bind (evaluate_poseidon24_quad_f_loop nextState lead fo qo dbl
    (Array.make 4#usize [q0,b,c,d]) blk (Array.repeat 7#usize Quintic.ZERO) 0#usize) (fun u =>
      Aeneas.Std.bind (Quintic.mul c aux) (fun q =>
        Aeneas.Std.bind (aspis_core.field.quintic.Prepared.mul blk q) (fun p =>
          Array.update u 6#usize p))) = _
  simp only [run,m1,m2,wr,bind_ok]

#print axioms payment_poseidon
end
end V2.Refine
