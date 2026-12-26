import RetryRun
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe.f5w24_verify
noncomputable section
open Observed

theorem draw_run {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (d : Block) (k : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : ActiveDraw buf d) (hk : k.val < 3) {result keys}
    (run : Returns H (Observed.sample_ood_f_simul_loop0 s buf old pts ct k) (some result) keys) :
    ∃ u j v b tail, First H d k 0 j u ∧ ActiveDraw v d ∧
      Returns H (Observed.sample_ood_f_simul_loop0 s v b (set3 pts k u) (set3 ct k j) (bump k))
        (some result) tail ∧ keys = attempts d k (j.val+1) ++ tail := by
  obtain ⟨r,a,b,eq⟩ := ready
  obtain ⟨w,ew,rw'⟩ := set_byte buf 33#usize k (by simp)
  have len : d.val.length = 32 := d.property
  have hw : Ready w d k := by
    refine ⟨a,b,?_⟩
    rw [rw',eq,UScalar.ofNatCore_val_eq,List.set_append_right _ _ (by omega),len]
    rfl
  obtain ⟨v,y,t,post⟩ := retry_run H h s d k 0#u8 w old pts ct hw hk (by simp)
  unfold Observed.sample_ood_f_simul_loop0 at run ⊢
  obtain ⟨step,pre,body,rest⟩ := returns_unroll h _ _ _ _ run
  simp only [sample_ood_f_simul_loop0_body,show k < 3#u8 from hk,↓reduceIte,ew,returns_ok] at body
  obtain ⟨val,ks,ev,body,order⟩ := (returns_bind h).mp body
  rcases post with ⟨miss,ret⟩ | ⟨u,j,f,ret⟩
  · rw [ret.1,Result.ok.injEq] at ev
    subst val
    simp only [Bool.false_eq_true,↓reduceIte,returns_pure] at body
    rw [← body.1] at rest
    simp at rest
  rw [ret.1,Result.ok.injEq] at ev
  subst val
  simp only [↓reduceIte,Aeneas.Std.lift,returns_ok,returns_pure] at body
  rw [← body.1] at rest
  obtain ⟨tail,tailRun,keysEq⟩ := rest
  refine ⟨u,j,v,y,tail,f,⟨k,t⟩,tailRun,?_⟩
  rw [keysEq,order,body.2,List.append_nil,ret.2]
  simp [attempts,trialKeys,List.range_eq_range']

theorem counter_run {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Scratch) (old : Block) (ready : ActiveDraw buf d)
    (u v w : QuinticCirclePoint) (a b c : U8) {result keys}
    (run : Returns H (Observed.sample_ood_f_simul_loop0 s buf old (triple u v w)
        (triple a b c) 3#u8) (some result) keys) :
    Different u v w ∧ result = (triple u v w,H (stateKey d a b c)) ∧
      keys = [stateKey d a b c] := by
  obtain ⟨p,ep,rp⟩ := point_compare u v
  obtain ⟨q,eq,rq⟩ := point_compare u w
  obtain ⟨r,er,rr⟩ := point_compare v w
  obtain ⟨i,j,k,l,ei,ej,ek,el,rl⟩ := write_counters buf d ready a b c
  have read {α : Type} (x y z : α) :
      Array.index_usize (triple x y z) 0#usize = Result.ok x ∧
      Array.index_usize (triple x y z) 1#usize = Result.ok y ∧
      Array.index_usize (triple x y z) 2#usize = Result.ok z := ⟨rfl,rfl,rfl⟩
  obtain ⟨u0,u1,u2⟩ := read u v w
  obtain ⟨a0,a1,a2⟩ := read a b c
  unfold Observed.sample_ood_f_simul_loop0 at run
  obtain ⟨step,pre,body,rest⟩ := returns_unroll h _ _ _ _ run
  cases p <;> cases q <;> cases r <;> simp only [sample_ood_f_simul_loop0_body,Bool.false_eq_true,lt_self_iff_false,↓reduceIte,u0,u1,u2,a0,a1,a2,
    ep,eq,er,ei,ej,ek,el,returns_ok,Aeneas.Std.lift,askInto,returns_digest h,key_one,
    Array.val_to_slice,rl,returns_pure] at body
  all_goals try (obtain ⟨rfl,rfl⟩ := body; simp at rest)
  obtain ⟨_,rfl,rfl,rfl⟩ := body
  obtain ⟨e,rfl⟩ := rest
  rw [Different,← rp,← rq,← rr]
  exact ⟨by tauto,(Option.some.inj e).symm,rfl⟩

#print axioms draw_run
#print axioms counter_run
end
end V2.Refine
