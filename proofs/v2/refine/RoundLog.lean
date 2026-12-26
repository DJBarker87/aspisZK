import ScalarLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

theorem logged_round (H : Bytes → Block) (h : SHA H) (laws : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (i : Usize) (hi : i.val < 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let x := slice (bytes cert.val) (80*i.val) 80
    let d := H (roundKey t i.val x)
    let run := Observed.final_rounds_g_loop_body cert (finalRange i) t v r
    (¬ WellFormed x ∧ Returns H run (.done (.Err .Parse,t)) []) ∨
    (WellFormed x ∧ ∃ w q, CanonG w ∧ CanonF q ∧ absF q = ordinaryCoin H d ∧
       absG w = evaluate x (absG v) (absF q) ∧
       Returns H run (.cont (finalRange (inc i),{t with state := H (suffix d 2)},w,
         Aeneas.Std.Array.set r i q)) [roundKey t i.val x,suffix d 1,suffix d 2]) := by
  obtain ⟨b,eb,lb,eq⟩ := round_slice cert len i hi
  obtain ⟨l,r',el,er,bl,br,ml,mr⟩ := coefficients b lb
  dsimp only
  rw [← eq,WellFormed,← bl,← br]
  simp only [Observed.final_rounds_g_loop_body,next_round i hi,returns_ok,Aeneas.Std.lift,eb,el]
  rcases pair_at l laws with ⟨bad,fail⟩|⟨a,ok,ea,ca,ra⟩
  · exact Or.inl ⟨fun e => bad e.1,by simp only [fail,returns_ok,returns_pure,and_self]⟩
  simp only [ea,returns_ok,er]
  rcases pair_at r' laws with ⟨bad,fail⟩|⟨c,ok',ec,cc,rc⟩
  · exact Or.inl ⟨fun e => bad e.2,by simp only [fail,returns_ok,returns_pure,and_self]⟩
  obtain ⟨q,eq',cq,rq⟩ := scalar_log H h t (RoundRow i) b (by omega)
  rw [round_key t i hi b lb] at eq' rq
  obtain ⟨put,get⟩ := set_draw r i hi q
  obtain ⟨y,ey,cy,ry⟩ := g_sub _ _ hv ca
  obtain ⟨z,ez,cz,rz⟩ := g_sub _ _ cy ca
  obtain ⟨m,em,cm,rm⟩ := g_sub _ _ cz cc
  obtain ⟨n,en,cn,rn⟩ := g_scale_add _ _ _ cc cm cq
  obtain ⟨w,ew,cw,rw'⟩ := g_scale_add _ _ _ cn ca cq
  refine Or.inr ⟨⟨ok,ok'⟩,w,q,cw,cq,rq,?_,?_⟩
  · rw [rw',rn,rm,rz,ry,ra,rc,ml,mr,evaluate,restoreEval]
    ring
  simp only [ec,returns_ok]
  rw [← List.append_nil [roundKey _ _ _,_,_]]
  apply returns_seq h eq'
  simp only [put,get,ey,ez,em,en,ew,returns_ok,returns_pure,and_self]

#print axioms logged_round
end
end V2.Refine
