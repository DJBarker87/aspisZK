import Quadratic
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

def roundKey (t : State) (i : ℕ) (x : Bytes) :=
  octets (value t.state) ++ ([0,(210+i).toUInt8] ++ le32 80 ++ x)

def evaluate (x : Bytes) (b : G) (t : F) :=
  restoreEval b (readG x 0) (readG x 1) (algebraMap F G t)

theorem round_key (t : State) (i : Usize) (hi : i.val < 6) (b : Slice U8)
    (len : b.val.length = 80) :
    absorbKey t (RoundRow i) b = roundKey t i.val (bytes b.val) := by
  have e : (RoundRow i).val = 50 + i.val := by
    have cast : (UScalar.cast .U8 i).val = i.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show i.val < 256 by omega)
    rw [RoundRow,ROW_ROUND,U8.wrapping_add_val_eq,cast,UScalar.size_def]
    change (50+i.val)%256 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [absorbKey,frame,len,e,roundKey,← Nat.add_assoc]

theorem round_step (H : Bytes → Block) (h : SHA H) (laws : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (i : Usize) (hi : i.val < 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let x := slice (bytes cert.val) (80*i.val) 80
    let d := H (roundKey t i.val x)
    let run := final_rounds_g_loop.body sha cert (finalRange i) t v r
    (¬ WellFormed x ∧ run = Result.ok (.done (.Err .Parse,t))) ∨
    (WellFormed x ∧ ∃ w q, CanonG w ∧ CanonF q ∧ absF q = ordinaryCoin H d ∧
       absG w = evaluate x (absG v) (absF q) ∧
       run = Result.ok (.cont (finalRange (inc i),{t with state := H (suffix d 2)},w,
         Aeneas.Std.Array.set r i q))) := by
  obtain ⟨b,eb,lb,eq⟩ := round_slice cert len i hi
  obtain ⟨l,r',el,er,bl,br,ml,mr⟩ := coefficients b lb
  dsimp only
  rw [← eq,WellFormed,← bl,← br]
  simp only [final_rounds_g_loop.body,next_round i hi,bind_ok,Aeneas.Std.uncurry,bind_lift,eb,el]
  rcases pair_at l laws with ⟨bad,fail⟩|⟨a,ok,ea,ca,ra⟩
  · exact Or.inl ⟨fun e => bad e.1,by rw [fail,bind_ok]⟩
  simp only [ea,bind_ok,er]
  rcases pair_at r' laws with ⟨bad,fail⟩|⟨c,ok',ec,cc,rc⟩
  · exact Or.inl ⟨fun e => bad e.2,by rw [fail,bind_ok]⟩
  obtain ⟨q,eq',cq,rq⟩ := scalar_ordinary H h t (RoundRow i) b (by omega)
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
  simp only [ec,bind_ok,Aeneas.Std.uncurry,eq',put,get,ey,ez,em,en,ew]

#print axioms round_key
#print axioms round_step
end
end V2.Refine
