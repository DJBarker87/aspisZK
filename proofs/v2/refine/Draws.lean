import Outside
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def ActiveDraw (buf : Scratch) (d : Block) := ∃ k, Ready buf d k

abbrev set3 {α : Type} (x : Array α 3#usize) (k : U8) (u : α) :=
  Aeneas.Std.Array.set x (drawIx k) u

theorem draw_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : ActiveDraw buf d) (hk : k.val < 3) :
    (Miss H d k 0 16 ∧ sample_ood_f_simul_loop0 sha s buf old pts ct k = Result.ok none) ∨
    ∃ u j v b, First H d k 0 j u ∧ ActiveDraw v d ∧
       sample_ood_f_simul_loop0 sha s buf old pts ct k =
       sample_ood_f_simul_loop0 sha s v b (set3 pts k u) (set3 ct k j) (bump k) := by
  obtain ⟨r,a,b,eq⟩ := ready
  obtain ⟨w,ew,rw'⟩ := set_byte buf 33#usize k (by simp)
  have len : d.val.length = 32 := d.property
  have hw : Ready w d k := by
    refine ⟨a,b,?_⟩
    rw [rw',eq,UScalar.ofNatCore_val_eq,List.set_append_right _ _ (by omega),len]
    rfl
  obtain ⟨v,y,t,post⟩ := retry_loop H h law s d k 0#u8 w old pts ct hw hk (by simp)
  have live : k < 3#u8 := hk
  rcases post with ⟨miss,run⟩ | ⟨u,j,f,run⟩
  · refine Or.inl ⟨miss,?_⟩
    unfold sample_ood_f_simul_loop0
    rw [loop]
    simp only [sample_ood_f_simul_loop0.body,live,↓reduceIte,ew,run,bind_ok,Aeneas.Std.uncurry,
      Bool.false_eq_true]
  · refine Or.inr ⟨u,j,v,y,f,⟨k,t⟩,?_⟩
    unfold sample_ood_f_simul_loop0
    rw [loop]
    dsimp only
    rw [sample_ood_f_simul_loop0.body]
    simp only [live,↓reduceIte,ew,run,bind_ok,bind_lift,Aeneas.Std.uncurry,set3,bump]

def samePoint (a b : QuinticCirclePoint) := a.x.val = b.x.val ∧ a.y.val = b.y.val

theorem point_compare (a b : QuinticCirclePoint) :
    ∃ z, QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq a b = Result.ok z ∧
      (z = true ↔ samePoint a b) := by
  have eq (x y : Quintic) : Quintic.Insts.CoreCmpPartialEqQuintic.eq x y =
      Result.ok (decide (x.val = y.val)) := by
    unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
    have len : x.val.length = y.val.length := by rw [x.property,y.property]
    rw [ite_eq_left (show x.length = y.length from len)]
    exact all_eq _ _ len
  by_cases h : a.x.val = b.x.val
  · exact ⟨decide (a.y.val = b.y.val),by simp only [QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq,
      eq,bind_ok,decide_eq_true_eq,h,↓reduceIte],by simp [samePoint,h]⟩
  · exact ⟨false,by simp only [QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq,
      eq,bind_ok,decide_eq_true_eq,h,↓reduceIte],by simp [samePoint,h]⟩

abbrev triple {α : Type} (u v w : α) := Array.make 3#usize [u,v,w]

theorem set_three {α : Type} (a : Array α 3#usize) (u v w : α) :
    set3 (set3 (set3 a 0#u8 u) 1#u8 v) 2#u8 w = triple u v w := by
  apply Aeneas.Std.Array.ext
  have len : a.val.length = 3 := a.property
  simp only [set3,Aeneas.Std.Array.set_val_eq,draw_index _ (by decide : (0#u8).val < 3),
    draw_index _ (by decide : (1#u8).val < 3),draw_index _ (by decide : (2#u8).val < 3),
    UScalar.ofNatCore_val_eq,triple,Array.make_val]
  generalize a.val = xs at len ⊢
  match xs with
  | [_,_,_] => rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

#print axioms draw_loop
#print axioms point_compare
#print axioms set_three
end
end V2.Refine
