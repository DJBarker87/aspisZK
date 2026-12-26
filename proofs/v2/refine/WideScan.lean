import FieldRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open AspisV2.aspis_r1_cost_probe.f5w24_verify
abbrev Coeffs27 := Array Quintic 27#usize

theorem wide_body (b : Slice U8) (len : b.val.length = 540) (a : Coeffs27)
    (bad : U32) (s t u v w : U64) (i : Usize) (hi : i.val < 27) :
    ∃ c m x y z q r, wide_round_f5_loop0.body b a bad s t u v w i =
      Result.ok (ControlFlow.cont (c,m,x,y,z,q,r,Usize.wrapping_add i 1#usize)) ∧
      (clear31 m ↔ clear31 bad ∧ groupOK b i.val) := by
  obtain ⟨d,read,ok,_⟩ := field_read b i (by omega)
  have upd : Array.update a i d = Result.ok (Aeneas.Std.Array.set a i d) := by
    simp [Array.update,Aeneas.Std.Array.set,hi]
  simp only [wide_round_f5_loop0.body,show i < 27#usize from hi,↓reduceIte,read,upd,
    idx0,idx1,idx2,idx3,idx4,bind_lift,bind_ok]
  exact ⟨_,bad ||| flagF d,_,_,_,_,_,rfl,by rw [clear_or,clear_five,ok]⟩

theorem wide_scan (b : Slice U8) (len : b.val.length = 540) (a : Coeffs27)
    (bad : U32) (s t u v w : U64) (i : Usize) (hi : i.val ≤ 27) :
    ∃ c m x y z q r, wide_round_f5_loop0 b a bad s t u v w i =
      Result.ok (c,m,x,y,z,q,r) ∧
      (clear31 m ↔ clear31 bad ∧ ∀ k, i.val ≤ k → k < 27 → groupOK b k) := by
  generalize hf : 27-i.val = fuel
  induction fuel generalizing a bad s t u v w i with
  | zero =>
    have stop : ¬ i < 27#usize := show ¬ i.val < 27 by omega
    refine ⟨a,bad,s,t,u,v,w,?_,⟨fun h => ⟨h,fun k lo up => by omega⟩,And.left⟩⟩
    unfold wide_round_f5_loop0
    rw [loop]
    simp only [wide_round_f5_loop0.body,stop,↓reduceIte,bind_ok]
  | succ fuel ih =>
    have lt : i.val < 27 := by omega
    obtain ⟨c,m,x,y,z,q,r,ev,ok⟩ := wide_body b len a bad s t u v w i lt
    have nxt : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
      have h := UScalar.hSize 27#usize
      change 27 < _ at h
      rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d,l,o,f,g,j,k,tail,clear⟩ := ih c m x y z q r (Usize.wrapping_add i 1#usize)
      (by omega) (by omega)
    refine ⟨d,l,o,f,g,j,k,?_,?_⟩
    · unfold wide_round_f5_loop0 at tail ⊢
      rw [loop]
      simp only [ev,bind_ok]
      exact tail
    rw [clear,ok,nxt]
    constructor
    · rintro ⟨⟨hp,hg⟩,rest⟩
      refine ⟨hp,fun n lo up => ?_⟩
      by_cases e : n = i.val
      · exact e ▸ hg
      exact rest n (by omega) up
    · rintro ⟨hp,all⟩
      exact ⟨⟨hp,all i.val le_rfl lt⟩,fun n lo up => all n (by omega) up⟩

#print axioms wide_body
#print axioms wide_scan
end
end V2.Refine
