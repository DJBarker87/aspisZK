import SlotLayout
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

def slotRead (b : Slice U8) (i j : Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    b { start := i, «end» := j }

theorem finish_pair (s : SolanaDigest) (b : Slice U8) (r t : Block) (keys : RowKeys)
    (ix : Keys) (buf : Bank) (tmp : Block) (n : Usize) (a c : Slice U8)
    (left : slotRead b 32440#usize 43544#usize = Result.ok a)
    (right : slotRead b 43544#usize 54648#usize = Result.ok c)
    (run : walk true s b r t (keyIter keys 21) ix buf tmp n = Result.ok (.Ok ())) :
    parentsOK true s r t ix buf n (a,c) := by
  obtain ⟨x,y,z,_⟩ := slot_addresses
  unfold slotRead at left right
  simp only [walk,↓reduceIte,merged_tree_pair_f5_loop] at run
  rw [loop] at run
  simp only [merged_tree_pair_f5_loop.body,keys_done,bind_ok,x,y,z,left,right] at run
  cases e : verify_parents_pair_prefixed_f5 sha s r t ix buf.1 buf.2 n a c with
  | ret v =>
    rcases v with ⟨res,j,u,w⟩
    rw [e,bind_ok] at run
    have ok : res = .Ok () := by simpa using run
    subst res
    exact ⟨j,u,w,e⟩
  | _ => simp [e] at run

theorem finish_single (s : SolanaDigest) (b : Slice U8) (r : Block) (keys : RowKeys)
    (ix : Keys) (buf : Bank) (tmp : Block) (n : Usize) (a : Slice U8)
    (read : slotRead b 54648#usize 64472#usize = Result.ok a)
    (run : walk false s b r r (keyIter keys 21) ix buf tmp n = Result.ok (.Ok ())) :
    parentsOK false s r r ix buf n (a,a) := by
  obtain ⟨_,_,z,w⟩ := slot_addresses
  have next : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (show 2+1 < _ from UScalar.hSize 3#usize)]
    rfl
  unfold slotRead at read
  simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop] at run
  rw [loop] at run
  simp only [merged_tree_f5_loop.body,keys_done,bind_ok,bind_lift,next,z,w,read] at run
  cases e : verify_parents_prefixed_f5 sha s r ix buf.1 n a with
  | ret v =>
    rcases v with ⟨res,j,u⟩
    rw [e,bind_ok] at run
    have ok : res = .Ok () := by simpa using run
    subst res
    exact ⟨j,u,e⟩
  | _ => simp [e] at run

#print axioms finish_pair
#print axioms finish_single
end
end V2.Refine
