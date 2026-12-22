import Folded
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem fillActive (start : Usize) (data : Slice U8) (n : Nat) (i stop : Usize) (a b : Hashes)
    (salt : Array U8 36#usize) (msg : Array U8 194#usize)
    (steps : i.val+n = stop.val) (len : a.val.length = stop.val) (rel : Prefix a b i) :
    Sim Eq (hash_c2_leaves_batch_loop ⟨i,stop⟩ start data a salt msg)
      (hash_c2_leaves_batch_loop ⟨i,stop⟩ start data b salt msg) := by
  induction n generalizing a b i salt msg with
  | zero =>
    have eq : a = b := by
      apply (Slice.eq_iff _ _).mpr
      apply List.ext_getElem?
      intro j
      by_cases h : j < i.val
      · exact rel.2 j h
      have := rel.1
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
    subst b
    exact fun x h => ⟨x,h,rfl⟩
  | succ n ih =>
    have lt : i.val < stop.val := by omega
    have next := number i stop lt
    unfold hash_c2_leaves_batch_loop
    conv => arg 2; rw [loop.eq_1]
    conv => arg 3; rw [loop.eq_1]
    simp only [hash_c2_leaves_batch_loop.body,more i stop lt,uncurry,bind_ok,lift,Std.bind_assoc]
    apply same
    rintro ⟨_,s⟩
    iterate 4
      apply same
      intro
    apply same
    rintro ⟨_,back⟩
    apply same
    intro text
    apply same
    intro x
    obtain ⟨u,v,hu,hv,lu,r⟩ := overwrite a b i x rel (by omega)
    simp only [hu,hv,bind_ok]
    simpa only [hash_c2_leaves_batch_loop,hash_c2_leaves_batch_loop.body,uncurry,bind_ok,
      lift,Std.bind_assoc] using ih _ _ _ s (back text) (by omega) (lu.trans len) r

theorem activeHash (tag : U8) (seed : Seed) (start : Usize) (data : Slice U8) (a b : Hashes)
    (len : a.val.length = b.val.length) :
    Sim Eq (hash_c2_leaves_batch tag seed start data a)
      (hash_c2_leaves_batch tag seed start data b) := by
  have eq : b.len = a.len := UScalar.val_eq_imp _ _ len.symm
  simp only [hash_c2_leaves_batch,lift,bind_ok,eq]
  iterate 4
    apply same
    intro
  exact fillActive _ _ a.val.length _ _ _ _ _ _ (Nat.zero_add _) rfl ⟨len,by simp⟩

#print axioms activeHash
end V2.ClientProof.Interval
