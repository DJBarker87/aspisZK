import Ranges
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev Hashes := Slice Seed
def Prefix (a b : Hashes) (i : Usize) :=
  a.val.length = b.val.length ∧ ∀ j < i.val, a.val[j]? = b.val[j]?

theorem overwrite (a b : Hashes) (i : Usize) (x : Seed) (rel : Prefix a b i)
    (lt : i.val < a.val.length) :
    ∃ u v, Slice.update a i x = .ok u ∧ Slice.update b i x = .ok v ∧
      u.val.length = a.val.length ∧ Prefix u v (inc i) := by
  have len := rel.1
  have lt' : i.val < b.val.length := by omega
  have next := number i a.len lt
  unfold Slice.update
  rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt']
  refine ⟨_,_,rfl,rfl,by simp [Slice.from_val],by simp [Slice.from_val,len],?_⟩
  intro j hj
  simp only [Slice.from_val,List.getElem?_set]
  by_cases e : j = i.val
  · subst j; simp [lt,lt']
  simp [Ne.symm e,rel.2 j (by omega)]

theorem fill (start : Usize) (n : Nat) (i stop : Usize) (a b : Hashes)
    (salt : Array U8 36#usize) (msg : Array U8 194#usize)
    (steps : i.val+n = stop.val) (len : a.val.length = stop.val) (rel : Prefix a b i) :
    Sim Eq (hash_folded_inactive_g_batch_loop ⟨i,stop⟩ start a salt msg)
      (hash_folded_inactive_g_batch_loop ⟨i,stop⟩ start b salt msg) := by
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
    unfold hash_folded_inactive_g_batch_loop
    conv => arg 2; rw [loop.eq_1]
    conv => arg 3; rw [loop.eq_1]
    simp only [hash_folded_inactive_g_batch_loop.body,more i stop lt,uncurry,bind_ok,
      lift,Std.bind_assoc]
    apply same
    rintro ⟨_,s⟩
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
    simpa only [hash_folded_inactive_g_batch_loop,hash_folded_inactive_g_batch_loop.body,
      uncurry,bind_ok,lift,Std.bind_assoc] using ih _ _ _ s (back text) (by omega) (lu.trans len) r

theorem inactiveHash (seed : Seed) (start : Usize) (a b : Hashes)
    (len : a.val.length = b.val.length) :
    Sim Eq (hash_folded_inactive_g_batch seed start a)
      (hash_folded_inactive_g_batch seed start b) := by
  have eq : b.len = a.len := UScalar.val_eq_imp _ _ len.symm
  simp only [hash_folded_inactive_g_batch,lift,bind_ok,eq]
  apply same
  rintro ⟨_,back⟩
  apply same
  intro
  apply same
  intro
  apply same
  intro
  exact fill _ a.val.length _ _ _ _ _ _ (Nat.zero_add _) rfl ⟨len,by simp⟩

#print axioms inactiveHash
end V2.ClientProof.Interval
