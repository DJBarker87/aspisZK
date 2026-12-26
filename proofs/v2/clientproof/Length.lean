import Reassemble
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

private theorem grows {S : Type} {run : Run S} {one} (it : Iterates run one)
    (length : S → Nat) (stride : Nat)
    (each : ∀ i x y, one i x = .ok y → length y = length x + stride)
    (a b : Usize) (le : a.val ≤ b.val) (x y : S) (h : run a b x = .ok y) :
    length y = length x + (b.val-a.val)*stride := by
  generalize diff : b.val - a.val = n
  induction n generalizing a x with
  | zero =>
    have eq := UScalar.val_eq_imp a b (by omega)
    rw [eq,it.empty] at h
    cases Result.ok_injective h
    simp
  | succ n ih =>
    have lt : a.val < b.val := by omega
    rw [it.next a b lt] at h
    obtain ⟨s,hs,tail⟩ := returned h
    have next := number a b lt
    rw [ih (inc a) (by omega) s tail (by omega),each a x s hs,Nat.succ_mul]
    omega

theorem rootLength (out : Output) (root : Seed) (v : Output)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out root.to_slice = .ok v) :
    v.val.length = out.val.length + 32 := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨a,_,h⟩ := returned h
    cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val,a.property,Array.to_slice,root.property]
  · simp at h

theorem innerLength (i : Usize) (v t : Roots) (o : Output) (units : Usize)
    (z : Roots × Output) (h : innerRun i v 0#usize units (t,o) = .ok z) :
    z.2.val.length = o.val.length + units.val*32 := by
  suffices ∀ j x y, innerStep i v j x = .ok y → y.2.val.length = x.2.val.length + 32 by
    exact grows (innerIter i v) (fun u => u.2.val.length) 32 this 0#usize units (Nat.zero_le _) _ _ h
  rintro j ⟨a,b⟩ y ok
  simp only [innerStep,lift,bind_ok,uncurry] at ok
  iterate 3
    obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨w,hw,ok⟩ := returned ok
  cases Result.ok_injective ok
  exact rootLength _ _ _ hw

theorem c1Length (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack 8#usize) (n1 units : Usize)
    (a b : Usize) (le : a.val ≤ b.val) (x y : Block)
    (h : c1Run i n v seed job n1 units a b x = .ok y) :
    y.2.2.2.2.2.2.val.length = x.2.2.2.2.2.2.val.length + (b.val-a.val)*(units.val*32) := by
  apply grows (c1Iter ..) (fun u => u.2.2.2.2.2.2.val.length) (units.val*32) _ a b le x y h
  rintro j ⟨d,u,c,s,l,r,o⟩ z ok
  simp only [c1Step,lift,bind_ok,uncurry] at ok
  obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨w,hw,ok⟩ := returned ok
  cases Result.ok_injective ok
  exact innerLength i _ r o units w hw

theorem c2Length (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack 3#usize) (n1 units : Usize)
    (a b : Usize) (le : a.val ≤ b.val) (x y : Block)
    (h : c2Run i n v seed job n1 units a b x = .ok y) :
    y.2.2.2.2.2.2.val.length = x.2.2.2.2.2.2.val.length + (b.val-a.val)*(units.val*32) := by
  apply grows (c2Iter ..) (fun u => u.2.2.2.2.2.2.val.length) (units.val*32) _ a b le x y h
  rintro j ⟨d,u,c,s,l,r,o⟩ z ok
  simp only [c2Step,lift,bind_ok,uncurry] at ok
  obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨w,hw,ok⟩ := returned ok
  cases Result.ok_injective ok
  exact innerLength i _ r o units w hw

theorem foldedLength (seed : Seed) (job : Array (Array speed_kernels.m31_simd.M31x4 256#usize) 3#usize)
    (active : Usize) (a b : Usize) (le : a.val ≤ b.val) (x y : WorkerScratch24 × Output)
    (h : foldedRun seed job active a b x = .ok y) :
    y.2.val.length = x.2.val.length + (b.val-a.val)*32 := by
  apply grows (foldedIter ..) (fun u => u.2.val.length) 32 _ a b le x y h
  rintro j ⟨ws,o⟩ z ok
  simp only [foldedStep,lift,bind_ok,uncurry] at ok
  iterate 2
    obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨w,hw,ok⟩ := returned ok
  cases Result.ok_injective ok
  exact rootLength _ _ _ hw

#print axioms c1Length
#print axioms c2Length
#print axioms foldedLength
end V2.ClientProof.Interval
