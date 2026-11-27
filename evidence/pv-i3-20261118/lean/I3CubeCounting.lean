import I3MLEBoolean
noncomputable section
open scoped BigOperators
namespace I3

theorem periodic_sum {G : Type*} [AddCommMonoid G] (F : Nat → G) (hF : ∀ a, F (a+4)=F a) (m : Nat) :
    ∑ a ∈ Finset.range (4*m), F a=m • ∑ a ∈ Finset.range 4, F a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : 4*(m+1)=4*m+4 := by ring
    rw [he,Finset.sum_range_add,ih,succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hper : ∀ k, F (4*k+b)=F b := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have : 4*(k+1)+b=(4*k+b)+4 := by ring
        rw [this,hF,ihk]
    exact hper m

/-- Counting over the first round's 512 suffix assignments: the two low coordinates each take
both Boolean values 256 times. -/
theorem extra_counting {A G : Type*} [Zero A] [One A] [AddCommGroup G] (s0 s1 : A → G) :
    ∑ a ∈ Finset.range 512, (s0 (if (a/2)%2=0 then 0 else 1)+s1 (if a%2=0 then 0 else 1))=
      (128:Nat) • (2 • (s0 0+s0 1)+2 • (s1 0+s1 1)) := by
  have h := periodic_sum (fun a => s0 (if (a/2)%2=0 then 0 else 1)+s1 (if a%2=0 then 0 else 1)) (by
    intro a
    have h1 : (a+4)/2%2=a/2%2 := by omega
    have h2 : (a+4)%2=a%2 := by omega
    simp only [h1,h2]) 128
  rw [show 4*128=512 by norm_num] at h
  have hs : ∑ a ∈ Finset.range 4, (s0 (if (a/2)%2=0 then 0 else 1)+s1 (if a%2=0 then 0 else 1))=
      2 • (s0 0+s0 1)+2 • (s1 0+s1 1) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num <;> abel
  rw [h,hs]

#print axioms periodic_sum
#print axioms extra_counting
end I3
