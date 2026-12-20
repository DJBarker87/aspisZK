import P8.RoundDegree

noncomputable section
namespace V2.Sound.IOP.Payment.Degree
open scoped Classical V2.Sound.Concrete

variable {z y x : F → State} {m : ℕ}

theorem branch {a b : F → F} (c : Prop) [Decidable c] (ha : Degree m a) (hb : Degree m b) :
    Degree m (fun t => if c then a t else b t) := by
  by_cases h : c
  · simpa only [if_pos h] using ha
  · simpa only [if_neg h] using hb

theorem binaryD (h : Vector 10 z) : Degree 10 (fun t => binaryValue (z t)) :=
  sum _ fun i => scale _ (h i.val)

theorem bitsD (h : Vector 10 z) (j : ℕ) : Degree 20 (fun t => bits (z t) j) :=
  branch _ (((h j).pow 2).sub ((h j).weaken (by decide))) (const 0)

theorem amountD (a : Vector 10 z) (b : Vector 10 y) (c : Vector 10 x) (j : ℕ) :
    Degree 20 (fun t => amount (z t) (y t) (x t) j) := by
  have v : Vector 10 (fun t k => if k < 10 then z t k else
      if k < 20 then y t (k-10) else x t (k-20)) :=
    fun k => branch _ (a k) (branch _ (b _) (c _))
  exact branch _ (((a 10).sub (binaryD v)).weaken (by decide))
    (branch _ ((b 10).weaken (by decide : 10 ≤ 20))
      (branch _ ((c 10).weaken (by decide)) (bitsD v j)))

theorem conservationD (s : Statement) (a : Vector 10 z) (b : Vector 10 y) (j : ℕ) :
    Degree 20 (fun t => conservation s (z t) (y t) j) := by
  have v : Vector 10 (fun t k => if k < 16 then z t (3+k) else y t (k-14)) :=
    fun k => branch _ (a _) (b _)
  exact branch _ (((a 2).sub (binaryD v)).weaken (by decide))
    (branch _ ((((a 0).sub (a 1)).sub (a 2)).weaken (by decide : 10 ≤ 20))
      (branch _ ((((b 0).sub (b 1)).sub (const _)).weaken (by decide)) (bitsD v j)))

theorem paymentD (s : Statement) (r : ℕ) (a : Vector 10 z) (b : Vector 10 y)
    (c : Vector 10 x) : Vector 20 (fun t => payment s r (z t) (y t) (x t)) := by
  have aa := widen a (by decide : 10 ≤ 20)
  have occ (j) : Degree 20 (fun t => occupancy s r (z t) j) := by
    unfold occupancy
    exact branch _ ((a 0).mul ((a 0).sub (const 1)))
      (branch _ (((a 11).mul (a 1)).sub (aa 0))
        (branch _ (((const 1).sub (a 0)).mul (a _))
        (branch _ (branch _ ((a 12).mul ((const 1).sub (a 0)))
          ((aa 0).sub (const _))) (const 0))))
  have pat (j) : Degree 20 (fun t => path (z t) (y t) j) :=
    branch _ ((a 0).mul ((a 0).sub (const 1)))
      (branch _ (((const 1).sub (a 0)).mul ((b _).sub (a _)))
        (branch _ ((a 0).mul ((b _).sub (a _))) (const 0)))
  have init (j) : Degree 20 (fun t => initial s (r/16) (z t) j) := by
    unfold initial
    exact branch _ (branch _ (const 0) ((aa j).sub (const _)))
      (branch _ ((aa j).sub (const _)) (const 0))
  have dig (k) : Degree 20 (fun t => digests s r (z t) k) := by
    unfold digests
    dsimp only
    repeat first | apply branch | apply add | apply sub | exact aa _ | exact const _
  have sc (k) : Degree 20 (fun t => scalar s r (z t) k) := by
    unfold scalar
    repeat first | apply branch | apply sub | exact aa _ | exact const _
  intro j
  dsimp only [payment]
  apply branch
  · exact branch _ (occ _) (branch _ (init _) (const 0))
  apply branch
  · exact branch _ (aa _) (branch _ (pat _) (const 0))
  apply branch
  · exact branch _ (amountD a b c _) (branch _ (conservationD s a b _) (const 0))
  split
  · exact dig _
  · exact sc _

#print axioms paymentD
end V2.Sound.IOP.Payment.Degree
