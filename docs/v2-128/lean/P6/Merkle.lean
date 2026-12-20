import P6.Pivot
import P5.Lookup
import P4.Paths

namespace V2.Sound.RO.Metered
open IOP Dense.Metered
variable {P X B E K : Type} (r : Root P X)

def leaf (z : P) (bs : List Bool) :=
  let t := descend r.pre r.digest bs
  (t.1.getD z,t.2)

variable (layout : Layout B E K P) (roots : Roots P X)

def collect : Leaves P × ℕ :=
  let a := grid fun i : Line₁ => leaf roots.first layout.zero (layout.path i)
  let b := grid fun i : Line₁ => leaf roots.second layout.zero (layout.path i)
  let c := tab fun i : Line₂ => leaf roots.folded layout.zero (layout.foldedPath i)
  (⟨a.1,b.1,c.1⟩,a.2+b.2+c.2)

def comparisons (roots : Roots P X) :=
  22*(2097152*(roots.first.pre.length+roots.second.pre.length)+524288*roots.folded.pre.length)

theorem count : (collect layout roots).2 ≤ comparisons roots := by
  have h (s : Root P X) (i : Line₁) :
      (leaf s layout.zero (layout.path i)).2 ≤ 22*s.pre.length := by
    simpa only [leaf,layout.height] using cost s.pre s.digest (layout.path i)
  have g (i : Line₂) :
      (leaf roots.folded layout.zero (layout.foldedPath i)).2 ≤ 22*roots.folded.pre.length := by
    simpa only [leaf,layout.foldedHeight] using
      cost roots.folded.pre roots.folded.digest (layout.foldedPath i)
  simp only [collect,gridSpec,tabSpec]
  apply (Nat.add_le_add (Nat.add_le_add
    (Finset.sum_le_sum (fun i _ => h roots.first i))
    (Finset.sum_le_sum (fun i _ => h roots.second i)))
    (Finset.sum_le_sum (fun i _ => g i))).trans
  simp [comparisons]
  omega

variable [Field B] [Field E] [Field K] (D : Geometry B E K) (m : Finset E)
  [Nonempty (Outside m)] [Fintype E] [Fintype K] (w : Coins D m)

theorem collects {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    {leaves : Leaves P} (auth : Paths D m w layout roots leaves l) :
    (collect layout roots).1 = complete layout roots := by
  simp only [collect,gridSpec,tabSpec,complete,leaf,Root.value,
    lookup (prior_clean ok auth.first).1,lookup (prior_clean ok auth.second).1,
    lookup (prior_clean ok auth.folded).1]

#print axioms count
#print axioms collects
end V2.Sound.RO.Metered
