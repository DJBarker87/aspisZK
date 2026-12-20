import P5.Rows
import P5.Lazy
import P5.Packing

noncomputable section
namespace V2.ZK.Campaign.Deferred
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 2048

/-- R can contain the union of all keys of a finite adaptive experiment.
Repeated reads and keys outside R never draw new random words. -/
abbrev Store := Bytes → Option Digest
abbrev Table (R : Finset Bytes) := ↥R → Digest

variable {V : Type} (R : Finset Bytes) (h : Store)
def oracle (t : Table R) (k : Bytes) :=
  (h k).getD (if a : k ∈ R then t ⟨k,a⟩ else 0)
def response (k : Bytes) (z : Digest) := (h k).getD (if k ∈ R then z else 0)
def save (k : Bytes) (z : Digest) : Store := Function.update h k (some (response R h k z))

theorem replace {I : Type} [Fintype I] [DecidableEq I] (i : I) (k : (I → Digest) → PMF V) :
    (uniformOfFintype (I → Digest)).bind k =
      (uniformOfFintype Digest).bind fun z =>
        (uniformOfFintype (I → Digest)).bind fun t => k (Function.update t i z) := by
  let e := Equiv.piSplitAt i (fun _ => Digest)
  conv_lhs => rw [split e]
  apply congrArg (PMF.bind _)
  funext z
  rw [split e (fun t => k (Function.update t i z))]
  have eq (v : Digest) (u : {j : I // j ≠ i} → Digest) :
      Function.update (e.symm (v,u)) i z = e.symm (z,u) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [e,Equiv.piSplitAt]
    simp [e,Equiv.piSplitAt,hj]
  simp only [eq,bind_const]

theorem read (k : Bytes) (f : Digest → (Bytes → Digest) → PMF V) :
    ((uniformOfFintype (Table R)).bind fun t => f (oracle R h t k) (oracle R h t)) =
      (uniformOfFintype Digest).bind fun z =>
        (uniformOfFintype (Table R)).bind fun t =>
          f (response R h k z) (oracle R (save R h k z) t) := by
  by_cases hk : k ∈ R
  · let i : ↥R := ⟨k,hk⟩
    refine (replace i (fun t => f (oracle R h t k) (oracle R h t))).trans ?_
    apply congrArg (PMF.bind _)
    funext z
    apply congrArg (PMF.bind _)
    funext t
    have first : oracle R h (Function.update t i z) k = response R h k z := by
      simp [oracle,response,hk,i]
    rw [first]
    apply congrArg
    funext j
    by_cases hj : j = k
    · subst j
      rw [first]
      simp [oracle,save]
    simp only [oracle,save,Function.update_of_ne hj]
    split
    · rw [Function.update_of_ne (show (⟨j,by assumption⟩ : ↥R) ≠ i from
          fun a => hj (congrArg Subtype.val a))]
    · rfl
  · have eq (t : Table R) (z : Digest) : oracle R (save R h k z) t = oracle R h t := by
      funext j
      by_cases hj : j = k
      · subst j; simp [oracle,save,response,hk]
      simp only [oracle,save,Function.update_of_ne hj]
    simp only [eq,response,if_neg hk,bind_const]
    apply congrArg (PMF.bind _)
    funext t
    simp only [oracle,dif_neg hk]

#print axioms replace
#print axioms read
end V2.ZK.Campaign.Deferred
