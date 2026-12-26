import Priv.P12.Interface

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
attribute [local irreducible] gather
variable {V : Type} {n r a : ℕ}

def scope : {n r : ℕ} → Game V n r → Finset Bytes
  | _,_,.done _ => ∅
  | _,_,.ask k t => insert k (gather fun z => scope (t z))
  | _,_,.pay b _ _ t => gather fun w : AllWords =>
      (gather fun i => {(b.input i w).getD []}) ∪ scope (t (b.emit w))

def agree (R : Finset Bytes) (h g : CacheAt a) :=
  h.prior = g.prior ∧ (∀ j, h.prior j ∈ R) ∧ ∀ k ∈ R, h.base k = g.base k

theorem equalAnswers (R : Finset Bytes) (h g : CacheAt a) (ok : agree R h g)
    (b : Secret.Batch Bytes Coins radix internal Group) (w : AllWords) :
    Secret.answers h b w = Secret.answers g b w := by
  have seed : initial h = initial g := by
    funext k
    rw [initial,initial,← ok.1]
    split
    next hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [ok.2.2 _ (ok.2.1 j)]
    · rfl
  have same (m : ℕ) : Lazy.run h b.toProgram w m = Lazy.run g b.toProgram w m := by
    induction m with
    | zero => rw [Lazy.run,Lazy.run,seed]
    | succ m ih => rw [Lazy.run,Lazy.run,ih]
  exact same _

theorem localReal (R : Finset Bytes) (t : Game V n r) (h g : CacheAt a)
    (ok : agree R h g) (all : scope t ⊆ R) :
    Secret.real [] t h = Secret.real [] t g := by
  induction t generalizing a with
  | done => rfl
  | ask k t ih =>
    rw [scope,Finset.insert_subset_iff] at all
    rw [Secret.real,Secret.real,ok.2.2 _ all.1]
    apply ih
    · refine ⟨by simp only [ok.1],?_,ok.2.2⟩
      intro j
      cases j using Fin.cases with
      | zero => exact all.1
      | succ j => exact ok.2.1 j
    exact fun j hj => all.2 (belongs (fun z => scope (t z)) _ j hj)
  | pay b sim law t ih =>
    rw [scope] at all
    rw [Secret.real,Secret.real]
    apply congrArg
    funext w
    have eq := equalAnswers R h g ok b w
    rw [eq]
    have sub : (gather fun i => {(b.input i (Secret.answers g b w).1).getD []}) ∪
        scope (t (b.emit (Secret.answers g b w).1)) ⊆ R := by
      intro j hj
      exact all (belongs _ (Secret.answers g b w).1 j hj)
    apply ih
    · refine ⟨by simp only [Secret.resume,eq,ok.1],?_,?_⟩
      · intro j
        cases j using Fin.addCases with
        | left i => simpa only [Secret.resume,Fin.append_left] using ok.2.1 i
        | right i =>
          simp only [Secret.resume,Fin.append_right,eq]
          apply sub
          apply Finset.mem_union_left
          apply belongs _ i
          exact Finset.mem_singleton_self _
      · intro k hk
        simp only [Secret.resume,Secret.extended,eq,ok.2.2 k hk]
    exact fun j hj => sub (Finset.mem_union_right _ hj)

#print axioms equalAnswers
#print axioms localReal
end V2.ZK.Campaign.Seeded.Online.Wire
