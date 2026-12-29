import nkwallet.join.Coins14NK
import nkwallet.join.BirthdayNK
noncomputable section
namespace V2.SimSound3.NK
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem yes_le_one (p : PMF Bool) : yes p ≤ 1 := by
  unfold yes
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p true)).trans (by simp)

theorem bind_uniform_equiv {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → PMF V) :
    (uniformOfFintype A).bind (fun a => f (e a)) = (uniformOfFintype B).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem uniform_prod_bind {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → PMF V) :
    (uniformOfFintype A).bind (fun a => (uniformOfFintype B).bind (fun b => f (a, b))) =
      (uniformOfFintype (A × B)).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc]

end V2.SimSound3.NK
end

noncomputable section
namespace V2.Coupling.NK.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3 SimSound3.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {n : ℕ}

abbrev Masters (n : ℕ) := Fin n → Digest
abbrev Slots (n : ℕ) := Fin n × Fin 8
abbrev Later (n : ℕ) := Fin n × Fin 7

def splice : (Masters n × (Later n → Digest)) ≃ (Slots n → Digest) where
  toFun p a := Fin.cases (p.1 a.1) (fun i => p.2 (a.1,i)) a.2
  invFun u := (fun j => u (j,0),fun a => u (a.1,a.2.succ))
  left_inv p := by ext <;> simp
  right_inv u := by
    funext ⟨j,i⟩
    cases i using Fin.cases <;> simp

def slotsOf (H : MultiRho3.Hash) (s : Masters n) (a : Slots n) :=
  MultiRho3.attemptSeed H (s a.1) a.2

def Covers (S : Finset Bytes) := ∀ s i, Coupling.NK.retryKey s (Fin.succ (n := 7) i) ∈ S

private theorem enlarge {A : Type} [Fintype A] (g : A → Bytes) (D : Finset Bytes) :
    ∃ S : Finset Bytes, D ⊆ S ∧ ∀ a, g a ∈ S :=
  ⟨D ∪ Finset.univ.image g,Finset.subset_union_left,fun a =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩)⟩

theorem available (D : Finset Bytes) : ∃ S, D ⊆ S ∧ Covers S := by
  obtain ⟨S,h,k⟩ := enlarge (fun p : Digest × Fin 7 => Coupling.NK.retryKey p.1 p.2.succ) D
  exact ⟨S,h,fun s i => k (s,i)⟩

variable (S : Finset Bytes) (inc : Covers S)

include inc in
theorem retryProjection (s : Masters n) (hs : Function.Injective s)
    {V : Type} (k : (Slots n → Digest) → PMF V) :
    ((uniformOfFintype (Table S)).bind fun t => k (slotsOf (Deferred.oracle S start t) s)) =
      (uniformOfFintype (Later n → Digest)).bind fun u => k (splice (s,u)) := by
  let f : Later n → ↥S := fun a => ⟨Coupling.NK.retryKey (s a.1) a.2.succ,
    inc (s a.1) a.2⟩
  have inj : Function.Injective f := by
    rintro ⟨j,i⟩ ⟨l,m⟩ e
    have eq := congrArg Subtype.val e
    change Coupling.NK.retryKey (s j) i.succ = Coupling.NK.retryKey (s l) m.succ at eq
    have ej := congrArg (fun b => digest b Forest.Derivation.retry.length) eq
    simp only [Coupling.NK.retryKey,Forest.recover] at ej
    have ei := congrArg List.getLast? eq
    simp [Coupling.NK.retryKey] at ei
    have small : ∀ a b : Fin 7, UInt8.ofNat a.val = UInt8.ofNat b.val → a = b := by decide
    exact Prod.ext (hs ej) (small i m ei)
  refine Eq.trans ?_ (Wire.projection f inj (fun u => k (splice (s,u))))
  apply congrArg (PMF.bind _)
  funext t
  apply congrArg k
  funext ⟨j,i⟩
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have mem := (f (j,i)).property
    change Coupling.NK.retryKey (s j) i.succ ∈ S at mem
    simp only [slotsOf,attemptSeed,Fin.succ_ne_zero,ite_false]
    change Deferred.oracle S start t (Coupling.NK.retryKey (s j) i.succ) = _
    rw [Deferred.oracle,dite_eq_left mem]
    rfl

def flag {A : Type} (P : A → Prop) (a : A) : PMF Bool := PMF.pure (decide (P a))

theorem chanceFlag {A : Type} [Fintype A] (p : PMF A) (P : A → Prop) :
    chance p P = yes (p.bind (flag P)) := by
  rw [yes_bind,chance]
  apply congrArg (avg p)
  funext a
  by_cases h : P a <;> simp [flag,yes,h]

/- Only the event has the independent-vector probability. Repeated masters
give equal retry inputs and already force the event. -/
include inc in
theorem allAttempts (old : Finset Digest) (n : ℕ) :
    chance (coins S n) (fun z => ¬clearSeeds old (slotsOf (Deferred.oracle S start z.1) z.2)) =
      birthday old.card (8*n) := by
  have card : Fintype.card (Slots n) = 8*n := by simp [Slots,mul_comm]
  rw [← card,← exactBirthday (Slots n) old,chanceFlag,chanceFlag]
  apply congrArg yes
  let k := flag (fun u : Slots n → Digest => ¬clearSeeds old u)
  rw [← bind_uniform_equiv splice k,← uniform_prod_bind]
  simp only [coins,PMF.bind_bind,PMF.pure_bind]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext s
  by_cases hs : Function.Injective s
  · exact retryProjection S inc s hs k
  have bad (u : Slots n → Digest) (e : ∀ j, u (j,0) = s j) : k u = PMF.pure true := by
    have no : ¬ clearSeeds old u := fun h => hs fun i j eq =>
      congrArg Prod.fst (h.1 ((e i).trans (eq.trans (e j).symm)))
    simp [k,flag,no]
  change ((uniformOfFintype (Table S)).bind fun t => k (slotsOf (Deferred.oracle S start t) s)) =
    (uniformOfFintype (Later n → Digest)).bind fun u => k (splice (s,u))
  simp only [fun t => bad (slotsOf (Deferred.oracle S start t) s) (fun _ => rfl),
    fun u => bad (splice (s,u)) (fun _ => rfl),PMF.bind_const]

#print axioms retryProjection
#print axioms allAttempts
end V2.Coupling.NK.R3
