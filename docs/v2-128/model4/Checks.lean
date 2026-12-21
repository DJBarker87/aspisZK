import model4.Public
import Priv3.Cells
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem publicValid : Payment.validPublic pay := by
  have carryOne : Payment.carry stmt = 1 := by decide
  refine ⟨⟨?_,?_,by decide,⟨fun h => absurd h (by decide),?_⟩,
    fun _ => ⟨by decide,by decide,?_⟩⟩,
    ⟨rfl,rfl,rfl,by decide,rfl,fun j hj hne => ?_⟩,
    ⟨by decide,fun h => absurd h (by decide),fun j hj h => ?_⟩,
    ⟨by decide,fun h => absurd h (by decide),fun j hj h => ?_⟩⟩
  all_goals try exact fun eq => absurd (congrFun eq 0) (by decide)
  · change j ≠ Payment.carry stmt at hne
    rw [carryOne] at hne
    change pay.after j = if j < Payment.carry stmt ∨ (5 : ℕ).testBit j = false then emptyAt j else pay.frontier j
    rw [carryOne]
    by_cases h0 : j = 0
    · subst j; rfl
    by_cases h2 : j = 2
    · subst j; rfl
    simp [pay,hne,h0,h2]
  · have h0 : j ≠ 0 := by rintro rfl; exact absurd h (by decide)
    have h2 : j ≠ 2 := by rintro rfl; exact absurd h (by decide)
    simp [pay,h0,h2]
  · have h1 : j ≠ 1 := by rintro rfl; exact absurd h (by decide)
    have h2 : j ≠ 2 := by rintro rfl; exact absurd h (by decide)
    simp [pay,h1,h2]

def value (r c : ℕ) := (table r).getD c 0

def covers (w : Witness M) := ∀ r < 1023, ∀ c < 27,
  cell (ordered V2.Sound.Geom.v2Geometry w) r c = algebraMap M F (raw table r c)

variable {w : Witness M}
local notation "A" => ordered V2.Sound.Geom.v2Geometry w

theorem readCell (ok : ∀ b < 57, certified table b) (h : covers w)
    {r c : ℕ} (hr : r < 1023) (hb : boundary r) (hc : c < 24) :
    cell A r c = algebraMap M F (value r c : M) := by
  rw [h r hr c (by omega), atBoundary table ok hb hc]
  rfl

def matchesLink (i : Link3) : Prop :=
  let a := (Pin3.edge i).src
  let b := (Pin3.edge i).dst
  Pin3.enabled stmt i = true →
    i.val ≠ 135 ∧ i.val ≠ 136 ∧ a.width = b.width ∧
    a.r < 1023 ∧ b.r < 1023 ∧ boundary a.r ∧ boundary b.r ∧
    ∀ k : Fin a.width, a.start+k.val < 24 ∧ b.start+k.val < 24 ∧
      value a.r (a.start+k.val) = value b.r (b.start+k.val)

instance decBoundary (r : ℕ) : Decidable (boundary r) := by unfold boundary; infer_instance
instance decMatches (i : Link3) : Decidable (matchesLink i) := by
  unfold matchesLink; dsimp only; infer_instance

theorem linksOf (ok : ∀ b < 57, certified table b) (h : covers w)
    (matchesAll : ∀ i, matchesLink i) (i : Link3)
    (hi : i ∈ (Pin3.links stmt A).enabled) :
    (Pin3.links stmt A).src i = (Pin3.links stmt A).dst i := by
  obtain ⟨p,q,width,ha,hb,ba,bb,eq⟩ := matchesAll i (Finset.mem_filter.mp hi).2
  change Pin3.pattern A i (Pin3.edge i).src = Pin3.pattern A i (Pin3.edge i).dst
  unfold Pin3.pattern
  rw [← width]
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨la,lb,e⟩ := eq ⟨j,Finset.mem_range.mp hj⟩
  dsimp only at la lb e
  rw [readCell ok h ha ba la,readCell ok h hb bb lb,e]
  simp [Pin3.offset,p,q]

#print axioms publicValid
#print axioms linksOf
end V2Model.Withdrawal
