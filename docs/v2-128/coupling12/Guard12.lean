import Priv3.Priv.P11.Leaves
import Priv3.Priv.P11.Guard

noncomputable section
namespace V2.ZK3.StrictRank
open Sound Sound.RO Honest Concrete
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace Columns
abbrev Obs := Fin 119 → M
variable (p : Points)
def raw (j : ℕ) : Obs := fun i => baseEntry p i.val j
def adjust (j : ℕ) : Obs := raw p j - if inactive j then raw p 1023 else 0
def span := Submodule.span M {x : Obs | ∃ r < 1023, x = adjust p (Concrete.row r)}
def allowed (c : Fin 27) := Submodule.span M {x : Obs | ∃ r < 1023,
  27 - width (r / 16) (r % 16) ≤ c.val ∧ x = adjust p (Concrete.row r)}
def passes := ∀ c, Module.finrank M (allowed p c) = Module.finrank M (span p)
end Columns

variable (e : Fin orderF ≃ F) (node : Line₁ → M)
local notation "d" => Trial.model e node
local notation "pt" => Trial.pointsOf e node
def rank12 (i : Trial.Pool) :=
  Module.finrank M (LinearMap.range (d i).pub.trace) = Module.finrank M (LinearMap.range (d i).full) ∨
    Columns.passes (pt (Trial.remaining i))

def check12 (i : Trial.Pool) : Reason ⊕ Option Trial.Pool :=
  let t := d i
  if t.circle = none then .inl .circle
  else if t.scan = none then .inr none
  else if basis e i ∧ four t.joint then
    if rank12 e node i then .inr (some i) else .inl .trace
  else .inl .joint

attribute [local irreducible] Concrete.blocks Trial.pointsOf basis four
theorem publishes12 (i j : Trial.Pool) :
    check12 e node i = .inr (some j) ↔
      ((d i).circle ≠ none ∧ (d i).scan ≠ none ∧ rank12 e node i ∧ (d i).joint.Pass) ∧
      basis e i ∧ four (d i).joint ∧ i = j := by
  have old (h : four (d i).joint) : (d i).joint.Pass :=
    joint _ h (Concrete.joint_strict (pt (Trial.remaining i)))
  simp only [check12]
  split_ifs <;> simp <;> tauto

theorem inclusion12 (i : Trial.Pool) (h : check e node i = .inr (some i)) :
    check12 e node i = .inr (some i) := by
  obtain ⟨⟨c,s,r,j⟩,b,f,_⟩ := (publishes _ _ _ _).mp h
  exact (publishes12 _ _ _ _).mpr ⟨⟨c,s,Or.inl r,j⟩,b,f,rfl⟩

theorem failure12 (μ : PMF Trial.Pool) :
    chance μ (fun i => check12 e node i ≠ .inr (some i)) ≤
      chance μ (fun i => check e node i ≠ .inr (some i)) := by
  unfold chance avg
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h : check e node i = .inr (some i)
  · simp [h,inclusion12 e node i h]
  · simp [h]
    split <;> norm_num

#print axioms inclusion12
#print axioms failure12
end V2.ZK3.StrictRank
