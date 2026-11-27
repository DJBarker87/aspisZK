import AspisRR147Bounds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148
open Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (touched)
attribute [local instance] Classical.propDecidable
variable {I A O R : Type} [DecidableEq I]

/-- Carrier-oblivious observations on BOTH non-Alias runs. Compare two honest runs
with only designated carrier inputs changed. No suffix, Hit or probability occurs; Alias is the structural
renewal-collision test from round 146. In addition to the round-141 observations, retain ORIGINAL modes.
A designated tape carrier MUST actually be consumed, never a discarded slot. -/
def AddressOnlyOffAlias {C K : Type} (coins : Set C) (slots : Set Nat)
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O) : Prop :=
  (∀ c d u v, Round141.SameRest coins slots c d u v →
    ¬Round146.Alias S H u (p c) → ¬Round146.Alias S H v (p d) →
    let r := run S H u (p c)
    let s := run S H v (p d)
    r.2 = s.2 ∧ r.1.length = s.1.length ∧
    r.1.map (fun x => decide (S x.1)) = s.1.map (fun x => decide (S x.1)) ∧
    (∀ j, j ∉ slots → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd) ∧
    (trace S H u (p c) (fun _ => none) 0).map Prod.fst =
      (trace S H v (p d) (fun _ => none) 0).map Prod.fst) ∧
  (∀ c u j, j ∈ slots →
    ((trace S H u (p c) (fun _ => none) 0)[j]?).map Prod.snd = some true)


theorem addressOnly_implies_offAlias {C K : Type} (coins : Set C) (slots : Set Nat)
    (S : I → Prop) (H : I → A) (p : (C → K) → Round146.Code I A O)
    (h : AddressOnly coins slots S H p) : AddressOnlyOffAlias coins slots S H p :=
  ⟨fun c d u v rest _ _ => h.1 c d u v rest, h.2⟩

/-- Choose one safe representative when one exists. The empty safe fibre
has no event mass; it need not have a safe completion. -/
def representative {X : Type} [Nonempty X] (safe : X → Prop) : X :=
  if h : ∃ x, safe x then Classical.choose h else Classical.choice inferInstance

theorem representative_safe {X : Type} [Nonempty X] (safe : X → Prop)
    (x : X) (hx : safe x) : safe (representative safe) := by
  have h : ∃ x, safe x := ⟨x,hx⟩
  simp only [representative,dif_pos h]
  exact Classical.choose_spec h

#print axioms addressOnly_implies_offAlias
#print axioms representative_safe
end AspisRR.Round148
