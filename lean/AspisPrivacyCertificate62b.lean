import AspisPrivacyCertificate58eP
import ComposeFinalWr
import ComposeReadback47P

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The decoder reads only the replay pairs carried by the call output. -/
def outputReads62 {Pi : Type} : Observation31 (Pi × List (Bytes × State)) → List (Bytes × State)
  | .inl _ => []
  | .inr none => []
  | .inr (some (_, o)) => o.2

def det62 {Pi : Type} (S : Bytes → Prop)
    (o : Observation31 (Pi × List (Bytes × State))) : Bytes → Option State :=
  detOfLog39 S (outputReads62 o)

/-- ADDED named premise `consistent_added` excludes conflicting duplicate answers. -/
theorem detOfLog_mem62 {I B : Type} (S : I → Prop) (l : List (I × B))
    (consistent_added : ∀ e ∈ l, ∀ f ∈ l, e.1 = f.1 → e.2 = f.2)
    (a : I) (b : B) : detOfLog39 S l a = some b ↔ ¬S a ∧ (a,b) ∈ l := by
  constructor
  · exact detOfLog_some39
  · rintro ⟨hs,hm⟩
    cases hd : detOfLog39 S l a with
    | none =>
      have hn := detOfLog_none39.mp hd
      rcases hn with hn | hn
      · exact (hs hn).elim
      · exact (hn (a,b) hm rfl).elim
    | some c =>
      have hc := (detOfLog_some39 hd).2
      have eq := consistent_added (a,c) hc (a,b) hm rfl
      exact congrArg some eq

/-- ADDED named premises: consistency on both lists and equality of pair membership.
Order and repeated pairs need no separate premise. -/
theorem detOfLog_ext62 {I B : Type} (S : I → Prop) (l r : List (I × B))
    (left_added : ∀ e ∈ l, ∀ f ∈ l, e.1 = f.1 → e.2 = f.2)
    (right_added : ∀ e ∈ r, ∀ f ∈ r, e.1 = f.1 → e.2 = f.2)
    (members_added : ∀ e, e ∈ l ↔ e ∈ r) : detOfLog39 S l = detOfLog39 S r := by
  funext a
  cases hl : detOfLog39 S l a with
  | none =>
    cases hr : detOfLog39 S r a with
    | none => rfl
    | some b =>
      have h := (detOfLog_mem62 S r right_added a b).mp hr
      have h' := (detOfLog_mem62 S l left_added a b).mpr ⟨h.1,(members_added _).mpr h.2⟩
      rw [hl] at h'
      cases h'
  | some b =>
    have h := (detOfLog_mem62 S l left_added a b).mp hl
    exact ((detOfLog_mem62 S r right_added a b).mpr ⟨h.1,(members_added _).mp h.2⟩).symm

#print axioms detOfLog_mem62
#print axioms detOfLog_ext62
end PTOP.AspisPrivacyCertificate62
