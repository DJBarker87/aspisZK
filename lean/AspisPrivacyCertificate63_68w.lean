import AspisPrivacyCertificate63_68v

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The producer is the EARLIEST chronological cached-address read. -/
theorem cached_earliest68 (rs : List (Bytes × State)) (i : Nat) (a : Bytes)
    (cached_added : cacheAfter67 (fun _ => none) (rs.take i) a ≠ none) :
    ∃ j b, j < i ∧ rs[j]? = some b ∧ b.1 = a ∧
      ∀ k, k < j → ∀ c, rs[k]? = some c → c.1 ≠ a := by
  have exists_added : ∃ j, j < i ∧ ∃ b, rs[j]? = some b ∧ b.1 = a := by
    obtain ⟨j,b,before_added,slot_added,address_added⟩ := cached_earlier68 rs i a cached_added
    exact ⟨j,before_added,b,slot_added,address_added⟩
  let j := Nat.find exists_added
  obtain ⟨before_added,b,slot_added,address_added⟩ := Nat.find_spec exists_added
  refine ⟨j,b,before_added,slot_added,address_added,?_⟩
  intro k earlier_added c read_added same_added
  exact Nat.find_min exists_added earlier_added
    ⟨Nat.lt_trans earlier_added before_added,c,read_added,same_added⟩

/-- Recover the labelled occurrence at a mapped physical-log slot. -/
theorem mapped_slot68 {A B : Type} (f : A → B) (rs : List A) (i : Nat) (b : B)
    (slot_added : (rs.map f)[i]? = some b) :
    ∃ a, rs[i]? = some a ∧ f a = b := by
  rw [List.getElem?_map] at slot_added
  cases read_added : rs[i]? with
  | none => simp [read_added] at slot_added
  | some a =>
    refine ⟨a,rfl,?_⟩
    exact Option.some.inj (by simpa only [read_added,Option.map_some] using slot_added)

#print axioms cached_earliest68
#print axioms mapped_slot68
end PTOP.AspisPrivacyCertificate62
