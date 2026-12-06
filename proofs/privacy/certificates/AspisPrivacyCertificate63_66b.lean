import AspisPrivacyCertificate63_65a
import AspisPrivacyCertificate63_65ab
import AspisPrivacyCertificate63_65b
import AspisPrivacyCertificate63_65c
import AspisPrivacyCertificate63_65e
import AspisPrivacyCertificate63_65f
import AspisPrivacyCertificate63_65g
import AspisPrivacyCertificate63_65h
import AspisPrivacyCertificate63_65i
import AspisPrivacyCertificate63_65j
import AspisPrivacyCertificate63_65m
import AspisPrivacyCertificate63_65n
import AspisPrivacyCertificate63_65o
import AspisPrivacyCertificate63_65p
import AspisPrivacyCertificate63_65q
import AspisPrivacyCertificate63_65r
import AspisPrivacyCertificate63_65s

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure core of the retry/cache obstruction. Every ADDED antecedent below
is a local endpoint fact to be supplied by a native witness, not a row or a
claim that such a witness exists. A discarded reread cannot be selected as
a tape slot, while cover and compatibility can force its nonce to be selected. -/
theorem common_inventory_obstruction66 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (Dc : PC50 → Prop) (x : ↥(AD57 s0 store) → State)
    (u v : J57 → State) (j : J57) (a : Bytes) (q : Nat)
    (good_u_added : Good65 s0 store publish0 Dc x u)
    (good_v_added : Good65 s0 store publish0 Dc x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (outside_added : ∀ k, k ≠ j → u k = v k)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v) a)
    (unique_added : ∀ k, v k ∈ windows57 s0.publicInput.pubBytes.length k a → k = j)
    (discarded_added : ¬tapeConsumed64 s0 store publish0 x u q)
    (changed_added :
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1[q]?.map Prod.snd ≠
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).1[q]?.map Prod.snd) :
    ¬∃ actual ext,
      StableGood65 s0 store publish0 Dc actual ext ∧
      SelectedCoverGood65 s0 store publish0 Dc actual ∧
      AddressOnlyGood65 s0 store publish0 Dc
        (selectedCoins63 actual) (selectedSlots63 actual) := by
  rintro ⟨actual,ext,stable_added,cover_added,address_added⟩
  obtain ⟨k,selected,window⟩ := cover_added x v good_v_added a
    hidden_added.1 hidden_added.2.1 hidden_added.2.2
  have selected_v : j ∈ actual x v := by rwa [unique_added k window] at selected
  have compatible := compatible_of_stableGood65 s0 store publish0 Dc actual ext stable_added
  have inventories : actual x u = actual x v := by
    apply compatible x u v good_u_added good_v_added class_added
    intro k _ absent_v
    exact outside_added k (fun same_added => absent_v (same_added ▸ selected_v))
  have selected_u : j ∈ actual x u := by rw [inventories]; exact selected_v
  have rest : ∀ k, k ∉ actual x u → v k = u k := by
    intro k absent_u
    exact (outside_added k (fun same_added => absent_u (same_added ▸ selected_u))).symm
  have absent_q : q ∉ selectedSlots63 actual x u := by
    intro selected_q
    exact discarded_added (address_added.2 x u good_u_added q selected_q)
  have comparison := address_added.1 x u v good_u_added good_v_added class_added
    (sameRest63 s0 store actual x u v rest)
  exact changed_added (comparison.2.2.2 q absent_q)

#print axioms common_inventory_obstruction66
end PTOP.AspisPrivacyCertificate62
