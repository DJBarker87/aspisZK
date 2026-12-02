import AspisPrivacyCertificate63_65am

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

/-- Conservatively close a root/salt origin under all fills of its attempt.
Nonce and tape selection are untouched. This introduces no new coordinates
outside the original 264-coin product. -/
def coinFillClosure65 (inventory : Finset J57) : Finset J57 :=
  Finset.univ.filter fun j => match j with
    | .inl _ => j ∈ inventory
    | .inr cn => match cn.2 with
      | .nonce => j ∈ inventory
      | _ => ∃ field, field ≠ .nonce ∧ Sum.inr (cn.1,field) ∈ inventory

theorem coinFillClosure_subset65 (inventory : Finset J57) : inventory ⊆ coinFillClosure65 inventory := by
  intro j selected_added
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases j with
  | inl i => exact selected_added
  | inr cn =>
    rcases cn with ⟨k,field⟩
    cases field with
    | nonce => exact selected_added
    | root i => exact ⟨.root i,(by intro eq; cases eq),selected_added⟩
    | saltSeed i => exact ⟨.saltSeed i,(by intro eq; cases eq),selected_added⟩

theorem coinFillClosure_tape65 (inventory : Finset J57) (i : Fin 28423216) :
    Sum.inl i ∈ coinFillClosure65 inventory ↔ Sum.inl i ∈ inventory := by
  simp only [coinFillClosure65,Finset.mem_filter,Finset.mem_univ,true_and]

theorem coinFillClosure_nonce65 (inventory : Finset J57) (k : Fin 8) :
    Sum.inr (k,.nonce) ∈ coinFillClosure65 inventory ↔ Sum.inr (k,.nonce) ∈ inventory := by
  simp only [coinFillClosure65,Finset.mem_filter,Finset.mem_univ,true_and]

def roleClosedInventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  coinFillClosure65 (roleInventory65 s0 store publish0 x u)

/-- Local monotonicity of the cover; both ADDED antecedents are mathematical
inputs, supplied at the concrete closure below. -/
theorem selectedCoverGood_mono65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (small large : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (cover_added : SelectedCoverGood65 s0 store publish0 Dc small)
    (subset_added : ∀ x u, small x u ⊆ large x u) :
    SelectedCoverGood65 s0 store publish0 Dc large := by
  intro x u good a hs hc ho
  obtain ⟨j,selected,window⟩ := cover_added x u good a hs hc ho
  exact ⟨j,subset_added x u selected,window⟩

theorem selectedCoverGood_roleClosed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc (roleClosedInventory65 s0 store publish0) :=
  selectedCoverGood_mono65 s0 store publish0 Dc _ _
    (selectedCoverGood_roles65 s0 store publish0 Dc guard_added c2width_added)
    (fun _ _ => coinFillClosure_subset65 _)

theorem roleClosed_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : Nat)
    (selected_added : j ∈ selectedSlots63 (roleClosedInventory65 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u j := by
  obtain ⟨bound,selected⟩ := selected_added
  apply roleInventory_consumed65 s0 store publish0 x u j
  exact ⟨bound,(coinFillClosure_tape65 _ ⟨j,bound⟩).mp selected⟩

theorem roleClosed_inventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (isKey : CoinCoord50 → Prop) (k : Nat)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k) :
    InventoryRemaining62 s0 store (roleClosedInventory65 s0 store publish0) isKey k :=
  inventory63 s0 store _ isKey k nonkey_count_added key_count_added

#print axioms coinFillClosure_subset65
#print axioms coinFillClosure_tape65
#print axioms coinFillClosure_nonce65
#print axioms selectedCoverGood_mono65
#print axioms selectedCoverGood_roleClosed65
#print axioms roleClosed_consumed65
#print axioms roleClosed_inventory65
end PTOP.AspisPrivacyCertificate62
