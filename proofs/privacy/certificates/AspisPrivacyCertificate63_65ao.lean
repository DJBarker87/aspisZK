import AspisPrivacyCertificate63_65an

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] sourceHash35 sim62

/-- Prefer an actual coin origin over an answer merely equal to that coin.
The charged collision event does not exclude coin/answer coincidences. -/
def taggedRoleOrigin65 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (a : Bytes) (j : J57) : Prop :=
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  roleOrigin65 s0 store x u a j ∧
    match j with
    | .inl _ => ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg) s store a (u j) cn
    | .inr _ => True

def taggedRoleInventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  Finset.univ.filter fun j => ∃ a,
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
      taggedRoleOrigin65 s0 store x u a j

theorem taggedRole_subset65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    taggedRoleInventory65 s0 store publish0 x u ⊆ roleInventory65 s0 store publish0 x u := by
  intro j selected_added
  obtain ⟨a,hidden,origin,_⟩ := (Finset.mem_filter.mp selected_added).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hidden,origin⟩

theorem selectedCoverGood_taggedRoles65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc (taggedRoleInventory65 s0 store publish0) := by
  intro x u good a hs hc ho
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let H := sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg
  have hidden : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a := ⟨hs,hc,ho⟩
  obtain ⟨w,window,source⟩ := hidden_operand_role65 s0 store publish0 Dc guard_added c2width_added x u good a hidden
  have produce (j : J57) (origin : taggedRoleOrigin65 s0 store x u a j) :
      ∃ j ∈ taggedRoleInventory65 s0 store publish0 x u, u j ∈ windows57 s0.publicInput.pubBytes.length j a :=
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hidden,origin⟩,origin.1.1⟩
  have use_coin (coin : ∃ cn, CoinReadOrigin65 H s store a w cn) :
      ∃ j ∈ taggedRoleInventory65 s0 store publish0 x u, u j ∈ windows57 s0.publicInput.pubBytes.length j a := by
    obtain ⟨cn,coin⟩ := coin
    have value := coin_read_coordinate65 H s0 store u a w cn coin
    apply produce (.inr cn)
    refine ⟨?_,True.intro⟩
    change u (.inr cn) ∈ windows56 s0.publicInput.pubBytes.length a ∧ _
    rw [value]
    exact ⟨window,coin⟩
  by_cases coin : ∃ cn, CoinReadOrigin65 H s store a w cn
  · exact use_coin coin
  · rcases source with coin_source | ⟨i,producer,_⟩
    · exact False.elim (coin coin_source)
    · obtain ⟨addr,kind,touch,classifier,value⟩ := producer
      change u (.inl i) = w at value
      apply produce (.inl i)
      refine ⟨?_,?_⟩
      · change u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length a ∧ _
        refine ⟨?_,addr,kind,touch,classifier,rfl⟩
        simpa only [value] using window
      · change ¬∃ cn, CoinReadOrigin65 H s store a (u (.inl i)) cn
        rw [value]
        exact coin

def taggedClosedInventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  coinFillClosure65 (taggedRoleInventory65 s0 store publish0 x u)

theorem selectedCoverGood_taggedClosed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc (taggedClosedInventory65 s0 store publish0) :=
  selectedCoverGood_mono65 s0 store publish0 Dc _ _
    (selectedCoverGood_taggedRoles65 s0 store publish0 Dc guard_added c2width_added)
    (fun _ _ => coinFillClosure_subset65 _)

theorem taggedClosed_consumed65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : Nat)
    (selected_added : j ∈ selectedSlots63 (taggedClosedInventory65 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u j := by
  obtain ⟨bound,selected⟩ := selected_added
  apply roleInventory_consumed65 s0 store publish0 x u j
  exact ⟨bound,taggedRole_subset65 s0 store publish0 x u
    ((coinFillClosure_tape65 _ ⟨j,bound⟩).mp selected)⟩

#print axioms taggedRole_subset65
#print axioms selectedCoverGood_taggedRoles65
#print axioms selectedCoverGood_taggedClosed65
#print axioms taggedClosed_consumed65
end PTOP.AspisPrivacyCertificate62
