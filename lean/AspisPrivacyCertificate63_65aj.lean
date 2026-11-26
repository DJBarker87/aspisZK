import AspisPrivacyCertificate63_65ai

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

/-- Address-specific origin relation for a product coordinate. Coin branches
retain their native role; tape branches require a classified first touch. -/
def roleOrigin65 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (a : Bytes) (j : J57) : Prop :=
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  u j ∈ windows57 s0.publicInput.pubBytes.length j a ∧
    match j with
    | .inl i => SourceProducerValue65 s store (cut38 store) (fun t => u (.inl t)) sg (u j) i
    | .inr cn => CoinReadOrigin65 (sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg) s store a (u j) cn

/-- A provenance inventory candidate. Stability and AddressOnly are separate
obligations; this definition asserts neither. -/
def roleInventory65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  Finset.univ.filter fun j => ∃ a,
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
      roleOrigin65 s0 store x u a j

/-- The native Good cover at one concrete address-specific provenance
inventory. Retained validity inputs are guard_added and c2width_added. -/
theorem selectedCoverGood_roles65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverGood65 s0 store publish0 Dc (roleInventory65 s0 store publish0) := by
  intro x u good a hs hc ho
  have hidden : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a := ⟨hs,hc,ho⟩
  obtain ⟨w,window,source⟩ := hidden_operand_role65 s0 store publish0 Dc guard_added c2width_added x u good a hidden
  have produce (j : J57) (origin : roleOrigin65 s0 store x u a j) :
      ∃ j ∈ roleInventory65 s0 store publish0 x u, u j ∈ windows57 s0.publicInput.pubBytes.length j a :=
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hidden,origin⟩,origin.1⟩
  rcases source with ⟨cn,coin⟩ | ⟨i,producer,_⟩
  · have value := coin_read_coordinate65 _ s0 store u a w cn coin
    apply produce (.inr cn)
    change u (.inr cn) ∈ windows56 s0.publicInput.pubBytes.length a ∧ _
    rw [value]
    exact ⟨window,coin⟩
  · obtain ⟨addr,kind,touch,classifier,value⟩ := producer
    apply produce (.inl i)
    change u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length a ∧ _
    refine ⟨?_,addr,kind,touch,classifier,?_⟩
    · simpa only [value] using window
    · rfl

/-- All selected coins have a reached native role/fill source at a hidden
address. In particular, selection does not arise from value equality alone. -/
theorem roleInventory_coin_source65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (cn : CoinCoord50)
    (selected_added : Sum.inr cn ∈ roleInventory65 s0 store publish0 x u) :
    let s := withCoins50 s0 (jointCoins62 u)
    ∃ a, hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
      CoinReadOrigin65 (sourceHash35 s store (cut38 store) (fun t => u (.inl t))
        (fun _ => x (anchor57 s0 store))) s store a (u (.inr cn)) cn := by
  obtain ⟨a,hidden,window,origin⟩ := (Finset.mem_filter.mp selected_added).2
  exact ⟨a,hidden,origin⟩

#print axioms selectedCoverGood_roles65
#print axioms roleInventory_coin_source65
end PTOP.AspisPrivacyCertificate62
