import AspisPrivacyCertificate63_64b
import AspisPrivacyCertificate63s
import AspisPrivacyCertificate63i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The actual first-touch flag, indexed by the physical tape position. -/
def tapeConsumed64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Nat) : Prop :=
  ((AspisRR.Round147.trace (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) (fun _ => none) 0)[i]?).map Prod.snd = some true

/-- Coins remain eligible; a tape coordinate must be consumed on this run. -/
def eligible64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : J57 → Prop
  | .inl i => tapeConsumed64 s0 store publish0 x u i.val
  | .inr _ => True

/-- Candidate refined by the actual consumption condition. This makes no
stability or output-blindness assertion. -/
def consumedInventory64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  (operandInventory64 s0 store publish0 x u).filter (eligible64 s0 store publish0 x u)

/-- The second clause of AddressOnly is discharged at the refined candidate. -/
theorem consumedInventory_consumed64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Nat)
    (selected_added : i ∈ selectedSlots63 (consumedInventory64 s0 store publish0) x u) :
    tapeConsumed64 s0 store publish0 x u i := by
  obtain ⟨hi, hm⟩ := selected_added
  exact (Finset.mem_filter.mp hm).2

/-- Exact strengthened provenance still required by consumption pruning.
It is a named construction proposition, not an adopted library row. -/
def ConsumedOperandCover64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ x u a, hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a →
    ∃ j : J57, eligible64 s0 store publish0 x u j ∧
      u j ∈ windows57 s0.publicInput.pubBytes.length j a

/-- Consumption pruning loses precisely the strengthened provenance above. -/
theorem selectedCover_consumed_iff64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) :
    SelectedCoverRemaining62 s0 store publish0 (consumedInventory64 s0 store publish0) ↔
      ConsumedOperandCover64 s0 store publish0 := by
  constructor
  · intro cover x u a hidden
    obtain ⟨j, hm, hj⟩ := cover x u a hidden.1 hidden.2.1 (by
      have ho := hidden.2.2
      cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
      | none => trivial
      | some o => simp only [hr] at ho ⊢; exact ho)
    exact ⟨j, (Finset.mem_filter.mp hm).2, hj⟩
  · intro cover x u a hs hc ho
    have hidden : hiddenRead64 s0.publicInput.pubBytes
        (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a := by
      refine ⟨hs, hc, ?_⟩
      cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
      | none => trivial
      | some o => simp only [hr] at ho ⊢; exact ho
    obtain ⟨j, he, hj⟩ := cover x u a hidden
    refine ⟨j, Finset.mem_filter.mpr ⟨?_, he⟩, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hidden, hj⟩

/-- Merely matching an operand in an unused slot rules out AddressOnly for
that value-matching candidate. All witness inputs are named ADDED. -/
theorem operandInventory_consumption_obstruction64 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Fin 28423216) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a)
    (operand_added : u (.inl i) ∈ windows57 s0.publicInput.pubBytes.length (.inl i) a)
    (unused_added : ¬tapeConsumed64 s0 store publish0 x u i.val) :
    ¬AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 (operandInventory64 s0 store publish0))
      (selectedSlots63 (operandInventory64 s0 store publish0)) := by
  intro ao
  apply unused_added
  exact ao.2 x u i.val ⟨i.isLt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hidden_added, operand_added⟩⟩

/-- Coordinate counts are retained for the refined candidate. ADDED count
hypotheses are exactly the existing input coordinate-classification bounds. -/
theorem consumedInventory_inventory64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (isKey : CoinCoord50 → Prop) (k : Nat)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k) :
    InventoryRemaining62 s0 store (consumedInventory64 s0 store publish0) isKey k :=
  inventory63 s0 store _ isKey k nonkey_count_added key_count_added

#print axioms consumedInventory_consumed64
#print axioms selectedCover_consumed_iff64
#print axioms operandInventory_consumption_obstruction64
#print axioms consumedInventory_inventory64
end PTOP.AspisPrivacyCertificate62
