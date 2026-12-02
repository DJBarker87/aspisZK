import AspisPrivacyCertificate62u2
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Inventory counting applies to every selected subset.
ADDED `nonkey_count_added` and `key_count_added` name the coordinate classification bounds. -/
theorem inventory63 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (k : Nat)
    (nonkey_count_added : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)).card ≤ 256)
    (key_count_added : ((Finset.univ : Finset CoinCoord50).filter isKey).card ≤ k) :
    InventoryRemaining62 s0 store actual isKey k := by
  constructor
  · intro x u
    have sub : ((actual x u).filter (fun j => ¬keyCoord62 isKey j)) ⊆
        (Finset.univ : Finset (Fin 28423216)).disjSum
          ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬isKey cn)) := by
      intro j hj
      have condition := (Finset.mem_filter.mp hj).2
      cases j <;> simp_all [Finset.mem_disjSum,keyCoord62]
    have count := Finset.card_le_card sub
    rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at count
    omega
  · intro x u
    have sub : ((actual x u).filter (keyCoord62 isKey)) ⊆
        (∅ : Finset (Fin 28423216)).disjSum
          ((Finset.univ : Finset CoinCoord50).filter isKey) := by
      intro j hj
      have condition := (Finset.mem_filter.mp hj).2
      cases j <;> simp_all [Finset.mem_disjSum,keyCoord62]
    have count := Finset.card_le_card sub
    rw [Finset.card_disjSum,Finset.card_empty,Nat.zero_add] at count
    exact count.trans key_count_added

#print axioms inventory63
end PTOP.AspisPrivacyCertificate62
