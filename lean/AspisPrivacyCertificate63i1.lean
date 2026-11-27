import AspisPrivacyCertificate63i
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

/-- The eight nonce coordinates are the wallet-key coordinates. -/
def nonceKey63 (cn : CoinCoord50) : Prop := cn.2 = .nonce

theorem nonceKey_card63 : ((Finset.univ : Finset CoinCoord50).filter nonceKey63).card = 8 := by
  have selected : ((Finset.univ : Finset CoinCoord50).filter nonceKey63) =
      (Finset.univ : Finset (Fin 8)).image (fun a => (a,CoinField50.nonce)) := by
    ext cn
    simp [nonceKey63, Prod.ext_iff,eq_comm]
  rw [selected,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  rfl

theorem nonNonce_card63 : ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬nonceKey63 cn)).card = 256 := by
  have split : (Finset.univ.filter nonceKey63 ∪ Finset.univ.filter (fun cn => ¬nonceKey63 cn)) =
      (Finset.univ : Finset CoinCoord50) := by
    ext cn
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have disjoint : Disjoint (Finset.univ.filter nonceKey63)
      ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬nonceKey63 cn)) := by
    apply Finset.disjoint_left.mpr
    intro cn h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have total := Finset.card_union_of_disjoint disjoint
  rw [split,Finset.card_univ,coinCoord_card50,nonceKey_card63] at total
  omega

/-- InventoryRemaining62 for the nonce classification, with both count premises discharged. -/
theorem inventory_nonce63 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) :
    InventoryRemaining62 s0 store actual nonceKey63 8 :=
  inventory63 s0 store actual nonceKey63 8 (le_of_eq nonNonce_card63) (le_of_eq nonceKey_card63)

#print axioms nonceKey_card63
#print axioms nonNonce_card63
#print axioms inventory_nonce63
end PTOP.AspisPrivacyCertificate62
