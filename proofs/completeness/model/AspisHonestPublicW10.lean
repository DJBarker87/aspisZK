import AspisHonestTerminalTotalW10
import AspisHonestWallet64W7

/-! Public-check scope: WalletHonest64 implies the model fee bound, but the
semantic-public projection erases source transition metadata. This is a
source-interface finding, not a cryptographic assumption or a protocol defect. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PublicW10
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic

/-- Conservation and the input-value type imply the fee bound. -/
theorem wallet_fee_bound (x : R0P.Public AspisR1.SemanticPublicWire.M31)
    (w : AspisR1.SpendRelation.Wspend) (h : Wallet64W7.WalletHonest64 x w) :
    x.fee_amount.val < 2 ^ 30 := by
  have hc := h.1.1.2.2.1
  have hi := w.inputValue.isLt
  omega

/-- A successful source transition check requires the sequence to equal the index. -/
theorem transition_sequence (p : SemanticPublic) (h : validate_transition p = .ok (.Ok ())) :
    p.transition.live_snapshot.sequence = p.transition.live_snapshot.next_pair_index := by
  unfold validate_transition at h
  obtain ⟨b,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      by_contra hn
      simp only [bne_iff_ne, if_pos hn] at h
      have he := Result.ok_injective h
      cases he

/-- A deliberately inconsistent source sequence, always distinct from the index. -/
def badSequence (p : SemanticPublic) : U64 :=
  if p.transition.live_snapshot.next_pair_index = 0#u64 then 1#u64 else 0#u64

def badPublic (p : SemanticPublic) : SemanticPublic :=
  { p with transition := { p.transition with live_snapshot :=
    { p.transition.live_snapshot with sequence := badSequence p } } }

theorem badSequence_ne (p : SemanticPublic) :
    badSequence p ≠ p.transition.live_snapshot.next_pair_index := by
  by_cases hz : p.transition.live_snapshot.next_pair_index = 0#u64
  · simp only [badSequence, if_pos hz, hz]
    decide
  · simp only [badSequence, if_neg hz]
    exact Ne.symm hz

/-- The model public cannot observe the inconsistent sequence. -/
theorem badPublic_same_model (p : SemanticPublic) :
    semanticPublic (badPublic p) = semanticPublic p := rfl

/-- FINDING F-W10-1: even complete equality of projected publics cannot derive
source transition success. This rejects one missing interface, not honest execution. -/
theorem badPublic_rejected (p : SemanticPublic) :
    validate_transition (badPublic p) ≠ .ok (.Ok ()) := by
  intro h
  exact badSequence_ne p (transition_sequence (badPublic p) h)

#print axioms wallet_fee_bound
#print axioms transition_sequence
#print axioms badSequence_ne
#print axioms badPublic_same_model
#print axioms badPublic_rejected
end AspisRefine.PublicW10
