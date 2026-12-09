import AspisHonestWalletScopeW10

/-! W11 corrects the non-carry portion of the wallet domain. The old predicate
is retained for historical statements; it is not sufficient for Rust validation.
Source: pair_forest_semantic_terminal.rs:201-230 and incremental_merkle.rs:139-170
at ca8ecf2f3c4. This module does not assert source constructor refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.WalletW11
open AspisR1 R0P

/-- The exact non-carry after-frontier rule of the terminal validator. -/
def NonCarry (x : Public SemanticPublicWire.M31) : Prop :=
  ∀ level : Fin 20, level.val ≠ digestCarry x.nextPairIndex →
    x.nextFrontier level =
      if level.val < digestCarry x.nextPairIndex ∨ digestBitZero x level then
        AppendNode.frozenEmpty level.castSucc else x.snapshotFrontier level

/-- Corrected model domain; full source snapshot provenance is a separate obligation. -/
def WalletHonest (x : Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) : Prop :=
  Wallet64W7.WalletHonest64 x w ∧ NonCarry x

/-- Recompute only the missing non-carry outputs; retain the proved carry output. -/
def repair (x : Public SemanticPublicWire.M31) : Public SemanticPublicWire.M31 :=
  { x with nextFrontier := fun level =>
      if level.val = digestCarry x.nextPairIndex then x.nextFrontier level
      else if level.val < digestCarry x.nextPairIndex ∨ digestBitZero x level then
        AppendNode.frozenEmpty level.castSucc else x.snapshotFrontier level }

theorem repair_nonCarry (x : Public SemanticPublicWire.M31) : NonCarry (repair x) := by
  intro level hl
  change level.val ≠ digestCarry x.nextPairIndex at hl
  change (if level.val = digestCarry x.nextPairIndex then _ else _) = _
  rw [if_neg hl]
  rfl

theorem repair_wallet (x : Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : Wallet64W7.WalletHonest64 x w) : WalletHonest (repair x) w := by
  refine ⟨WalletScopeW10.wallet_frontier x w h _ ?_, repair_nonCarry x⟩
  intro hl
  exact if_pos rfl

theorem repair_eq (x : Public SemanticPublicWire.M31) (h : NonCarry x) : repair x = x := by
  have hf : (repair x).nextFrontier = x.nextFrontier := by
    funext level
    by_cases hc : level.val = digestCarry x.nextPairIndex
    · exact if_pos hc
    · exact (if_neg hc).trans (h level hc).symm
  change { x with nextFrontier := (repair x).nextFrontier } = x
  rw [hf]

theorem repair_idempotent (x : Public SemanticPublicWire.M31) : repair (repair x) = repair x :=
  repair_eq _ (repair_nonCarry x)

theorem old_domain (x : Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : WalletHonest x w) : Wallet64W7.WalletHonest64 x w := h.1

theorem wrong_nonCarry_rejected (x : Public SemanticPublicWire.M31)
    (w : SpendRelation.Wspend) (level : Fin 20)
    (hl : level.val ≠ digestCarry x.nextPairIndex)
    (hw : x.nextFrontier level ≠
      (if level.val < digestCarry x.nextPairIndex ∨ digestBitZero x level then
        AppendNode.frozenEmpty level.castSucc else x.snapshotFrontier level)) :
    ¬ WalletHonest x w := fun h => hw (h.2 level hl)

#print axioms repair_nonCarry
#print axioms repair_wallet
#print axioms repair_eq
#print axioms repair_idempotent
#print axioms old_domain
#print axioms wrong_nonCarry_rejected
end AspisRefine.WalletW11
