import AspisHonestWallet64W7
import AspisHonestAppend

/-! F-W10-2, model side: the honest-wallet predicate constrains only the carry
frontier cell. Non-carry source-validation rules cannot follow from this predicate
alone. No wallet relation or release target is changed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.WalletScopeW10
open AspisR1 R0P

/-- Replacing non-carry frontier cells preserves the entire honest-wallet premise. -/
theorem wallet_frontier (x : Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : Wallet64W7.WalletHonest64 x w) (next : Fin 20 → Digest SemanticPublicWire.M31)
    (hc : ∀ hl : digestCarry x.nextPairIndex < 20,
      next ⟨digestCarry x.nextPairIndex,hl⟩ = x.nextFrontier ⟨digestCarry x.nextPairIndex,hl⟩) :
    Wallet64W7.WalletHonest64 {x with nextFrontier := next} w := by
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  rcases h.1.1 with ⟨hcan,hin,hcon,hchg,hvar,pair,hpair,hroot,hfront⟩
  refine ⟨hcan,⟨hin.valid, hin.spendable, hin.commitment, hin.sibling, hin.nullifier, hin.membership⟩,hcon,hchg,hvar,pair,hpair,?_,?_⟩
  · exact hroot.trans (HonestAppend.pathPrefix_congr x {x with nextFrontier := next} rfl rfl pair 20)
  · intro hl
    exact (hc hl).trans ((hfront hl).trans
      (HonestAppend.pathPrefix_congr x {x with nextFrontier := next} rfl rfl pair _))

/-- Every non-carry cell can disagree with any specified required digest, while
WalletHonest64 continues to hold. Conditional only on an original honest spend. -/
theorem wallet_wrong_frontier (x : Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : Wallet64W7.WalletHonest64 x w) (k : Fin 20) (hk : k.val ≠ digestCarry x.nextPairIndex)
    (expected : Digest SemanticPublicWire.M31) :
    ∃ next : Fin 20 → Digest SemanticPublicWire.M31,
      Wallet64W7.WalletHonest64 {x with nextFrontier := next} w ∧ next k ≠ expected := by
  let wrong : Digest SemanticPublicWire.M31 := Function.update expected 0 (expected 0 + 1)
  let next := Function.update x.nextFrontier k wrong
  refine ⟨next, wallet_frontier x w h next ?_, ?_⟩
  · intro hl
    have he : (⟨digestCarry x.nextPairIndex,hl⟩ : Fin 20) ≠ k := by
      intro he
      exact hk (congrArg Fin.val he).symm
    exact Function.update_of_ne he _ _
  · intro he
    have he0 := congrFun he 0
    change Function.update x.nextFrontier k wrong k 0 = expected 0 at he0
    simp only [Function.update_self, wrong] at he0
    have hz : (1 : SemanticPublicWire.M31) = 0 := add_left_cancel (he0.trans (add_zero _).symm)
    exact one_ne_zero hz

#print axioms wallet_frontier
#print axioms wallet_wrong_frontier
end AspisRefine.WalletScopeW10
