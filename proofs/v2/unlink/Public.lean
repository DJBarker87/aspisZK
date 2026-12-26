import fgred.Ledger

noncomputable section
namespace V2Model.FG.Unlink
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable {p : PublicPayment24} {w : SpendWitness24}

/-- The payment identifies its change commitment for every salt rule. -/
theorem published (f : Derive) (h : SpendRelation24 modelPoseidon24Ops p w)
    (d : (profile f).spendExtra p w) :
    p.changeCommitment = modelPoseidon24Ops.noteCommitment w.changeOwner
      (w.changeValue.val : M24) p.assetId (f false w.sk w.salt) := by
  rw [h.changeEq, changeCommitment24, d.1]

theorem ownSpend (h : SpendRelation24 modelPoseidon24Ops p w) :
    p.nullifier = modelPoseidon24Ops.nullifierHash w.sk w.salt := h.nullifierEq

/-- The public projection distinguishes two different candidate labels
even if the remaining observation contains the whole simulated transcript. -/
theorem labels {X : Type} (left right : PublicPayment24 × X)
    (diff : left.1.changeCommitment ≠ right.1.changeCommitment) :
    ∃ E : PublicPayment24 × X → Prop, E left ∧ ¬ E right :=
  ⟨fun z => left.1.changeCommitment = z.1.changeCommitment, rfl, diff⟩

/-- PIN-3 consistency at the actual commitment function. Equality of
digests does not imply equality of openings without binding. -/
theorem pin3Consistency (h : SpendRelation24 modelPoseidon24Ops p w)
    (d : (profile offset).spendExtra p w) (kind : p.kind = .privateTransfer)
    (owner : Digest24) (value : M24) :
    (fun i => w.recipientSalt i - (show M24 from recipientSaltOffset24 i)) = w.changeSalt ∧
    (modelPoseidon24Ops.noteCommitment owner value p.assetId
      ((fun i => w.recipientSalt i - (show M24 from recipientSaltOffset24 i))) = p.changeCommitment ↔
     modelPoseidon24Ops.noteCommitment owner value p.assetId w.changeSalt =
       changeCommitment24 modelPoseidon24Ops p w) := by
  have a : (fun i => w.recipientSalt i - (show M24 from recipientSaltOffset24 i)) = w.changeSalt := by
    rw [d.2.1 kind,d.1]
    funext i
    exact add_sub_cancel_right (nullifierFinalState w.sk w.salt (14 + i.val)) _
  exact ⟨a, by rw [a, h.changeEq]⟩

#print axioms published
#print axioms ownSpend
#print axioms labels
#print axioms pin3Consistency
end V2Model.FG.Unlink
