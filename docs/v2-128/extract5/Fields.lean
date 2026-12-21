import b3replay.LinkedExtract
import extract5.Blocks

noncomputable section
namespace V2Model.B3Replay.Check
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2Model.B3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped V2.Sound.Concrete

theorem equal {a b : SpendWitnessB3}
    (sk : a.sk = b.sk) (salt : a.salt = b.salt)
    (vi : a.inputValue = b.inputValue) (vo : a.outputValue = b.outputValue)
    (vc : a.changeValue = b.changeValue)
    (ro : a.recipientOwner = b.recipientOwner) (rs : a.recipientSalt = b.recipientSalt)
    (co : a.changeOwner = b.changeOwner) (cs : a.changeSalt = b.changeSalt)
    (first : a.pair.firstCommitment = b.pair.firstCommitment)
    (second : a.pair.secondCommitment = b.pair.secondCommitment)
    (occ : a.pair.secondOccupied = b.pair.secondOccupied)
    (side : ∀ i, (a.path i).1 = (b.path i).1)
    (sib : ∀ i j, (a.path i).2 j = (b.path i).2 j) : a = b := by
  have path : a.path = b.path := funext fun i => Prod.ext (side i) (funext (sib i))
  have pair : a.pair = b.pair := by
    generalize a.pair = x, b.pair = y at *
    cases x; cases y; congr
  cases a; cases b; congr

#print axioms equal
end V2Model.B3Replay.Check
