import R1ReseedBoundary
import R1DuplexRewind

/-! RR-KS round 6, step 1d (helper): two lookup lemmas for tables given by their cells.

`find_of_cells`: if the cells answering the state `v` of a table are exactly the address `a`, then
`ReseedBoundary.findCell` finds `a`.  `adv_of_cells`: if the only state whose advance frame is
answered `x` is `y`, then `theUnique (advPre q T x) = some y`.  Both are restatements of
`theUnique_cellsWith` and `theUnique_preimages`; this module imports only the modules that define
the decoder's table lookups, so that the instances of the definitions are the ones found here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS6
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

theorem find_of_cells {L' : Nat} (T : Table (Addr L') State) (v : State) (a : Addr L')
    (h : ∀ b, T b = some v ↔ b = a) : ReseedBoundary.findCell T v = some a := by
  apply theUnique_cellsWith
  intro b
  rw [and_true]
  exact h b

theorem adv_of_cells {M Cv : Type} {L' : Nat} (q : Params M Cv L') (T : Table (Addr L') State)
    (x y : State) (h : ∀ s', T (advanceA q s') = some x ↔ s' = y) :
    theUnique (advPre q T x) = some y := by
  apply theUnique_preimages
  exact h

#print axioms find_of_cells
#print axioms adv_of_cells

end AspisRR.RoundKS6
end
