import AspisRR111Scanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Earliest occurrence among the final proof's eight actual Q22 addresses.
This is deterministic data selection; it asserts no stopping-time law. -/
def finalIndex (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Nat :=
  z.1.findIdx (fun av => decide (∃ d : Fin 8,
    av.1 = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val))

/-- One cut per paid index, and ONE final slot. Out-of-family indices fail.
The final slot uses the same earliest Q22 index, never a union over cuts. -/
def slotCut (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (i : Nat) : Option Round72.QueryCut :=
  match (Round75.paid H T)[i]? with
  | some f => some f
  | none => if i = (Round75.paid H T).length then
      ((Round72.cuts H T [] [])[finalIndex D (run H T)]?).filter
        (fun f => decide (f.origin = .verifier ∧ f.beforeCalls = (run H T).2.2.2)) else none

/-- The final selector recovers the already-proved earliest cut. -/
theorem slotCut_eq (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (i j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T [] [])[j]? = some f)
    (d : Fin 8)
    (address : f.address = Round77.actualQueryInput D (Round56.oracle (run H T))
      (run H T).2.1.1.forgery d.val)
    (earliest : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
      (run H T).1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle (run H T))
        (run H T).2.1.1.forgery block.val,value))
    (slot : (Round75.paid H T)[i]? = some f ∨
      (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧
        f.beforeCalls = (run H T).2.2.2)) : slotCut D H T i = some f := by
  rcases slot with paid | ⟨last,origin,inventory⟩
  · simp only [slotCut,paid]
  · subst i
    have logAt : (run H T).1[j]? = some (f.address,f.answer) := by
      rw [← Round72.cuts_log H T [] [],List.getElem?_map,atCut]
      rfl
    obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp logAt
    have indexEq : finalIndex D (run H T) = j := by
      unfold finalIndex
      apply (List.findIdx_eq bound).mpr
      constructor
      · simp only [hit,decide_eq_true_eq]
        exact ⟨d,address⟩
      · intro b before
        simp only [decide_eq_false_iff_not]
        rintro ⟨block,eq⟩
        have atB := List.getElem?_eq_getElem (Nat.lt_trans before bound)
        exact earliest block b before ((run H T).1[b]).2 (by
          rw [atB]
          congr 1
          exact Prod.ext eq rfl)
    simp [slotCut,List.getElem?_eq_none (le_refl _),indexEq,atCut,origin,inventory]

#print axioms slotCut_eq
end AspisRR.Round111
end
