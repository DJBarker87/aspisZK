import AspisSecondHsecondOC
import AspisCollisionConsistency
import AspisJoinInterfaceOC

set_option autoImplicit false
noncomputable section
namespace AspisRefine
open FS FS2 AspisR1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open OraclePortCompactDraft OraclePortSelectedDraft

/-- R-COLL's all-tree preimage result supplies precisely GEOM's one tree-2
caller event. No injectivity assumption on the oracle is used. -/
theorem second_payload_consistent_off_collision (H : Bytes → State) (stored : Bytes)
    (parsed : Parsed) (hp : AspisOneTx.parseSummed stored = some parsed)
    (q : Fin 22 → Fin 262144)
    (accepted : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q) : secondPayloadConsistent parsed q := by
  intro i j same
  have accepted2 : (eval H (AspisOneTx.verifyMerged parsed q 2)).2 = true :=
    AspisOneTx.short_accepted H _ accepted _ (AspisOneTx.merged_member parsed q 2 (by decide))
  have h := Collision.merged_duplicate_payload H stored parsed hp q ⟨2,by decide⟩ i j accepted2 clean
    (by simpa only [index,ite_true,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using same)
  simpa only [OraclePortPackedChoiceC4.payload,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,ite_false] using h

/-- The published OC definition is inhabited at an authenticated caller.
Authentication is explicit here: it is absent from acceptance_join_oc's current
hsecond guard and cannot be inferred from Context or FoldContext. -/
theorem Join.hsecond_authenticated_oc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (preparedAligned : Join.DigFact_preparedAlignment) :
    ∀ pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, Join.FoldContext proof p geometry openings →
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true →
      Join.SecondFoldEndpointOC H parsed openings p.queries p.rho p.alpha g geometry .NONE i.data q
        (SelectedChallengeMap.rhoOf i.rho) := by
  intro pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean
  exact Join.hsecond_payload_consistent D X ContractNe ContractMap preparedAligned
    pub proof H mpub parsed p g q i ctx geometry openings fc
    (second_payload_consistent_off_collision H (codecModelBytes proof) parsed ctx.2.1 q authenticated clean)

#print axioms Join.hsecond_authenticated_oc
#print axioms second_payload_consistent_off_collision
end AspisRefine
end
