import AspisRRKSH5Collision
import AspisRRKSH4Follow
import AspisR33WordStability
import AspisR33FinalDecoding
import R1FollowAppend

/-! Raw final parsing and following on the actual nodeC log at the protocol IV. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSH5
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open CanonicalCutEnrichedTranscript

/-- Syntax premises are discharged from acceptance in the final join. The node
parameter changes restoration only; parsing and following retain all reads. -/
theorem raw_final_follow (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat)
    (format : RWireCheckedFormat.Format (input P H).proof)
    (late : FinalLiteral.LateLiteral (input P H).proof)
    (tag : (input P H).statement.tag = 2)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    let run := eval H (HitMass.original D (decision separatedNode) P)
    let i := input P H
    ∀ n a, 33 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a →
      ∃ own pend g,
        AspisRR.RoundKS95.fin node n a (tableBefore emptyTable run.1 a) = some (own,pend,g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) = some
          (RawLiteralDecoderDensity.restore
            (AspisRR.RoundKS95.choose node a (tableBefore emptyTable run.1 a))
            (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n),
              LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n),
              (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2)) := by
  dsimp only
  intro n a hlo hhi hfirst
  obtain ⟨prefixBudget,prefixClean⟩ := prefix_exclusions D P H Q budget collision
  obtain ⟨own,pend,g,decoded,followed⟩ := WordStability.prover_decodes_and_follows40
    D P H format late tag Q prefixBudget prefixClean n hlo hhi a hfirst
  have read : Read (FinalRun.proverPrefix D P H) a := by
    have hr := WordRun.frame_read40 D P H n hhi
    rw [AspisRec40.Frames.frame_eq] at hr
    dsimp only [WordRun.Run40] at hr
    rw [← chain_effective, hfirst, Option.getD_some] at hr
    exact hr
  obtain ⟨tail,split⟩ := AspisRR.RoundKSH3.original_prefix_split separatedNode D P H
  change (eval H (HitMass.original D (decision separatedNode) P)).1 =
    FinalRun.proverPrefix D P H ++ tail at split
  have table : tableBefore emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 a =
      tableBefore emptyTable (FinalRun.proverPrefix D P H) a := by
    rw [split]
    exact TraceAppend.tableBefore_append _ _ _ _ read
  have fullFollow := FollowAppend.bfollow_append_of_some g _ tail own pend _ _ followed
  rw [← TraceAppend.traceFrom_append _ _ _ read, ← split, ← table] at fullFollow
  rw [← table] at decoded
  obtain ⟨g',decoded',followed'⟩ := AspisRR.RoundKSH4.fin_retarget_follow
    node n a _ _ own pend g _ decoded fullFollow
  refine ⟨own,pend,g',decoded',?_⟩
  change bfollow g' _ own pend _ = some (RawLiteralDecoderDensity.restore _
    (LiteralTranscript.erasePrefix (enrichPrefix _
      (transcriptR33 (pr D) (input P H).stored H (input P H).statement (input P H).proof n)),
      LiteralTranscript.erase (enrichMessage _
        (effectiveMessage D (input P H).stored H (input P H).statement (input P H).proof n)),
      (eval H (chainR33 (pr D) (input P H).stored H (input P H).statement
        (input P H).proof n).toProgram).2)) at followed'
  simpa only [erasePrefix_enrich, erase_enrichMessage] using followed'

#print axioms raw_final_follow
end AspisRR.RoundKSH5
end
