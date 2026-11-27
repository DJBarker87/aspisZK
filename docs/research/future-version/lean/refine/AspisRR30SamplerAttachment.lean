import AspisRR29VerifierLocalization

/-! Exact operational sampler event attachment. This retains the complete
later oracle log; it does not supply the missing honest sampler instance or
identify its algebraic parameters with OpeningSamplerBound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- The actual sampler call contributes precisely starts in its own reads,
with all later reads available for completion, OR a later sampler start.
The tracking history and the start table are kept distinct. -/
theorem sampler_call_attachment
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Program Bytes State Public) (h : History)
    (k : Public × History → Trace Tape O) (H : Bytes → State)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    let r := eval H (track sample h)
    OriginHit .sampler dec bad H (seq (lift .sampler (track sample h)) k) t after ↔
      PrefixHit dec bad t (eval H sample).1
        ((eval H (erase (k r.2))).1 ++ after) ∨
      OriginHit .sampler dec bad H (k r.2)
        (advance t (eval H sample).1) after := by
  intro r
  dsimp only [r]
  rw [originHit_seq, originHit_lift]
  simp only [true_and, erase_lift, track_eval]

/-- The verifier contributes no sampler-origin starts, but ALL of its reads
remain available to complete starts in the preceding game. -/
theorem final_sampler_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let E := experiment D d G
    FinalOriginHit .sampler whole (snapshot H E) ↔
      OriginHit .sampler AspisRows40.FinalStarts.decFinal
        (FinalClassifier whole (snapshot H E).output) H G emptyTable
        (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 := by
  intro G E
  change LoggedHit .sampler _ _ (run H E).2.2.1 emptyTable (run H E).1 ↔ _
  rw [loggedHit_eq]
  change OriginHit .sampler _ _ H (seq G _) emptyTable [] ↔ _
  rw [originHit_seq, originHit_seq, originHit_lift]
  simp only [OriginHit, mark, AspisRR.MarkedMass.Hit, reduceCtorEq, false_and,
    false_or, or_false, erase, erase_seq, erase_lift, eval_bind, eval, List.append_nil]

#check @sampler_call_attachment
#print axioms sampler_call_attachment
#check @final_sampler_game
#print axioms final_sampler_game
end AspisRR.VisitTrace
end
