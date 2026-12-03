import AspisRRBlitzB2aW3Final

/-! Soundness-lane closure with honest routing to the existing B3 and the
other B2 kinds. This is not the stronger old two-event TranscriptInclusion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.BlitzB2a AspisRR.BlitzB2aW2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment AspisR1.RawCutProverCompiler.Public Witness Input Bytes State Ctx Seed)
variable (V : PublicParser AspisR1.RawCutProverCompiler.Public Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx)
variable (cls : Classification Bytes)

/-- The three branches after routing: B1; B2 (raw target, shown head,
or shown root); B3. No contact is dropped and B3 is charged once. -/
theorem third_wave_split3
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls)
    (classified : ProviderClassified cls RP)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover
      (fun q => ∃ owner, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) owner q ∧ cls .transcript q) T)
    (c : Coins)
    (failure : FreshFailureC RP V RelS (extF D c) (simJournal RP E ctx C {d with oracle := H})) :
    VPFailC RP V RelS (extF D c) (simJournal RP E ctx C {d with oracle := H}) ∨
    (TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] [])) ∨
      ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C {d with oracle := H}) ∨
      ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C {d with oracle := H})) ∨
    HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C {d with oracle := H}) := by
  rcases split3C RP V RelS (extF D c) _ failure with vpf | shown | hidden
  · exact Or.inl vpf
  · rcases shownReuse_split RP V RelS (extF D c) cls _
      (patched_classified RP E ctx cls classified C {d with oracle := H}) shown with tr | hd | rt
    · rcases third_wave_transcript_split RP E V ctx D C cls hver hstmt parser frames classified
        d H pad k budget T cover c tr with hit | hidden | hd | rt
      · exact Or.inr (Or.inl (Or.inl hit))
      · exact Or.inr (Or.inr hidden)
      · exact Or.inr (Or.inl (Or.inr (Or.inl hd)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rt)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl hd)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr rt)))
  · exact Or.inr (Or.inr hidden)

/-- Law-level union bound for the routed three-branch split. No assumption
that a hidden patched answer is a raw collision is introduced. -/
theorem third_wave_split_mass
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCover RP E ctx law C cls targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (c : Coins) :
    law.mass (fun d => FreshFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
      law.mass (fun d => VPFailC RP V RelS (extF D c) (simJournal RP E ctx C d)) +
      law.mass (fun d => TargetHit (targets d)
        (eval d.oracle (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []))) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C d)) +
      law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) := by
  apply le_trans (AspisRR.RealDelivered.mass_mono_support law _ _ ?_) (mass_or5_le law _ _ _ _ _)
  intro d hd hf
  have eta : {d with oracle := d.oracle} = d := by cases d; rfl
  have hs := third_wave_split3 RP E V ctx D C cls hver hstmt parser frames classified
    d d.oracle (pad d) k (budget d hd d.oracle) (targets d) (cover d hd d.oracle) c
  rw [eta] at hs
  rcases hs hf with vpf | (hit | head | root) | hidden
  · exact Or.inl vpf
  · exact Or.inr (Or.inl hit)
  · exact Or.inr (Or.inr (Or.inl head))
  · exact Or.inr (Or.inr (Or.inr (Or.inl root)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hidden)))

end AspisRR.BlitzB2aW3
#print axioms AspisRR.BlitzB2aW3.third_wave_split3
#print axioms AspisRR.BlitzB2aW3.third_wave_split_mass
