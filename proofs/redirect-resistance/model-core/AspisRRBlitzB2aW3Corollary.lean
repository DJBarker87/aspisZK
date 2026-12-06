import AspisRRBlitzB2aW3Partition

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


open AspisRR.RealAssembleFinal AspisRR.RealDelivered AspisRR.RealWitnessGame
open AspisR1.BinCombinedMerkleCollision
open AspisRR.RealCaseR (Req ValidReq kernelC)

/-- The transcript part left after allocating every hidden/head/root run to
its existing branch. These are events of the journal, without an H-dependent
target list in the event being resampled. -/
def ResidualTranscriptFailure (J : List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) : Prop :=
  ShownKindFailureC RP V RelS (extF D c) cls .transcript J ∧
  ¬ HiddenPatchFailureC RP V RelS (extF D c) J ∧
  ¬ ShownKindFailureC RP V RelS (extF D c) cls .head J ∧
  ¬ ShownKindFailureC RP V RelS (extF D c) cls .root J

/-- An event-only partition, so the lazy resampling theorem need not assume
that the draw-indexed inventory is invariant under changing d.oracle. -/
theorem residual_split (d : Draw Secrets Bytes State Seed) (c : Coins)
    (classified : ProviderClassified cls RP) :
    FreshFailureC RP V RelS (extF D c) (simJournal RP E ctx C d) →
    VPFailC RP V RelS (extF D c) (simJournal RP E ctx C d) ∨
    ResidualTranscriptFailure RP V D cls (simJournal RP E ctx C d) c ∨
    ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C d) ∨
    ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C d) ∨
    HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d) := by
  classical
  intro failure
  by_cases hidden : HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inr (Or.inr hidden)))
  by_cases head : ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inl head))
  by_cases root : ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inr (Or.inl root)))
  rcases split3C RP V RelS (extF D c) _ failure with vp | shown | hid
  · exact Or.inl vp
  · rcases shownReuse_split RP V RelS (extF D c) cls _
      (patched_classified RP E ctx cls classified C d) shown with tr | hd | rt
    · exact Or.inr (Or.inl ⟨tr,hidden,head,root⟩)
    · exact (head hd).elim
    · exact (root rt).elim
  · exact (hidden hid).elim

/-- The corrected transcript inclusion, with only provider conformance and
inventory, codec refinement, verifier identity and submission budget premises.
All journal/snapshot/terminal obligations are supplied by proved lemmas. -/
theorem third_wave_hTr
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCover RP E ctx law C cls targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
      ResidualTranscriptFailure RP V D cls (simJournal RP E ctx C {d with oracle := H}) c →
      TargetHit (targets d)
        (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] [])) := by
  intro d hd H c hf
  rcases third_wave_transcript_split RP E V ctx D C cls hver hstmt parser frames classified
    d H (pad d) k (budget d hd H) (targets d) (cover d hd H) c hf.1 with hit | hid | head | root
  · exact hit
  · exact (hf.2.1 hid).elim
  · exact (hf.2.2.1 head).elim
  · exact (hf.2.2.2 root).elim

/-- Composable numerical consequence of the corrected three-way routing.
B1 and B3 retain their existing owners/bounds; head and root retain theirs.
No TranscriptInclusion or boundary-security premise is assumed. -/
theorem third_wave_fresh_bound
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCover RP E ctx law C cls targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k N : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (beta B1 B3 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] [])).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []) targets beta)
    (hHd : HeadInclusion RP E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []) iv N targets)
    (hRt : RootInclusion RP E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []) sel iv N targets)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤
      B1 + ((N : ℚ) * kernelC 264 + 2 * kappa N + 3 * beta) + B3 := by
  let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] []
  have ht : cmean (fun c : Coins => law.mass (fun d =>
      ResidualTranscriptFailure RP V D cls (simJournal RP E ctx C d) c)) ≤ 0 + 0 + beta :=
    cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ _ => False)
      (fun d v => TargetHit (targets d) v) 0 0 beta
      (fun c d hd H hf => Or.inr (Or.inr
        (third_wave_hTr RP E V ctx D C cls hver hstmt parser frames classified law targets cover pad k budget d hd H c hf)))
      (fun d _ => lazy_false (prog d)) (fun d _ => lazy_false (prog d)) hTgt
  have hh := head_le RP E V ctx D law C cls olaw prog iv N targets beta hI hG hcount hTgt hHd
  have hr := root_le RP E V ctx D law C cls olaw prog sel iv N targets beta hI hG hcount hvalid hTgt hRt
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
      law.mass (fun d => VPFailC RP V RelS (extF D c) (simJournal RP E ctx C d)) +
      law.mass (fun d => ResidualTranscriptFailure RP V D cls (simJournal RP E ctx C d) c) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C d)) +
      law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d hf => residual_split RP E V ctx D C cls d c classified hf))
      (mass_or5_le law _ _ _ _ _)
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end AspisRR.BlitzB2aW3
#print axioms AspisRR.BlitzB2aW3.residual_split
#print axioms AspisRR.BlitzB2aW3.third_wave_hTr
#print axioms AspisRR.BlitzB2aW3.third_wave_fresh_bound
