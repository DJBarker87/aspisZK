import AspisRRBlitzB2aW3Schedule
import AspisRRBlitzB2aW3Markers
import AspisRRBlitzB2aW3Frames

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

/-- Provider-owned bounded byte grammar, for its own returned statement. -/
def ExposedFrames40 : Prop :=
  ∀ pub q, q ∈ RP.exposed pub → cls .transcript q → TranscriptFrame40 pub.statement q

theorem frames40_old (h : ExposedFrames40 RP cls) : ExposedFrames RP cls :=
  fun pub q hq hc => frame40_frame pub.statement q (h pub q hq hc)

/-- All remaining snapshot contacts are routed, with no boundary or journal
transport premise. Cross-class contacts remain B2 head/root; hidden predecessors
remain B3 even if this same verifier later reaches a shown transcript point. -/
theorem third_wave_transcript_split
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls)
    (classified : ProviderClassified cls RP)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover
      (fun q => ∃ owner, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) owner q ∧ cls .transcript q) T)
    (c : Coins)
    (failure : ShownKindFailureC RP V RelS (extF D c) cls .transcript
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] [])) ∨
    HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureC RP V RelS (extF D c) cls .head (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureC RP V RelS (extF D c) cls .root (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  change ShownKindFailureC RP V RelS (extF D c) cls .transcript J at failure
  obtain ⟨pos,j,pub,hf,q,owner,hp,hs,ht⟩ := failure
  obtain ⟨ps,segment⟩ := simJournal_segment D RP E ctx hver C {d with oracle := H} pos j pub hf.1
  have raw := rawJournalEmbedding_ks RP E ctx D hver C d H pad k pos j pub hf.1 budget
  obtain ⟨accepted,read,embed⟩ := segment_model_receipt RP.base D H J pos j pub ps q owner _ segment hf.1 hp raw
  rcases shown_contact_frontier D H ps pub _ accepted embed _ T cover q ⟨owner,hs,ht⟩ with front | hit
  · rcases new_frontier_uncovered RP V D cls hstmt parser (frames40_old RP cls frames)
      J c pos j pub H ps q hf ⟨owner,hs,ht⟩ front with terminal | uncovered
    · obtain ⟨shown,_,exposed⟩ := hs
      exact (terminal (frame40_read_is_row D (effective ps H) pub q read shown.statement
        (frames shown q exposed ht))).elim
    · obtain ⟨a,u,ha,hpatched,huncovered⟩ := uncovered
      have har : a ∈ (verifierLog D (effective ps H) pub).map Prod.fst := by
        obtain ⟨tail,he⟩ := verifier_rows_split D (effective ps H) pub
        rw [he]
        exact List.mem_map.mpr ⟨(a,u),List.mem_append_left _ ha,rfl⟩
      cases hfind : findPatch ps a with
      | none => exact (hpatched hfind).elim
      | some pair =>
        obtain ⟨answer,owner'⟩ := pair
        have marker := segment_patch_marker RP.base D H J pos j pub ps segment a answer owner' har hfind
        rcases uncovered_marker_split RP J j a owner' (cls .transcript) marker huncovered with hidden | ⟨shown,notTr⟩
        · exact Or.inr (Or.inl ⟨pos,j,pub,hf,hidden⟩)
        · obtain ⟨kind,hkind⟩ := patched_classified RP E ctx cls classified C {d with oracle := H}
            (.verifier j) a owner' marker
          cases kind with
          | transcript => exact (notTr hkind).elim
          | head => exact Or.inr (Or.inr (Or.inl ⟨pos,j,pub,hf,a,owner',marker,shown,hkind⟩))
          | root => exact Or.inr (Or.inr (Or.inr ⟨pos,j,pub,hf,a,owner',marker,shown,hkind⟩))
  · exact Or.inl hit

/-- Corrected hTr: the transcript event after allocating hidden/head/root runs
to their existing branches. It does not charge a hidden patched answer to H. -/
theorem third_wave_hTr_restricted
    (hver : E.verify = verifyI D) (hstmt : RP.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RP cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (inventory : Draw Secrets Bytes State Seed → List Bytes)
    (inv : FixedShownAddressInventory RP E ctx law C cls inventory)
    (pad : Draw Secrets Bytes State Seed → Input) (k : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
      let J := simJournal RP E ctx C {d with oracle := H}
      ShownKindFailureC RP V RelS (extF D c) cls .transcript J ∧
      ¬ HiddenPatchFailureC RP V RelS (extF D c) J ∧
      ¬ ShownKindFailureC RP V RelS (extF D c) cls .head J ∧
      ¬ ShownKindFailureC RP V RelS (extF D c) cls .root J →
      TargetHit (addressTargets (inventory d))
        (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RP E ctx C d)) k [] [])) := by
  intro d hd H c
  dsimp only
  rintro ⟨failure,nh,nhd,nrt⟩
  rcases third_wave_transcript_split RP E V ctx D C cls hver hstmt parser frames classified d H (pad d) k
    (budget d hd H) _ (fixedCover_of_addressInventory RP E ctx law C cls inventory inv d hd H) c failure with
    hit | hidden | head | root
  · exact hit
  · exact (nh hidden).elim
  · exact (nhd head).elim
  · exact (nrt root).elim

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.frames40_old
#print axioms AspisRR.BlitzB2aW3.frames40_old
#check AspisRR.BlitzB2aW3.third_wave_transcript_split
#print axioms AspisRR.BlitzB2aW3.third_wave_transcript_split
#check AspisRR.BlitzB2aW3.third_wave_hTr_restricted
#print axioms AspisRR.BlitzB2aW3.third_wave_hTr_restricted
