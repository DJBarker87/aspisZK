import AspisRRBlitzB2aW2Initial
import AspisRRBlitzB2aFinal

/-! Drop-in hTr / hB2aResidual derivations. All remaining obligations are
explicit; this is a refinement record, not an unconditional security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open HonestCall HonestCall.Rev2 AspisRR.BlitzB2a
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
  AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision

/-- Exact remaining security statement about ONE failed accepted verifier's
frozen snapshot. Owner: soundness B2/B3 interface. The first alternative needs
terminal-address provenance; the second needs hidden/cross-class patch handling.
No general truth is asserted, especially for arbitrary ProgProvider values. -/
def SnapshotBoundaryPaid {O : Type} (D : Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (points : Bytes → Prop)
    (v : View Bytes State O) (iv : State) (Q : Nat) (T : List State) : Prop :=
  ((∃ q, q ∈ (verifierLog D (effective ps H) i).map Prod.fst ∧ points q ∧
      q ∉ (rowsLog D (effective ps H) i).map Prod.fst) ∨ UncoveredRow D H ps i points) →
    Coll iv Q v ∨ TargetHit T v

variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (patches : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → List (Bytes × State × Nat))

/-- The per-snapshot owner obligation on exactly the failed submissions, not
all inputs or all arbitrary patch tables. -/
def FailedSnapshotBoundary (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins) (pos j : Nat) (pub : Input),
    let J := simJournal RPL E ctx C {d with oracle := H}
    FailAtC RPL V RelS (extF D c) J pos j pub →
    SnapshotBoundaryPaid D H (patches d H j) pub
      (fun q => ∃ k, ShownBy RPL J k q ∧ cls .transcript q)
      (eval H (prog d)) iv Q (tgt d)

/-- Original hTr with verifier-local semantics proved and the remaining
objects exposed: one scheduled journal, one coin-fixed inventory, one parser,
one exposed-frame map, and the two-case failed-snapshot security obligation. -/
theorem second_wave_hTr (iv : State) (Q : Nat)
    (inventory : Draw Secrets Bytes State Seed → List Bytes)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames RPL cls)
    (link : ScheduledJournalLink RPL E ctx D law C prog patches)
    (inv : FixedShownAddressInventory RPL E ctx law C cls inventory)
    (boundary : FailedSnapshotBoundary RPL E V ctx D law C cls prog patches iv Q
      (fun d => addressTargets (inventory d))) :
    TranscriptInclusion RPL E V ctx D law C cls prog iv Q (fun d => addressTargets (inventory d)) := by
  have receipt := frozenReceipt_of_journalLink RPL E V ctx D law C cls prog patches link
  have cover := fixedCover_of_addressInventory RPL E ctx law C cls inventory inv
  intro d hd H c failure
  obtain ⟨pos,j,pub,hf,q,k,hp,hs,ht⟩ := failure
  obtain ⟨accepted,read,embed⟩ := receipt d hd H c pos j pub q k hf hp hs ht
  rcases shown_contact_frontier D H (patches d H j) pub (eval H (prog d)) accepted embed
    _ _ (cover d hd H) q ⟨k,hs,ht⟩ with front | hit
  · apply boundary d hd H c pos j pub hf
    rcases new_frontier_uncovered RPL V D cls hstmt parser frames _ c pos j pub H (patches d H j) q
      hf ⟨k,hs,ht⟩ front with terminal | uncovered
    · exact Or.inl ⟨q,read,⟨k,hs,ht⟩,terminal⟩
    · exact Or.inr uncovered
  · exact Or.inr hit

/-- Supplies the hB2aResidual premise of the committed first-wave final bound.
That bound's other soundness, privacy, law, and budget premises are unchanged. -/
theorem second_wave_obstruction (iv : State) (Q : Nat)
    (inventory : Draw Secrets Bytes State Seed → List Bytes)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (parser : ParserByBytes V) (frames : ExposedFrames RPL cls)
    (link : ScheduledJournalLink RPL E ctx D law C prog patches)
    (inv : FixedShownAddressInventory RPL E ctx law C cls inventory)
    (boundary : FailedSnapshotBoundary RPL E V ctx D law C cls prog patches iv Q
      (fun d => addressTargets (inventory d))) :
    ObstructionInclusion RPL E V ctx D law C cls prog patches iv Q (fun d => addressTargets (inventory d)) := by
  intro d hd H c h
  exact second_wave_hTr RPL E V ctx D law C cls prog patches iv Q inventory hstmt parser frames link inv boundary
    d hd H c (obstructed_is_failure RPL E V ctx D C cls patches d H c h)

/-- Zero delivered replies make the shown branch empty, independently of
hidden calls, raw-read budget, or verifier behavior. -/
theorem no_delivered_transcript_failure
    (J : List (Entry Pub Request Input Bytes State Ctx ⊕ Aux Bytes State)) (c : Coins)
    (noDelivery : ∀ k pub, Entry.event (.replyReturned k (some pub) true) ∉ entries J) :
    ¬ ShownKindFailureC RPL V RelS (extF D c) cls .transcript J := by
  rintro ⟨pos,j,pub,hf,q,k,hp,⟨shown,delivered,exposed⟩,kind⟩
  exact noDelivery k shown delivered

end AspisRR.BlitzB2aW2
#print axioms AspisRR.BlitzB2aW2.second_wave_hTr
#print axioms AspisRR.BlitzB2aW2.second_wave_obstruction
#check AspisRR.BlitzB2aW2.no_delivered_transcript_failure
#print axioms AspisRR.BlitzB2aW2.no_delivered_transcript_failure
