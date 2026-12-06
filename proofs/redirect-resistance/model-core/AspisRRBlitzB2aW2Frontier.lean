import AspisRRBlitzB2aW2Model
import AspisRRBlitzB2aW2Segment

/-! Second-wave reduction: a shown row contact descends to an initial contact
or an uncovered installed point. Ordinary covered patched predecessors no
longer occur in the residual. Target not yet established. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open HonestCall HonestCall.Rev2 AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
  AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisR1.BinCombinedMerkleCollision

/-- One snapshot's strictly smaller geometric residual. Terminal-only reads
are separate; row contacts descend to an initial or an uncovered patched point. -/
def Frontier (D : Decoder) (H : Bytes → State) (ps : List (Bytes × State × Nat))
    (i : Input) (points : Bytes → Prop) (q : Bytes) : Prop :=
  (q ∉ (rowsLog D (effective ps H) i).map Prod.fst) ∨
  (∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨
  PatchBoundary D H ps i points

theorem shown_contact_frontier {O : Type} (D : Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (v : View Bytes State O)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D dsep i)).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) i).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1)
    (points : Bytes → Prop) (T : List State) (cover : ParsedTargetCover points T)
    (q : Bytes) (point : points q) :
    Frontier D H ps i points q ∨ TargetHit T v := by
  classical
  by_cases inrow : q ∈ (rowsLog D (effective ps H) i).map Prod.fst
  · obtain ⟨root,_,_,classified,_⟩ := verifier_rows_chained D i.stored (effective ps H) i.statement i.proof
      (accepted_rowShape_sep D _ i accepted)
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp inrow
    obtain ⟨n,hn⟩ := List.getElem?_of_mem hz
    have hr : (rowsLog D (effective ps H) i)[n]? = some (q,z.2) := by rw [← eq]; exact hn
    rcases row_ordered i.statement _ root _ n q z.2 hr (classified n q z.2 hr) with
      initial | ⟨j,a,s,_,ha,r,ht⟩
    · exact Or.inl (Or.inr (Or.inl ⟨root,initial⟩))
    · have ham : (a,s) ∈ rowsLog D (effective ps H) i := List.mem_of_getElem? ha
      have hamap : a ∈ (rowsLog D (effective ps H) i).map Prod.fst := List.mem_map.mpr ⟨(a,s),ham,rfl⟩
      by_cases raw : findPatch ps a = none
      · have hs := FS.eval_consistent (effective ps H) _ (a,s) ham
        have he : s = H a := by simpa only [effective,raw] using hs
        obtain ⟨tail,htail⟩ := verifier_rows_split D (effective ps H) i
        have embedded : (a,H a) ∈ v.1 := by
          apply embed a _ raw
          rw [htail]
          exact List.mem_map.mpr ⟨(a,s),List.mem_append_left _ ham,rfl⟩
        exact Or.inr ⟨(a,H a),embedded,he ▸ cover q point r s ht⟩
      · rcases accepted_patch_boundary D H ps i v accepted embed points T cover a hamap raw with hb | ht
        · exact Or.inl (Or.inr (Or.inr hb))
        · exact Or.inr ht
  · exact Or.inl (Or.inl inrow)

variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (patches : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → List (Bytes × State × Nat))

/-- Syntactic per-journal residual, with a single owner: interface/KS lane.
Use `hver` and the submission cap to establish this for the actual scheduled
journal and KS campaign. No exclusion or extraction success is assumed. -/
def ScheduledJournalLink : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State),
    let J := simJournal RPL E ctx C {d with oracle := H}
    ∀ pos j pub, (entries J)[pos]? = some (.event (.submitted j pub true)) →
      VerifierSegmentAt RPL.base D H J pos j pub (patches d H j) ∧
      RawJournalEmbedding J pos (eval H (prog d))

theorem frozenReceipt_of_journalLink
    (link : ScheduledJournalLink RPL E ctx D law C prog patches) :
    FrozenVerifierReceipt RPL E V ctx D law C cls prog patches := by
  intro d hd H c pos j pub q k
  dsimp only
  intro hf hp _ _
  obtain ⟨segment,raw⟩ := link d hd H pos j pub hf.1
  exact segment_model_receipt RPL.base D H _ pos j pub (patches d H j) q k _
    segment hf.1 hp raw

/-- Boundary check: with zero submissions, even a trailing raw caller read
requires no KS transport. This would fail for a whole-journal requirement and
an empty KS run; the prefix-indexed residual is correctly vacuous. -/
theorem journalLink_no_submission_read (a : Bytes) (b : Bool) :
    ScheduledJournalLink RPL E ctx D law (.ask a (fun _ => .stop b)) prog patches := by
  intro d hd H
  dsimp only
  intro pos j pub h
  change ([Entry.read .requester a (H a)][pos]? = some (.event (.submitted j pub true))) at h
  cases pos with
  | zero => cases h
  | succ pos => simp at h

/-- ONE coin-fixed address inventory, before later oracle choices. Owner:
privacy/provider. Covers all retry candidates that can become delivered. -/
def FixedShownAddressInventory (inventory : Draw Secrets Bytes State Seed → List Bytes) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ∀ k q,
    ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) k q →
      cls .transcript q → q ∈ inventory d

theorem fixedCover_of_addressInventory (inventory : Draw Secrets Bytes State Seed → List Bytes)
    (h : FixedShownAddressInventory RPL E ctx law C cls inventory) :
    FixedShownTargetCover RPL E ctx law C cls (fun d => addressTargets (inventory d)) := by
  intro d hd H q hq r s hs
  obtain ⟨k,hshow,hcls⟩ := hq
  exact addressTargets_cover (inventory d) q (h d hd H k q hshow hcls) r s hs

/-- Exact remaining subevent: terminal, initial, or an uncovered installed
predecessor. Compared with wave one, covered patched predecessors are gone. -/
def FrontierFailure (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  let J := simJournal RPL E ctx C {d with oracle := H}
  ∃ pos j pub q k, FailAtC RPL V RelS (extF D c) J pos j pub ∧
    Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownBy RPL J k q ∧ cls .transcript q ∧
    Frontier D H (patches d H j) pub (fun a => ∃ owner, ShownBy RPL J owner a ∧ cls .transcript a) q

def FrontierInclusion (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    FrontierFailure RPL E V ctx D C cls patches d H c →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))

theorem transcript_iff_frontier (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (receipt : FrozenVerifierReceipt RPL E V ctx D law C cls prog patches)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt) :
    TranscriptInclusion RPL E V ctx D law C cls prog iv Q tgt ↔
      FrontierInclusion RPL E V ctx D law C cls prog patches iv Q tgt := by
  constructor
  · intro h d hd H c hf
    obtain ⟨pos,j,pub,q,k,hf,hp,hs,ht,_⟩ := hf
    exact h d hd H c ⟨pos,j,pub,hf,q,k,hp,hs,ht⟩
  · intro h d hd H c failure
    obtain ⟨pos,j,pub,hf,q,k,hp,hs,ht⟩ := failure
    obtain ⟨accepted,_,embed⟩ := receipt d hd H c pos j pub q k hf hp hs ht
    rcases shown_contact_frontier D H (patches d H j) pub (eval H (prog d)) accepted embed
      _ (tgt d) (cover d hd H) q ⟨k,hs,ht⟩ with hb | hit
    · exact h d hd H c ⟨pos,j,pub,q,k,hf,hp,hs,ht,hb⟩
    · exact Or.inr hit

/-- Direct replacement for the first-wave final theorem's hB2aResidual. -/
theorem obstruction_iff_frontier (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (receipt : FrozenVerifierReceipt RPL E V ctx D law C cls prog patches)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt) :
    ObstructionInclusion RPL E V ctx D law C cls prog patches iv Q tgt ↔
      FrontierInclusion RPL E V ctx D law C cls prog patches iv Q tgt :=
  (transcript_inclusion_iff_obstruction RPL E V ctx D law C cls prog patches iv Q tgt receipt cover).symm.trans
    (transcript_iff_frontier RPL E V ctx D law C cls prog patches iv Q tgt receipt cover)

end AspisRR.BlitzB2aW2
#print axioms AspisRR.BlitzB2aW2.shown_contact_frontier
#print axioms AspisRR.BlitzB2aW2.frozenReceipt_of_journalLink
#print axioms AspisRR.BlitzB2aW2.fixedCover_of_addressInventory
#print axioms AspisRR.BlitzB2aW2.transcript_iff_frontier
#print axioms AspisRR.BlitzB2aW2.obstruction_iff_frontier

#check AspisRR.BlitzB2aW2.journalLink_no_submission_read
#print axioms AspisRR.BlitzB2aW2.journalLink_no_submission_read
