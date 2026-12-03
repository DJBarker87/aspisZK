import AspisRRBlitzB2aAccepted

/-! Exact reduction of the final theorem's hTr to three remaining geometries.
No assertion that the residual or provider receipts hold is made here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
  AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision

/-- Terminal-only contact, initial-frame contact, or a patched predecessor.
For ordinary row contacts with a raw predecessor this proposition is unnecessary:
`programmed_row_contact` proves the target hit directly. -/
def ContactObstruction (D : Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (q : Bytes) : Prop :=
  (¬ ∃ n, n < 40 ∧ q ∈ (eval (effective ps H)
    (rowProgram D (effective ps H) i n)).1.map Prod.fst) ∨ RowObstruction D H ps i q

variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier O : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)
variable (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
variable (patches : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → List (Bytes × State × Nat))

/-- Operational receipt to derive from the interpreter: freeze the patch
table during a verifier invocation, recover acceptance and its read, and embed
unpatched reads into the coupled lane log. No reuse exclusion is assumed. -/
def FrozenVerifierReceipt : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins) (pos j : Nat) (pub : Input) (q : Bytes) (k : Nat),
    let J := simJournal RPL E ctx C {d with oracle := H}
    FailAtC RPL V RelS (extF D c) J pos j pub →
    Aux.patchedRead (.verifier j) q k ∈ auxOf J → ShownBy RPL J k q → cls .transcript q →
    let G := effective (patches d H j) H
    (eval G (AspisR33.HitMass.verifier D dsep pub)).2 = true ∧
      q ∈ (verifierLog D G pub).map Prod.fst ∧
      ∀ a ∈ (verifierLog D G pub).map Prod.fst,
        findPatch (patches d H j) a = none → (a, H a) ∈ (eval H (prog d)).1

/-- Provider premise. `tgt d` is outside the quantifier over the later oracle
H. Covering only the H-selected successful retry is insufficient; coins must
supply a fixed cover of all possible selected points. This deliberately covers
the parser outputs actually used by the row theorem, not just patch answers.
No such premise follows from the generic ProgProvider interface. -/
def FixedShownTargetCover (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
    ParsedTargetCover (fun q => ∃ k, ShownBy RPL (simJournal RPL E ctx C {d with oracle := H}) k q ∧
      cls .transcript q) (tgt d)

/-- A subevent of the original transcript failure: a shown transcript contact
has one of the three geometries that the row-local proof does not discharge. -/
def ObstructedTranscriptFailure (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins) : Prop :=
  let J := simJournal RPL E ctx C {d with oracle := H}
  ∃ pos j pub q k, FailAtC RPL V RelS (extF D c) J pos j pub ∧
    Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownBy RPL J k q ∧ cls .transcript q ∧
    ContactObstruction D H (patches d H j) pub q

/-- Named remaining security obligation. The general row-chain obligation has
been removed; terminal-only, initial, and patched-predecessor contacts remain. -/
def ObstructionInclusion (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ObstructedTranscriptFailure RPL E V ctx D C cls patches d H c →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))

theorem obstructed_is_failure (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (c : Coins)
    (h : ObstructedTranscriptFailure RPL E V ctx D C cls patches d H c) :
    ShownKindFailureC RPL V RelS (extF D c) cls .transcript
      (simJournal RPL E ctx C {d with oracle := H}) := by
  obtain ⟨pos, j, pub, q, k, hf, hp, hs, ht, _⟩ := h
  exact ⟨pos, j, pub, hf, q, k, hp, hs, ht⟩

/-- Supplies the hTr argument of rr_delivered_generic_final_reuse. The only
event-inclusion premise is now on the explicitly restricted subevent. -/
theorem transcript_inclusion_of_obstruction (iv : State) (Q : Nat)
    (tgt : Draw Secrets Bytes State Seed → List State)
    (receipt : FrozenVerifierReceipt RPL E V ctx D law C cls prog patches)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (residual : ObstructionInclusion RPL E V ctx D law C cls prog patches iv Q tgt) :
    TranscriptInclusion RPL E V ctx D law C cls prog iv Q tgt := by
  classical
  intro d hd H c failure
  obtain ⟨pos, j, pub, hf, q, k, hp, hs, ht⟩ := failure
  obtain ⟨accepted, _, embed⟩ := receipt d hd H c pos j pub q k hf hp hs ht
  have obstruct (h : ContactObstruction D H (patches d H j) pub q) :
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d)) :=
    residual d hd H c ⟨pos, j, pub, q, k, hf, hp, hs, ht, h⟩
  by_cases rows : ∃ n, n < 40 ∧ q ∈ (eval (effective (patches d H j) H)
      (rowProgram D (effective (patches d H j) H) pub n)).1.map Prod.fst
  · obtain ⟨n, hn, hq⟩ := rows
    rcases programmed_row_contact D H (patches d H j) pub (eval H (prog d)) accepted embed
      _ (tgt d) (cover d hd H) n hn q hq ⟨k, hs, ht⟩ with ho | hit
    · exact obstruct (Or.inr ho)
    · exact Or.inr hit
  · exact obstruct (Or.inl rows)

/-- Exact equivalence under the operational/provider receipts, so the smaller
residual can be used in place of hTr without changing the final probability bound. -/
theorem transcript_inclusion_iff_obstruction (iv : State) (Q : Nat)
    (tgt : Draw Secrets Bytes State Seed → List State)
    (receipt : FrozenVerifierReceipt RPL E V ctx D law C cls prog patches)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt) :
    TranscriptInclusion RPL E V ctx D law C cls prog iv Q tgt ↔
      ObstructionInclusion RPL E V ctx D law C cls prog patches iv Q tgt := by
  constructor
  · intro h d hd H c ho
    exact h d hd H c (obstructed_is_failure RPL E V ctx D C cls patches d H c ho)
  · exact transcript_inclusion_of_obstruction RPL E V ctx D law C cls prog patches iv Q tgt receipt cover

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.transcript_inclusion_of_obstruction
#check AspisRR.BlitzB2a.transcript_inclusion_iff_obstruction
#print axioms AspisRR.BlitzB2a.obstructed_is_failure
#print axioms AspisRR.BlitzB2a.transcript_inclusion_of_obstruction
#print axioms AspisRR.BlitzB2a.transcript_inclusion_iff_obstruction
