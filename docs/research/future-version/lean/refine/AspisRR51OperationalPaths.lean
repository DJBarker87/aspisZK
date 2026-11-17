import AspisRR51AcceptedPath

/-! HonestCodeWellFormed is transported through the actual game. No caller
supplies a well-formedness certificate for an independently chosen visit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round51
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open AspisRR.Operational VisitTrace Round50
variable {Seed O R : Type}

/-- Proof-local induction predicate, derived from HonestCodeWellFormed below. -/
def WellFormedVisits (H : Bytes → State) : VisitTrace.Trace SRun O → Prop
  | .done _ => True
  | .ask _ a next => WellFormedVisits H (next (H a))
  | .visit x h call next =>
      (Round49.WellFormedCommit x h call.privateRun ∧ WellFormedTree x h call.privateRun) ∧
        WellFormedVisits H next

theorem wellformed_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
    (tail : WellFormedVisits H (k (eval H P).2)) :
    WellFormedVisits H (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem wellformed_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
    (k : O → VisitTrace.Trace SRun R) (head : WellFormedVisits H P)
    (tail : WellFormedVisits H (k (eval H (VisitTrace.erase P)).2)) :
    WellFormedVisits H (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩

theorem wellformed_invoke (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code) (seed : Seed) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → WellFormedVisits H (k reply hh)) :
    WellFormedVisits H (invoke (code seed) x h k) := by
  unfold invoke
  apply wellformed_lift
  have good := track_agrees H (code seed x h) h agree
  have wf := honest seed x h H
  rw [complete_agrees H h.table agree] at wf
  rw [track_eval] at good ⊢
  exact ⟨wf,tail _ _ good⟩

theorem wellformed_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    WellFormedVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
    exact ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply wellformed_invoke H code honest (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply wellformed_lift
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good ⊢
    apply wellformed_invoke H code honest (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'

theorem wellformed_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
    (good : WellFormedVisits H T) (v : Invocation SRun)
    (member : v ∈ (VisitTrace.run H T).2.2.2) :
    Round49.WellFormedCommit v.publicInput v.history v.call.privateRun ∧
      WellFormedTree v.publicInput v.history v.call.privateRun := by
  induction T with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) good member
  | visit x h call next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

/-- Actual saved historical leaves have recorded paths in the full operational
log, using precisely the named honest-code, provider and joint-law premises. -/
theorem operational_historical_paths (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ v ∈ (VisitTrace.run H T).2.2.2, ∀ t l,
      Round49.Saved v.call.privateRun t l →
      ∃ depth, ∃ path : Path (BinMultiproof.slots depth l.position),
        foldPath H path (H l.address) = l.root ∧
        RecordedInputs H (eval H (VisitTrace.erase T)).1
          (BinMerkle32Leaf.fullTrace H path l.address) := by
  intro T v member t l saved
  have wf : WellFormedVisits H T := by
    apply wellformed_seq H _ _ (wellformed_game H sample code honest nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply wellformed_lift
    trivial
  have included := operational_shared_log H n c sample runs code provider law nc pc adv D d v member
  have consistent : ∀ q ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
      q.2 = H q.1 := fun q hq => FS.eval_consistent H _ q (included.subset hq)
  obtain ⟨depth,path,root,reads⟩ := historical_path H v.publicInput v.history v.call.privateRun
    consistent (wellformed_member H T wf v member).2 t l saved
  exact ⟨depth,path,root,fun a ha => included.subset (reads a ha)⟩

#print axioms wellformed_lift
#print axioms wellformed_seq
#print axioms wellformed_invoke
#print axioms wellformed_game
#print axioms wellformed_member
#print axioms operational_historical_paths
end AspisRR.Round51
end
