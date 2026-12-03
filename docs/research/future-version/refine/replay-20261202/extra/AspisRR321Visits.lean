import AspisRR321Classified
import AspisRR320Model
import AspisRR231Visits

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round224 (VAgree vagree_lift vagree_invoke vagree_member)
attribute [local instance] Classical.propDecidable

/-- A structural invariant proved below; never an endpoint assumption. -/
def CodeVisits {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape)) : Trace Tape O → Prop
  | .done _ => True
  | .ask _ a next => CodeVisits H code (next (H a))
  | .visit x h r next => (∃ seed, r = (eval H (code seed x h)).2) ∧ CodeVisits H code next

theorem codeVisits_lift {Seed Tape O R : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : CodeVisits H code (k (eval H P).2)) : CodeVisits H code (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem codeVisits_invoke {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (seed : Seed)
    (x : Public) (h : History) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, CodeVisits H code (k reply hh)) :
    CodeVisits H code (invoke (code seed) x h k) := by
  unfold invoke
  apply codeVisits_lift
  rw [track_eval]
  exact ⟨⟨seed,rfl⟩,tail _ _⟩

theorem codeVisits_subRun {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ i hh qq, CodeVisits H code (k (i,hh,qq))) :
    CodeVisits H code (seq (subRun P h q) k) := by
  induction P generalizing h q with
  | done i => exact tail i h q
  | ask a next ih => exact ih (H a) _ _

theorem gameNK_codeVisits {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) :
    CodeVisits H code (gameNKAt sample code nc pc D d C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih => exact ih (H a) _ _ _ _ _ _
  | call f ih =>
    apply codeVisits_lift
    apply codeVisits_invoke
    intro reply hh
    exact ih reply _ _ _ _ _ _
  | submit P f ih =>
    apply codeVisits_subRun
    intro inp hh qq
    apply codeVisits_lift
    exact ih _ _ _ _ _ _ _

theorem codeVisits_member {Seed Tape O : Type} (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (P : Trace Tape O) (good : CodeVisits H code P) (v : Invocation Tape)
    (hv : v ∈ (run H P).2.2.2) : ∃ seed, v.call = (eval H (code seed v.publicInput v.history)).2 := by
  induction P with
  | done o => cases hv
  | ask origin a next ih => exact ih (H a) good hv
  | visit x h r next ih =>
    rcases List.mem_cons.mp hv with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

theorem gameNK_vagree {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (agree : TableAgrees H h.table) :
    VAgree H (gameNKAt sample code nc pc D d C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih =>
    exact ih (H a) _ _ _ _ _ _ (agrees_put H h.table agree a)
  | call f ih =>
    apply vagree_lift
    have good := track_agrees H (sample j (nc j)) h agree
    rw [track_eval] at good ⊢
    apply vagree_invoke H (code (pc j)) _ _ good
    intro reply hh good'
    exact ih reply _ _ _ _ _ _ good'
  | submit P f ih =>
    apply Round231.vagree_subRun H P h q agree
    intro inp hh qq good
    apply vagree_lift
    have good' := track_agrees H (AspisR33.HitMass.verifier D d inp) hh good
    rw [track_eval] at good' ⊢
    exact ih _ _ _ _ _ _ _ good'

theorem genNK_visit_agree (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    TableAgrees H v.history.table := by
  apply vagree_member H _ _ v hv
  apply gameNK_vagree
  intro a w h
  simp [Round168.Fixed.initial, emptyTable] at h

theorem genNK_visit_code (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    ∃ seed : Fin 1, v.call = (eval H (callCodeN node tape seed v.publicInput v.history)).2 := by
  exact codeVisits_member H _ _ (gameNK_codeVisits H _ _ _ _ _ _ _ _ _ _ _ _ _) v hv

/-- Actual visits retain the issued log, at all public-input and rejection cases. -/
theorem call_log_eq (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (agree : TableAgrees H h.table) :
    (eval H (callCodeN node tape seed x h)).2.log =
      (eval H (callCodeN node tape seed x h)).1 := by
  simp only [callCodeN, publishedCode, published_eval, Round163Core.publish]
  by_cases pub : Round84.SourcePublic x
  · have logged := joint_replay_log node (Round196.saltsN tape h)
      (Round196.baseN h.replies.length) 18 x pub h H
    rw [complete_agrees H h.table agree] at logged
    exact logged
  · simp [codeAt,jointCode,pub,eval,Round320.replay,Round320.execute]

theorem genNK_visit_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind node v.publicInput v.history v.call v.call.log i a w kind := by
  have agree := genNK_visit_agree node tape C D d H v hv
  obtain ⟨seed,hc⟩ := genNK_visit_code node tape C D d H v hv
  rw [hc,call_log_eq node tape seed v.publicInput v.history H agree] at read ⊢
  have good := published_reads_classified node width head (Round196.saltsN tape v.history)
    (Round196.baseN v.history.replies.length) seed v.publicInput v.history H i a w
  rw [complete_agrees H v.history.table agree] at good
  exact good read

theorem item29_genNK_visit_reads_classified {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind item29Node v.publicInput v.history v.call v.call.log i a w kind :=
  genNK_visit_reads_classified item29Node item29_node_length item29_head tape C D _ H v hv i a w read

#print axioms codeVisits_lift
#print axioms codeVisits_invoke
#print axioms codeVisits_subRun
#print axioms gameNK_codeVisits
#print axioms codeVisits_member
#print axioms gameNK_vagree
#print axioms genNK_visit_agree
#print axioms genNK_visit_code
#print axioms call_log_eq
#print axioms genNK_visit_reads_classified
#print axioms item29_genNK_visit_reads_classified
end AspisRR.Round321
end
