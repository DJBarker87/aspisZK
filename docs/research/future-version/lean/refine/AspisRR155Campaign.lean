import AspisRR155Published

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
variable {O R X : Type}

def tape (_ : Nat) : Fin 1 := 0
def sample (x : Public) (_ : Nat) (_ : Fin 1) : Program Bytes State Public :=
  .ask [] fun _ => .done x
def fallback (x : Public) := proofInput x (fun _ => 0)
def adv (x : Public) : Adversary := .prove_h 0 (fun reply => .output (reply.getD (fallback x)))
def campaign (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sample x) (publishedCode base) tape tape (adv x) 0 [] [] 0 ⟨emptyTable,[],[]⟩)
def sampledHistory (v : State) : History := ⟨put emptyTable [] v,[([],v)],[]⟩
def outcome (x : Public) (c : JointCall SRun) : Outcome :=
  ⟨c.reply.getD (fallback x),[x],[x],0,1⟩

theorem seq_assoc (P : Trace SRun O) (k : O → Trace SRun R) (l : R → Trace SRun X) :
    seq (seq P k) l = seq P (fun o => seq (k o) l) := by
  induction P with
  | done o => rfl
  | ask origin a next ih => simp only [seq]; congr 1; funext v; exact ih v
  | visit x h c next ih => exact congrArg (Trace.visit x h c) ih

theorem run_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O) :
    run H (lift (Tape := SRun) origin P) =
      ((eval H P).1,(eval H P).2,List.replicate (eval H P).1.length origin,[]) := by
  induction P with
  | done o => rfl
  | ask a next ih => simp only [lift,run,eval,ih,List.length_cons,List.replicate_succ]

theorem shape (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) :
    campaign base D x = .ask .sampler [] (fun v =>
      seq (lift .simulator (track (publishedCode base 0 x (sampledHistory v)) (sampledHistory v)))
        (fun rh => .visit x (sampledHistory v) rh.1
          (Round154.Toy.finish (outcome x rh.1)
            (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome x rh.1).forgery)))) := by
  simp only [campaign,VisitTrace.experiment,VisitTrace.game,adv,sample,tape,track,lift,seq,
    invoke,seq_assoc,Round154.Toy.finish_eq,outcome,sampledHistory]
  rfl

/-- The complete campaign has exactly one invocation, with the suffix retained. -/
theorem actual (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public) (H : Bytes → State) :
    let h := sampledHistory (H [])
    let c := (eval H (publishedCode base 0 x h)).2
    let V := AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome x c).forgery
    (run H (campaign base D x)).1 =
      ([],H []) :: (eval H (publishedCode base 0 x h)).1 ++ (eval H V).1 ∧
    (run H (campaign base D x)).2.1.1 = outcome x c ∧
    (run H (campaign base D x)).2.2.2 = [⟨x,h,c,(eval H V).1⟩] := by
  intro h c V
  rw [shape]
  simp only [run,Round97.run_seq,run_lift,track_eval]
  have props := Round154.Toy.finish_properties H (outcome x c) V
  dsimp only [h,c,V] at props
  simp only [run,props.1,props.2.1,props.2.2,List.map_nil,List.nil_append]
  exact ⟨rfl,rfl,rfl⟩

theorem sampler_count (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H (seq (lift origin P) k) log calls).filter
      (fun f => f.origin = .sampler)).length =
      (if origin = .sampler then (eval H P).1.length else 0) +
      ((Round72.cuts H (k (eval H P).2) (log ++ (eval H P).1) calls).filter
        (fun f => f.origin = .sampler)).length := by
  induction P generalizing log with
  | done o => simp only [lift,seq,eval,List.append_nil,List.length_nil,ite_self,zero_add]
  | ask a next ih =>
    simp only [lift,seq,Round72.cuts,eval,List.filter_cons,List.length_cons]
    have rest := ih (H a) (log ++ [(a,H a)])
    simp only [List.append_assoc,List.singleton_append,List.nil_append] at rest
    by_cases eq : origin = .sampler <;> simp [eq] at rest ⊢ <;> omega

theorem finish_sampler (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((Round72.cuts H (Round154.Toy.finish o P) log calls).filter
      (fun f => f.origin = .sampler)).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro cut mem
  have origin := (Round154.Toy.finish_cuts H o P log calls cut mem).2
  simp [origin]

theorem samplerTotal (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : Round75.samplerReads H (campaign base D x) = 1 := by
  rw [shape]
  unfold Round75.samplerReads
  simp only [Round72.cuts,List.filter_cons,decide_true,ite_true,List.length_cons]
  rw [sampler_count]
  simp only [show VisitTrace.Origin.simulator ≠ .sampler from by decide,ite_false,zero_add,
    Round72.cuts,finish_sampler]

theorem honest (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : Round95.HonestRunsClassified (publishedCode base)
      (run H (campaign base D x)).2.2.2 := by
  refine ⟨published_classified base,?_⟩
  rw [(actual base D x H).2.2]
  exact Round95.singleton_satisfier _

theorem budget (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : firstReads emptyTable (eval H (erase (campaign base D x))).1 ≤
      Round89.cellCount 18+1187 := by
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,(actual base D x H).1]
  simp only [List.length_cons,List.length_append]
  have agree : TableAgrees H (sampledHistory (H [])).table := by
    intro a v hit
    by_cases eq : a = []
    · subst a; simpa [sampledHistory,put] using hit.symm
    · simp [sampledHistory,put,eq,emptyTable] at hit
  have completeH := complete_agrees H _ agree
  have cap := (published_provider base).2 0 x (sampledHistory (H [])) H |>.2.2
  rw [completeH] at cap
  let f := (outcome x (eval H (publishedCode base 0 x (sampledHistory (H [])))).2).forgery
  have verifier := AspisR33.verifier_issued D f.stored H f.statement f.proof
  change (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f)).1.length ≤ 1111 at verifier
  dsimp only [f] at verifier
  omega

theorem hashBudget (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) : (eval H (erase (campaign base D x))).2.1.hashCalls ≤ 0 := by
  rw [← run_projection,(actual base D x H).2.1]
  exact le_refl _

theorem saving_le_length (calls : List (Invocation SRun)) (cut : Nat) (id : CommitmentId) :
    Round71.k calls cut id ≤ calls.length := by
  exact (Finset.card_filter_le _ _).trans (by simp only [Finset.card_range]; exact Nat.min_le_right _ _)

theorem ownerBound (base : Leaf) (D : LiteralByteProtocol.Decoder) (x : Public)
    (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign base D x) [] [])[j]? = some cut)
    (_sel : Round110.selector (Round105.prefixOfCut cut) = some s) :
    Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1 := by
  obtain ⟨_,⟨tail,eq⟩⟩ := Round72.cut_prefix H (campaign base D x) [] [] cut (List.mem_of_getElem? hit)
  have len := congrArg List.length eq
  rw [(actual base D x H).2.2] at len
  simp only [List.nil_append,List.length_singleton,List.length_append] at len
  exact (saving_le_length _ _ _).trans (by omega)

#print axioms seq_assoc
#print axioms run_lift
#print axioms shape
#print axioms actual
#print axioms sampler_count
#print axioms finish_sampler
#print axioms samplerTotal
#print axioms honest
#print axioms budget
#print axioms hashBudget
#print axioms saving_le_length
#print axioms ownerBound
end AspisRR.Round155
end
