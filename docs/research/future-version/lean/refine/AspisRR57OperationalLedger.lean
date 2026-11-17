import AspisRR57OccurrenceStream

/-! Provider/joint-law attachment of the chronological occurrence stream.
Linear is a proof invariant, derived for the actual game, not a new contract. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round57
open FS AspisV8PairedCommitment AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
variable {O R : Type}
attribute [local instance] Classical.propDecidable

abbrev finish (tab : Bytes → Option State) (log : List (Bytes × State)) :=
  AspisRR.LazyContext.finalTable tab log

def Linear (H : Bytes → State) : (Bytes → Option State) → List (Bytes × State) → List Cell → Prop
  | _, _, [] => True
  | tab, log, .outside _ a v :: es =>
      v = H a ∧ Linear H (put tab a v) (log ++ [(a,v)]) es
  | tab, log, .call x h c :: es =>
      tab = h.table ∧ log = h.log ∧ c = Round47.replay x h c.privateRun ∧
      c.table = finish tab c.log ∧ Linear H c.table (log ++ c.log) es

theorem finish_append (tab : Bytes → Option State) (a b : List (Bytes × State)) :
    finish tab (a ++ b) = finish (finish tab a) b := by
  exact List.foldl_append

theorem raw_append (a b : List Cell) : raw (a ++ b) = raw a ++ raw b :=
  List.flatMap_append

theorem linear_append (H : Bytes → State) (tab : Bytes → Option State)
    (log : List (Bytes × State)) (a b : List Cell) :
    Linear H tab log (a ++ b) ↔
      Linear H tab log a ∧ Linear H (finish tab (raw a)) (log ++ raw a) b := by
  induction a generalizing tab log with
  | nil => simp [Linear,raw,AspisRR.LazyContext.finalTable]
  | cons e es ih =>
    cases e with
    | outside source a v =>
      simp [Linear,raw,ih,finish_append,AspisRR.LazyContext.finalTable,List.append_assoc,and_assoc]
    | call x h c =>
      simp only [List.cons_append,Linear,raw,List.flatMap_cons]
      constructor
      · rintro ⟨ht,hl,rep,ft,tail⟩
        obtain ⟨head,rest⟩ := (ih c.table (log ++ c.log)).mp tail
        refine ⟨⟨ht,hl,rep,ft,head⟩,?_⟩
        simpa only [finish_append,← ft,List.append_assoc,raw] using rest
      · rintro ⟨⟨ht,hl,rep,ft,head⟩,rest⟩
        refine ⟨ht,hl,rep,ft,(ih _ _).mpr ⟨head,?_⟩⟩
        simpa only [finish_append,← ft,List.append_assoc,raw] using rest

theorem outside_raw (source : VisitTrace.Origin) (log : List (Bytes × State)) :
    raw (log.map (fun av => Cell.outside source av.1 av.2)) = log := by
  induction log with
  | nil => rfl
  | cons av log ih =>
    change av :: raw (log.map (fun av => Cell.outside source av.1 av.2)) = av :: log
    rw [ih]

theorem outside_linear (H : Bytes → State) (source : VisitTrace.Origin)
    (reads : List (Bytes × State)) (consistent : ∀ av ∈ reads, av.2 = H av.1)
    (tab : Bytes → Option State) (log : List (Bytes × State)) :
    Linear H tab log (reads.map (fun av => Cell.outside source av.1 av.2)) := by
  induction reads generalizing tab log with
  | nil => trivial
  | cons av reads ih =>
    exact ⟨consistent av (by simp),ih (fun q hq => consistent q (by simp [hq])) _ _⟩

/-- One actual simulator block: the code's ordinary log is replaced by its
ORIGINAL structured call, whose replay equality follows from joint support. -/
theorem invoke_linear (H : Bytes → State) (n c : Nat)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
    (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table →
      Linear H hh.table hh.log (scan H (k reply hh)) ∧ raw (scan H (k reply hh)) = (VisitTrace.run H (k reply hh)).1) :
    Linear H h.table h.log (scan H (VisitTrace.invoke (code t) x h k)) ∧
      raw (scan H (VisitTrace.invoke (code t) x h k)) = (VisitTrace.run H (VisitTrace.invoke (code t) x h k)).1 := by
  have logged := provider.2 t x h H
  rw [complete_agrees H h.table agree] at logged
  have supported := joint_eval_supported H n (Round47.simulator runs) code law t x h agree
  obtain ⟨weight,mem,_⟩ := supported
  have rep := Round50.supported_replay runs x h (eval H (code t x h)).2 weight mem
  have good := track_agrees H (code t x h) h agree
  rw [track_eval] at good
  have rest := tail (eval H (code t x h)).2.reply
    ⟨finish h.table (eval H (code t x h)).1,h.log ++ (eval H (code t x h)).1,h.replies⟩ good
  simp only [VisitTrace.invoke,scan_seq,scan_lift_simulator,List.nil_append,VisitTrace.erase_lift,track_eval,scan]
  constructor
  · exact ⟨rfl,rfl,rep,by simpa only [logged.1] using logged.2.1,by simpa only [logged.1,logged.2.1,finish,AspisRR.LazyContext.finalTable] using rest.1⟩
  · rw [raw,List.flatMap_cons,trace_log_seq,congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift,track_eval]
    simp only [logged.1,scan,VisitTrace.run]
    congr 1
    simpa only [raw,finish,AspisRR.LazyContext.finalTable] using rest.2

theorem game_linear (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    let T := VisitTrace.game sample code nc pc adv j xs hs q h
    Linear H h.table h.log (scan H T) ∧ raw (scan H T) = (VisitTrace.run H T).1 := by
  induction adv generalizing j xs hs q h with
  | output f => exact ⟨True.intro,rfl⟩
  | hash a k ih =>
    have rest := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
    exact ⟨⟨rfl,rest.1⟩,congrArg (List.cons (a,H a)) rest.2⟩
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game,if_pos rel]
      apply invoke_linear H n c runs code provider law (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
    · simp only [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
    simp only [VisitTrace.game,scan_seq,VisitTrace.erase_lift,track_eval]
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good
    have rest := invoke_linear H n c runs code provider law (pc j) (eval H (sample i (nc j))).2
      ⟨finish h.table (eval H (sample i (nc j))).1,h.log ++ (eval H (sample i (nc j))).1,h.replies⟩ good
      (fun reply hh => VisitTrace.game sample code nc pc (k reply) (j+1)
        ((eval H (sample i (nc j))).2::xs) ((eval H (sample i (nc j))).2::hs) q
        ⟨hh.table,hh.log,hh.replies ++ [reply]⟩)
      (fun reply hh good' => ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good')
    rw [scan_lift_outside H .sampler (by decide),track_eval]
    constructor
    · apply (linear_append H h.table h.log _ _).mpr
      exact ⟨outside_linear H .sampler _ (FS.eval_consistent H _) _ _,by simpa only [outside_raw,finish,AspisRR.LazyContext.finalTable] using rest.1⟩
    · rw [raw_append,outside_raw,trace_log_seq]
      rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift,track_eval]
      dsimp only
      congr 1
      simpa only [finish,AspisRR.LazyContext.finalTable] using rest.2

/-- The ONE actual experiment. Only the existing provider and joint-law rows
are retained. No budget, well-formed-tree, visibility or freshness premise. -/
theorem operational_linear (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Linear H emptyTable [] (scan H T) ∧ raw (scan H T) = (VisitTrace.run H T).1 := by
  intro T
  have head := game_linear H n c sample runs code provider law nc pc adv 0 [] [] 0
    ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)
  simp only [T,VisitTrace.experiment,scan_seq,VisitTrace.erase_lift,scan]
  rw [scan_lift_outside H .verifier (by decide)]
  simp only [List.append_nil]
  constructor
  · apply (linear_append H _ _ _ _).mpr
    exact ⟨head.1,outside_linear H .verifier _ (FS.eval_consistent H _) _ _⟩
  · rw [raw_append,head.2,outside_raw,trace_log_seq,trace_log_seq]
    rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift]
    simp only [VisitTrace.run,List.append_nil]
    congr 1
    rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_lift]

#print axioms finish_append
#print axioms raw_append
#print axioms linear_append
#print axioms outside_raw
#print axioms outside_linear
#print axioms invoke_linear
#print axioms game_linear
#print axioms operational_linear
end AspisRR.Round57
end
