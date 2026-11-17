import AspisRR40FixedObserver

/-! Same-site comparison on the instrumented model. No source conformance
or small-event premise is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round41
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace AspisRR.KSSelectedScan
open AspisRR.FinalTranscriptClassifier
open AspisR1.DecodedFirstReadUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable
variable {Tape Seed O R X M C Y : Type}

/-- Removing earlier occurrences changes only the site's absolute index.
The before-table, address, answer and completion suffix are literally retained. -/
theorem scan_suffix (dec : Dec X M C Bytes State Y)
    (pre rows : List (Bytes × State)) (n : Nat) (t : Table Bytes State)
    (s : Site Bytes State) (member : s ∈ scan dec n t (pre ++ rows))
    (lower : n + pre.length ≤ s.index) :
    s ∈ scan dec (n + pre.length) (applyTrace t pre) rows := by
  induction pre generalizing n t with
  | nil => simpa [applyTrace] using member
  | cons av pre ih =>
    rcases av with ⟨a,v⟩
    simp only [List.cons_append, scan, List.mem_append] at member
    rcases member with head | tail
    · split_ifs at head with gate
      · have eq := List.mem_singleton.mp head
        subst s
        simp only [List.length_cons] at lower
        omega
      · cases head
    · have h := ih (n+1) (put t a v) tail (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using lower)
      simpa [applyTrace, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem run_seq_origins (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R) :
    (run H (seq P k)).2.2.1 = (run H P).2.2.1 ++
      (run H (k (eval H (erase P)).2)).2.2.1 := by
  induction P with
  | done o => rfl
  | ask origin a next ih => simp only [seq, run, erase, eval, ih, List.cons_append]
  | visit x h r next ih => exact ih

theorem run_lift_origins (H : Bytes → State) (origin : Origin) (P : Program Bytes State O) :
    (run H (lift (Tape := Tape) origin P)).2.2.1 =
      List.replicate (eval H P).1.length origin := by
  induction P with
  | done o => rfl
  | ask a next ih => simp only [lift, run, eval, List.length_cons, ih, List.replicate_succ]

/-- Every prior read has its actual non-verifier origin, including refused
calls and sampler work. No assumption on the code's query count is needed. -/
theorem game_no_verifier (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    .verifier ∉ (run H (VisitTrace.game sample code nc pc adv j xs hs q h)).2.2.1 := by
  induction adv generalizing j xs hs q h with
  | output f => simp [VisitTrace.game, run]
  | hash a k ih => simpa [VisitTrace.game, run] using ih (H a) j xs hs (q+1) _
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game, if_pos rel, invoke, run_seq_origins, run_lift_origins,
        List.mem_append, List.mem_replicate, reduceCtorEq, and_false, false_or, run]
      exact ih _ _ _ _ _ _
    · simpa only [VisitTrace.game, if_neg rel] using ih none (j+1) (x::xs) hs q _
  | prove_h i k ih =>
    simp only [VisitTrace.game, invoke, run_seq_origins, run_lift_origins, List.mem_append,
      List.mem_replicate, reduceCtorEq, and_false, false_or, run]
    exact ih _ _ _ _ _ _

/-- An actual verifier origin starts after ALL prior game occurrences. -/
theorem verifier_index_after_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat)
    (atOrigin : (run H (VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).2.2.1[i]? = some .verifier) :
    (eval H (erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).1.length ≤ i := by
  let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have no := game_no_verifier sample code nc pc adv H 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have len := origins_length H G
  have logs := congrArg Prod.fst (run_projection H G)
  change (run H (VisitTrace.experiment D dV_aspisR33 G)).2.2.1[i]? = some .verifier at atOrigin
  rw [VisitTrace.experiment, run_seq_origins] at atOrigin
  by_contra low
  have low' : ¬ (eval H (erase G)).1.length ≤ i := low
  have within : i < (run H G).2.2.1.length := by rw [len, logs]; omega
  rw [List.getElem?_append, if_pos within] at atOrigin
  exact no (List.mem_of_getElem? atOrigin)

/-- The ledger's output is the table BEFORE the rows and exactly their log. -/
theorem ledger_output (D : LiteralByteProtocol.Decoder) (A : Prover) (H : Bytes → State) :
    (eval H (Round32.rowCampaign D A)).2 =
      (applyTrace emptyTable (eval H (canon A)).1,
        (eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1) := by
  simp only [Round32.rowCampaign, VerifierPrefix.campaign, VerifierPrefix.suffix,
    eval_bind, Operational.track_eval, eval, List.append_nil]
  simpa only [List.nil_append, LazyContext.finalTable] using congrArg
    (fun t => (t,(eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1))
    (KSCanonicalCap.finalTable_eq_applyTrace emptyTable (eval H (canon A)).1)

/-- The SAME selected site, including its suffix, is in the one-charge row
ledger. This uses its actual origin and never admits terminal-only starts. -/
theorem same_site_ledger
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let P := erase (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let T := VisitTrace.experiment D dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let A := Round34.forgeryProver P
    ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
      (eval H (ChargePrefix.charged D A)).1,
      (run H T).2.2.1[s.index]? = some .verifier →
      siteHit AspisRows40.FinalStarts.decFinal
        (FinalClassifier (fun _ => Round35.exactWhole D A (snapshot H T)) (snapshot H T).output) s →
      s ∈ scan AspisRows40.FinalStarts.decFinal (eval H (canon A)).1.length
        (eval H (Round32.rowCampaign D A)).2.1 (eval H (Round32.rowCampaign D A)).2.2 ∧
      VerifierPrefix.score (eval H (Round32.rowCampaign D A)).2 = 1 := by
  intro P T A s member origin hit
  have lower := verifier_index_after_game sample code nc pc adv D H s.index origin
  have prior : (eval H (canon A)).1 = (eval H P).1 := by
    simp only [A, canon_eval, Round34.forgeryProver, eval_bind, eval, List.append_nil]
  have trace : (eval H (ChargePrefix.charged D A)).1 =
      (eval H (canon A)).1 ++ (eval H (VerifierPrefix.rows D (eval H (canon A)).2)).1 := by
    simp only [ChargePrefix.charged_eval, ChargePrefix.base_trace,
      VerifierPrefix.rows, eval_bind, eval, List.append_nil]
  rw [trace] at member
  have selected := scan_suffix AspisRows40.FinalStarts.decFinal _ _ 0 emptyTable s member
    (by simpa only [Nat.zero_add, prior] using lower)
  simp only [Nat.zero_add] at selected
  rw [ledger_output]
  refine ⟨selected, ?_⟩
  have causal : siteHit AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) s := by
    obtain ⟨own,pend,g,p,m,c,decoded,follow,bad⟩ := hit
    exact ⟨own,pend,g,p,m,c,decoded,follow,bad.1⟩
  have hh := (hit_iff AspisRows40.FinalStarts.decFinal
    (AspisCharge40.classifier40 AspisOneTx.decodePairS)
    (eval H (canon A)).1.length _ _).mpr ⟨s,selected,causal⟩
  exact if_pos hh

#print axioms scan_suffix
#print axioms run_seq_origins
#print axioms run_lift_origins
#print axioms game_no_verifier
#print axioms verifier_index_after_game
#print axioms ledger_output
#print axioms same_site_ledger
#check @same_site_ledger
end AspisRR.Round41
end
