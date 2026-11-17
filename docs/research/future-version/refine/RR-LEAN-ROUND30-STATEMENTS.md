# Round 30 — UNCOMPILED draft statements

Status: target not yet established. No new theorem is claimed established. The host HOLD prevented every compile launch. The following source is preserved for review and the next focused run; the .lean files remain UNTRACKED and are NOT part of the source landing. #check and #print axioms commands below have NOT run. No axiom result is claimed.

## AspisRR30KSInterpreterTransport (DRAFT)

Local file `docs/research/future-version/lean/refine/AspisRR30KSInterpreterTransport.lean`; SHA256 `76ddd0bafa648661dd7a4af609e8dc2dcb10e5dac823a8507e52072fda956840`. Full numbered draft source:

```lean
  1  import AspisRR30SamplerAttachment
  2  import AspisRRRootSplit
  3  
  4  /-! Exact complete-log failure-event law at the repaired operational
  5  interpreter. This transports the event, not an unproved small failure mass.
  6  In particular it does not infer a final classifier hit from KSFailure. -/
  7  set_option autoImplicit false
  8  noncomputable section
  9  namespace AspisRR.VisitTrace
 10  open FS AspisV8PairedCommitment
 11  open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 12  open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 13  open AspisRR.Repaired AspisRR.Operational AspisRR.HonestIdeal
 14  open AspisR1 OraclePortStoredExperimentC4
 15  variable {Tape : Type}
 16  
 17  /-- Every score of the output AND complete oracle log has the same law.
 18  Private instrumentation and origin tags are analysis-only. -/
 19  theorem observed_run_score (P : Trace Tape (Outcome × Bool))
 20      (score : Run → ℚ) :
 21      lazyMean (observe P) emptyTable (fun r => score (r.2.log,r.2.output)) =
 22        lazyMean (erase P) emptyTable score := by
 23    apply OracleProgramLawExt.lazyMean_eq_of_eval
 24    intro H
 25    rw [eval_observe]
 26    change score ((run H P).1,(run H P).2.1) = score (eval H (erase P))
 27    rw [run_projection]
 28  
 29  /-- FreshKS, including the extractor on its OWN full log, is transported to
 30  exactly the witness-free joint operational run. The only Prop premises are
 31  the existing valid-sampler and operational-realization contracts. -/
 32  theorem operational_freshKS_mass (n : Nat)
 33      (sample : Nat → Fin n → Program Bytes State (Public × Witness))
 34      (valid : ∀ i s, ValidSample (sample i s))
 35      (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 36      (sim : Fin n → Public → History → Program Bytes State Reply)
 37      (realization : OperationalRealizationFixed n code sim)
 38      (nc pc : Nat → Fin n) (adv : Adversary)
 39      (D : LiteralByteProtocol.Decoder) (d : Decision)
 40      (produced : Run → List State) :
 41      let P := experiment D d (game (fun i s => publicOnly (sample i s)) code nc pc
 42        adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 43      lazyMean (observe P) emptyTable
 44          (fun r => coinScore (AspisRR.RootSplit.FreshKS produced) (r.2.log,r.2.output)) =
 45        lazyMean (AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
 46          ⟨emptyTable,[],[]⟩)) emptyTable (coinScore (AspisRR.RootSplit.FreshKS produced)) := by
 47    intro P
 48    rw [observed_run_score]
 49    rw [operational_endpoint n sample valid code sim realization nc pc adv D d]
 50  
 51  #check @observed_run_score
 52  #print axioms observed_run_score
 53  #check @operational_freshKS_mass
 54  #print axioms operational_freshKS_mass
 55  end AspisRR.VisitTrace
 56  end
```

## AspisRR30SamplerAttachment (DRAFT)

Local file `docs/research/future-version/lean/refine/AspisRR30SamplerAttachment.lean`; SHA256 `120f5457f3a5597f09e5e5f06cc012e4946c38a1d99d2d1f74585548b143bd9e`. Full numbered draft source:

```lean
  1  import AspisRR29VerifierLocalization
  2  
  3  /-! Exact operational sampler event attachment. This retains the complete
  4  later oracle log; it does not supply the missing honest sampler instance or
  5  identify its algebraic parameters with OpeningSamplerBound. -/
  6  set_option autoImplicit false
  7  noncomputable section
  8  namespace AspisRR.VisitTrace
  9  open FS FS2 R0C.V3 AspisV8PairedCommitment
 10  open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11  open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12  open AspisRR.Repaired AspisRR.Operational
 13  open AspisR1 OraclePortStoredExperimentC4
 14  variable {Tape Seed O X M C Y : Type}
 15  attribute [local instance] Classical.propDecidable
 16  
 17  /-- The actual sampler call contributes precisely starts in its own reads,
 18  with all later reads available for completion, OR a later sampler start.
 19  The tracking history and the start table are kept distinct. -/
 20  theorem sampler_call_attachment
 21      (dec : Dec X M C Bytes State Y)
 22      (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 23      (sample : Program Bytes State Public) (h : History)
 24      (k : Public × History → Trace Tape O) (H : Bytes → State)
 25      (t : Table Bytes State) (after : List (Bytes × State)) :
 26      let r := eval H (track sample h)
 27      OriginHit .sampler dec bad H (seq (lift .sampler (track sample h)) k) t after ↔
 28        PrefixHit dec bad t (eval H sample).1
 29          ((eval H (erase (k r.2))).1 ++ after) ∨
 30        OriginHit .sampler dec bad H (k r.2)
 31          (advance t (eval H sample).1) after := by
 32    intro r
 33    rw [originHit_seq, originHit_lift]
 34    simp only [true_and, erase_lift, track_eval]
 35  
 36  /-- The verifier contributes no sampler-origin starts, but ALL of its reads
 37  remain available to complete starts in the preceding game. -/
 38  theorem final_sampler_game
 39      (sample : Nat → Seed → Program Bytes State Public)
 40      (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 41      (nc pc : Nat → Seed) (adv : Adversary)
 42      (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
 43      let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
 44      let E := experiment D d G
 45      FinalOriginHit .sampler whole (snapshot H E) ↔
 46        OriginHit .sampler AspisRows40.FinalStarts.decFinal
 47          (FinalClassifier whole (snapshot H E).output) H G emptyTable
 48          (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 := by
 49    intro G E
 50    change LoggedHit .sampler _ _ (run H E).2.2.1 emptyTable (run H E).1 ↔ _
 51    rw [loggedHit_eq]
 52    change OriginHit .sampler _ _ H (seq G _) emptyTable [] ↔ _
 53    rw [originHit_seq, originHit_seq, originHit_lift]
 54    simp only [OriginHit, mark, AspisRR.MarkedMass.Hit, reduceCtorEq, false_and,
 55      false_or, or_false, erase, erase_seq, erase_lift, eval_bind, eval, List.append_nil]
 56  
 57  #check @sampler_call_attachment
 58  #print axioms sampler_call_attachment
 59  #check @final_sampler_game
 60  #print axioms final_sampler_game
 61  end AspisRR.VisitTrace
 62  end
```
