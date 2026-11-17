# Round 73 complete statements and hypothesis audit

Obligation 8 remains OPEN. These are deterministic operational model read/cut attachments, not a pre-draw instance selector, accepted coverage transport to prior inventories, probability law, source refinement, join, or endpoint. Full definitions and theorem statements follow, including every premise.

indexed_cut takes an actual cut lookup. read_attachment takes an actual read lookup. occurrence_cut and occurrence_information take actual cut membership and an explicit non-simulator origin; this is necessary because Round57 represents simulator reads inside completed structured calls, not outside cells. opened_cap takes an actual cut lookup and the existing Round71 per-invocation OpeningBudget. transcript_query_attachment and first_transcript_query take only membership in the actual row31 sampler-chain read list, not an independently supplied transcript decoder. The input outcome and chain are computed from G and H. No theorem adds honest-code, provider, challenge-law, prior-coverage or pre-answer-selection assumptions. All remaining parameters are DATA.

## AspisRR73QueryOccurrences.lean

```lean
   1 import AspisRR72PriorCutAudit
   2 
   3 /-! Indexed attachment of every actual read occurrence. This does not select
   4 an instance from a challenge address or move terminal coverage to a prior cut. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round73
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4
  14 variable {O : Type}
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Index, rather than address membership, preserves repeated/cache reads. -/
  18 theorem indexed_cut (H : Bytes → State) (T : Trace SRun O)
  19     (log : List (Bytes × State)) (calls : List (Invocation SRun))
  20     (i : Nat) (f : Round72.QueryCut)
  21     (atCut : (Round72.cuts H T log calls)[i]? = some f) :
  22     f.beforeLog.length = log.length + i ∧ f.answer = H f.address ∧
  23       (VisitTrace.run H T).1[i]? = some (f.address,f.answer) ∧
  24       (VisitTrace.run H T).2.2.1[i]? = some f.origin := by
  25   induction T generalizing log calls i with
  26   | done o => simp [Round72.cuts] at atCut
  27   | ask origin a next ih =>
  28     cases i with
  29     | zero =>
  30       have eq : f = ⟨origin,a,H a,log,calls⟩ := by
  31         simpa [Round72.cuts] using atCut.symm
  32       subst f
  33       simp [VisitTrace.run]
  34     | succ i =>
  35       have tail : (Round72.cuts H (next (H a)) (log ++ [(a,H a)]) calls)[i]? = some f := by
  36         simpa only [Round72.cuts,List.getElem?_cons_succ] using atCut
  37       obtain ⟨len,ans,read,source⟩ := ih (H a) _ calls i tail
  38       exact ⟨by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,
  39         ans,read,source⟩
  40   | visit x h c next ih =>
  41     change (Round72.cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]))[i]? = some f at atCut
  42     exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) i atCut
  43 
  44 /-- Every log index has its own strict pre-answer cut, for ALL origins. -/
  45 theorem read_attachment (H : Bytes → State) (T : Trace SRun O)
  46     (i : Nat) (a : Bytes) (v : State)
  47     (read : (VisitTrace.run H T).1[i]? = some (a,v)) :
  48     ∃ f, (Round72.cuts H T [] [])[i]? = some f ∧
  49       f.address = a ∧ f.answer = v ∧ f.beforeLog.length = i ∧
  50       (VisitTrace.run H T).2.2.1[i]? = some f.origin ∧
  51       (∃ suffix, (VisitTrace.run H T).1 = f.beforeLog ++ (a,v) :: suffix) ∧
  52       (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  53   have mapped := congrArg (fun xs : List (Bytes × State) => xs[i]?)
  54     (Round72.cuts_log H T [] [])
  55   rw [List.getElem?_map,read] at mapped
  56   cases eq : (Round72.cuts H T [] [])[i]? with
  57   | none => simp [eq] at mapped
  58   | some f =>
  59     have pair : (f.address,f.answer) = (a,v) := by simpa [eq] using mapped
  60     have info := indexed_cut H T [] [] i f eq
  61     have member := List.mem_of_getElem? eq
  62     have pref := Round72.cut_prefix H T [] [] f member
  63     exact ⟨f,rfl,congrArg Prod.fst pair,congrArg Prod.snd pair,
  64       by simpa using info.1,info.2.2.2,
  65       by simpa [pair] using pref.1,by simpa using pref.2⟩
  66 
  67 /-- Non-simulator reads have exactly their Round57 occurrence and prior
  68 completed calls. Simulator reads remain inside the structured call ledger. -/
  69 theorem occurrence_cut (H : Bytes → State) (T : Trace SRun O)
  70     (log : List (Bytes × State)) (calls : List (Invocation SRun))
  71     (f : Round72.QueryCut) (member : f ∈ Round72.cuts H T log calls)
  72     (outside : f.origin ≠ .simulator) :
  73     ∃ before after,
  74       Round57.scan H T = before ++ .outside f.origin f.address f.answer :: after ∧
  75       f.beforeCalls.map Round57.invocationData =
  76         calls.map Round57.invocationData ++ Round57.calls before := by
  77   induction T generalizing log calls with
  78   | done o => cases member
  79   | ask origin a next ih =>
  80     rcases List.mem_cons.mp member with head | tail
  81     · subst f
  82       exact ⟨[],Round57.scan H (next (H a)),by simp [Round57.scan,outside],by simp [Round57.calls]⟩
  83     · obtain ⟨before,after,split,prior⟩ := ih (H a) (log ++ [(a,H a)]) calls tail
  84       by_cases sim : origin = .simulator
  85       · exact ⟨before,after,by simpa [Round57.scan,sim] using split,prior⟩
  86       · exact ⟨.outside origin a (H a) :: before,after,
  87           by simp [Round57.scan,sim,split],by simpa [Round57.calls] using prior⟩
  88   | visit x h c next ih =>
  89     change f ∈ Round72.cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) at member
  90     obtain ⟨before,after,split,prior⟩ := ih log _ member
  91     refine ⟨.call x h c :: before,after,by simp [Round57.scan,split],?_⟩
  92     simpa [List.map_append,List.append_assoc,Round57.invocationData,Round57.calls] using prior
  93 
  94 /-- Round58's information cut on that SAME stream excludes the read itself
  95 and all later occurrences. No final-inventory equality is asserted. -/
  96 theorem occurrence_information (H : Bytes → State) (T : Trace SRun O)
  97     (f : Round72.QueryCut) (member : f ∈ Round72.cuts H T [] [])
  98     (outside : f.origin ≠ .simulator) (id : CommitmentId) (root : State) :
  99     ∃ before after,
 100       Round57.scan H T = before ++ .outside f.origin f.address f.answer :: after ∧
 101       f.beforeCalls.map Round57.invocationData = Round57.calls before ∧
 102       Round58.information (Round57.scan H T) before.length id root =
 103         Round58.information before before.length id root := by
 104   obtain ⟨before,after,split,prior⟩ := occurrence_cut H T [] [] f member outside
 105   exact ⟨before,after,split,by simpa using prior,by rw [split]; exact Round58.information_prefix _ _ _ _⟩
 106 
 107 /-- Exact carrier-shaped prior inventory. Root here retains the historical
 108 instance AND accepted kind; choosing it before the draw is still required. -/
 109 def opened (f : Round72.QueryCut) (root : CommitmentId × Nat) : Finset Round70.Raw :=
 110   Round70.pullback root.2
 111     (Round69.openedPositions f.beforeCalls f.beforeCalls.length root.1)
 112 
 113 theorem opened_cap (H : Bytes → State) (T : Trace SRun O)
 114     (i : Nat) (f : Round72.QueryCut)
 115     (atCut : (Round72.cuts H T [] [])[i]? = some f)
 116     (budget : ∀ v ∈ (VisitTrace.run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
 117     (root : CommitmentId × Nat) :
 118     (opened f root).card ≤ 264 * Round71.k f.beforeCalls f.beforeCalls.length root.1 :=
 119   Round72.prior_cap H T f (List.mem_of_getElem? atCut) budget root.1 root.2
 120 
 121 #print axioms indexed_cut
 122 #print axioms read_attachment
 123 #print axioms occurrence_cut
 124 #print axioms occurrence_information
 125 #print axioms opened_cap
 126 end AspisRR.Round73
 127 end
```

## AspisRR73TranscriptQueries.lean

```lean
   1 import AspisRR73QueryOccurrences
   2 
   3 /-! The actual row-31 sampler reads reach chronological cuts. This attachment
   4 includes every query of the chain, without a paid-origin assertion. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round73
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4
  14 open AspisRR.Round50 AspisRR.Round51
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- The complete actual Q22 sampler chain, not a freely supplied decoder. -/
  18 def queryChain (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  19     (G : Trace SRun Outcome) :=
  20   (LiteralByteProtocol.protocol D).chain H (eval H (VisitTrace.erase G)).2.forgery.statement
  21     (eval H (VisitTrace.erase G)).2.forgery.proof 31
  22 
  23 /-- Each read in the actual Q22 chain has an actual query occurrence and its
  24 strict prior log/call inventory. No acceptance or new conformance premise. -/
  25 theorem transcript_query_attachment (D : LiteralByteProtocol.Decoder)
  26     (H : Bytes → State) (G : Trace SRun Outcome) (a : Bytes)
  27     (query : a ∈ (eval H (queryChain D H G).toProgram).1.map Prod.fst) :
  28     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  29     ∃ (i : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[i]? = some f ∧
  30       f.address = a ∧ f.answer = H a ∧ f.beforeLog.length = i ∧
  31       (VisitTrace.run H T).2.2.1[i]? = some f.origin ∧
  32       (∃ suffix, (VisitTrace.run H T).1 = f.beforeLog ++ (a,H a) :: suffix) ∧
  33       (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  34   intro T
  35   let P := VisitTrace.erase G
  36   let F := forgeryProgram P
  37   have chainRead : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
  38       (AspisR33.Run.input F H).statement (AspisR33.Run.input F H).proof 31).toProgram).1.map Prod.fst := by
  39     simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,P,queryChain] using query
  40   have inRun := AspisR33.Run.chain_reads40 D F H 31 (by omega) a chainRead
  41   rw [accepted_projection] at inRun
  42   have actual : a ∈ (VisitTrace.run H T).1.map Prod.fst := by
  43     rw [congrArg Prod.fst (VisitTrace.run_projection H T)]
  44     simpa only [T,VisitTrace.erase_experiment,P] using inRun
  45   obtain ⟨av,mem,addr⟩ := List.mem_map.mp actual
  46   have consistent : av.2 = H av.1 := by
  47     have proj := congrArg Prod.fst (VisitTrace.run_projection H T)
  48     exact FS.eval_consistent H _ av (by rw [← proj]; exact mem)
  49   have pair : av = (a,H a) := Prod.ext addr (consistent.trans (congrArg H addr))
  50   obtain ⟨i,atRead⟩ := List.mem_iff_getElem?.mp mem
  51   rw [pair] at atRead
  52   obtain ⟨f,atCut,fa,fv,len,origin,log,calls⟩ := read_attachment H T i a (H a) atRead
  53   exact ⟨i,f,atCut,fa,fv,len,origin,log,calls⟩
  54 
  55 /-- A cached verifier read is attached to the FIRST actual definition of
  56 its address, including a possible honest/sampler definition. The answer has
  57 not appeared at this address in the preceding log. This does not make a
  58 post-query selected instance measurable at this cut. -/
  59 theorem first_transcript_query (D : LiteralByteProtocol.Decoder)
  60     (H : Bytes → State) (G : Trace SRun Outcome) (a : Bytes)
  61     (query : a ∈ (eval H (queryChain D H G).toProgram).1.map Prod.fst) :
  62     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  63     ∃ (i : Nat) (f : Round72.QueryCut),
  64       (Round72.cuts H T [] [])[i]? = some f ∧
  65       f.address = a ∧ f.answer = H a ∧ f.beforeLog.length = i ∧
  66       (∀ j, j < i → ∀ v, (VisitTrace.run H T).1[j]? ≠ some (a,v)) ∧
  67       (∃ suffix, (VisitTrace.run H T).1 = f.beforeLog ++ (a,H a) :: suffix) ∧
  68       (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  69   intro T
  70   obtain ⟨j,f,atCut,fa,fv,_⟩ := transcript_query_attachment D H G a query
  71   have initialRead := (indexed_cut H T [] [] j f atCut).2.2.1
  72   have existsRead : ∃ i : Nat, (VisitTrace.run H T).1[i]? = some (a,H a) := by
  73     exact ⟨j,by simpa [fa,fv] using initialRead⟩
  74   obtain ⟨g,atG,ga,gv,len,_,log,calls⟩ :=
  75     read_attachment H T (Nat.find existsRead) a (H a) (Nat.find_spec existsRead)
  76   refine ⟨Nat.find existsRead,g,atG,ga,gv,len,?_,log,calls⟩
  77   intro k earlier v read
  78   have mem := List.mem_of_getElem? read
  79   have value : v = H a := by
  80     have proj := congrArg Prod.fst (VisitTrace.run_projection H T)
  81     exact FS.eval_consistent H _ (a,v) (by rw [← proj]; exact mem)
  82   exact Nat.find_min existsRead earlier (by simpa [value] using read)
  83 
  84 #print axioms transcript_query_attachment
  85 #print axioms first_transcript_query
  86 end AspisRR.Round73
  87 end
```

