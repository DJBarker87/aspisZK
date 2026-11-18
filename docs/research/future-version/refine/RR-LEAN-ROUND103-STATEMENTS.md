# Round 103 exact statements and symbolic source

All results are authored oracle-interpreter/model theorems. Earliest-cut paid/owner/inventory attachment is proved. No same-event campaign union, source refinement or endpoint is claimed.

## AspisRR103Decoder.lean

SHA256 `dfe91e41cc52465c6c4798e7533fef193475825171fb0afc1614316d36e5ddd7`. Every binder and hypothesis is below.

```text
1: import AspisRR98AcceptedFrames
2: 
3: set_option autoImplicit false
4: noncomputable section
5: namespace AspisRR.Round103
6: open Round98
7: open FS FS2 FS2.Duplex AspisR1
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisRR.Repaired Round77
11: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
12: attribute [local irreducible] buildState
13: 
14: /-- At ANY occurrence of ANY of the eight Q22 inputs, including its first definition,
15: the committed roots of this same accepted proof are decoded from the strict
16: pre-answer log. No selection, publication or parser agreement is a premise. -/
17: def decodeRootAt (log : List (Bytes × State)) (a : Bytes) (d kind : Nat) : Option State := do
18:   let s ← BinRawByteCollisionTargets.fixed 0 a
19:   let frame ← traceBack log (64+d-rootPhase kind) (64+d) s
20:   let (root,k) ← inputRoot frame
21:   if k = kind then some root else none
22: 
23: theorem accepted_decoder_at (D : LiteralByteProtocol.Decoder) (P : Prover)
24:     (H : Bytes → State) (iv : State) (Q : Nat)
25:     (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
26:     (p : Parsed) (q : Fin 22 → Fin 262144)
27:     (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
28:       (AspisR33.Run.reached40 D P H) = some p)
29:     (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
30:     (budget : firstReads emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q)
31:     (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((AspisR33.Run.run40 D P H).1,()))
32:     (d : Nat) (hd : d < 8)
33:     (pre tail : List (Bytes × State)) (value : State)
34:     (cut : (AspisR33.Run.run40 D P H).1 = pre ++
35:       (actualQueryInput D H (AspisR33.Run.input P H) d,value)::tail) :
36:     ∀ kind : Fin 3,
37:       decodeRootAt pre (actualQueryInput D H (AspisR33.Run.input P H) d) d kind.val =
38:         some (committedRoot p kind.val) ∧
39:       ∃ frame answer, (frame,answer) ∈ pre ∧
40:         inputRoot frame = some (committedRoot p kind.val,kind.val) := by
41:   obtain ⟨c,word,b,initial,payload,recorded⟩ := accepted_prefix D P H accepted
42:   have operand : actualQueryInput D H (AspisR33.Run.input P H) d =
43:       Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
44:     have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
45:       simp only [queryPayload,payload 31 (by omega) (by omega)]
46:     unfold actualQueryInput
47:     rw [same,query_state_build D H _ _ c word b initial payload d (by omega)]
48:   have consistent : ∀ av ∈ (AspisR33.Run.run40 D P H).1, av.2 = H av.1 :=
49:     AspisR33.Run.consistent40 D P H
50:   have prefixRecorded : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) := by
51:     apply recorded_prefix H iv Q _ pre tail _ value cut consistent budget noCollision
52:       (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d) (by
53:         apply canonical_recorded_queries D H _ _ c word b _ initial payload _ d (by omega)
54:         exact fun r hr av mem => actual_row_inclusion D P H r (by omega) av mem)
55:     refine ⟨4,?_⟩
56:     rw [operand,BinRawByteCollisionTargets.pred_prefix]
57:     apply BinRawByteCollisionTargets.prefix_of_take
58:     simp [Fixed.challengeInput,List.take_append,bytes_length]
59:   have sub : ∀ av ∈ pre, av ∈ (AspisR33.Run.run40 D P H).1 := by
60:     intro av mem
61:     rw [cut]
62:     exact List.mem_append_left _ mem
63:   have injective := prefix_injective H iv Q _ pre sub consistent budget noCollision
64:   have consistentPre : ∀ av ∈ pre, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
65:   intro kind
66:   have phase : rootPhase kind.val ≤ 64+d := by
67:     unfold rootPhase
68:     split_ifs <;> omega
69:   have frame := accepted_root_parser D P H accepted p q parsed query c word b initial payload kind
70:   refine ⟨?_,?_⟩
71:   · rw [operand]
72:     have leading : BinRawByteCollisionTargets.fixed 0
73:         (Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d))) =
74:           some (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d)) := by
75:       apply BinRawByteCollisionTargets.prefix_of_take
76:       simp [Fixed.challengeInput,List.take_append,bytes_length]
77:     rw [decodeRootAt,leading]
78:     change (traceBack pre (64+d-rootPhase kind.val) (64+d)
79:       (buildState H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (64+d))).bind _ = _
80:     rw [traceBack_build H pre _ c _ consistentPre injective (64+d-rootPhase kind.val)
81:       (64+d) (by omega) prefixRecorded,Nat.sub_sub_self phase]
82:     change (inputRoot (buildAddress H (AspisR33.Run.input P H).statement c
83:       (fun r => (b r).val) (rootPhase kind.val))).bind _ = _
84:     rw [frame]
85:     simp
86:   · have recovered : BuildRecorded H pre (AspisR33.Run.input P H).statement c (fun r => (b r).val)
87:         (rootPhase kind.val) := by
88:       intro av mem
89:       apply prefixRecorded av
90:       have monotone : ∀ m n, m ≤ n → ∀ av ∈ buildLog H (AspisR33.Run.input P H).statement c
91:           (fun r => (b r).val) m, av ∈ buildLog H (AspisR33.Run.input P H).statement c (fun r => (b r).val) n := by
92:         intro m n le
93:         induction n with
94:         | zero =>
95:           have eq : m = 0 := by omega
96:           subst m
97:           exact fun av mem => mem
98:         | succ n ih =>
99:           by_cases eq : m = n+1
100:           · subst m; exact fun av mem => mem
101:           · exact fun av mem => List.mem_append_left _ (ih (by omega) av mem)
102:       exact monotone _ (64+d) phase av mem
103:     exact ⟨_,_,recovered _ (buildAddress_mem H _ c _ _),frame⟩
104: 
105: #print axioms accepted_decoder_at
106: end AspisRR.Round103
107: end
```

## AspisRR103CandidateDecoder.lean

SHA256 `9c2da58607f7f7f4f0700149eafbe5df014b1995fa66e7f042949c9dd406e985`. Every binder and hypothesis is below.

```text
1: import AspisRR103Decoder
2: import AspisRR98CandidateDecoder
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round103
7: open Round98
8: open FS FS2 FS2.Duplex AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.VisitTrace Round77 Round51
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
14: attribute [local instance] Classical.propDecidable
15: /-- Same-candidate first-definition attachment, with replay transported back
16: to the actual interpreter's cut list. The root frame precedes that definition. -/
17: theorem candidate_first_decoder_at (H : Bytes → State) (G : Trace SRun Outcome)
18:     (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
19:     (d : Nat) (hd : d < 8)
20:     (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
21:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
22:     let z := run H T
23:     let J := Round56.oracle z
24:     (eval H (erase T)).2.2 = true →
25:     Round56.Candidate D z p q kind k v →
26:     firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
27:     ∃ (i : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[i]? = some f ∧
28:       f.address = actualQueryInput D J z.2.1.1.forgery d ∧
29:       f.beforeLog.length = i ∧
30:       i = firstIdx (actualQueryInput D J z.2.1.1.forgery d) z.1 ∧
31:       (∀ j, j < i → ∀ value, z.1[j]? ≠ some (f.address,value)) ∧
32:       decodeRootAt f.beforeLog f.address d kind = some (committedRoot p kind) ∧
33:       ∃ frame, Read z.1 frame ∧
34:         inputRoot frame = some (committedRoot p kind,kind) ∧
35:         firstIdx frame z.1 < firstIdx f.address z.1 := by
36:   intro T z J accepted candidate budget noCollision
37:   have sameRun : run J T = z := Round37.replay_run T H
38:   have proj := run_projection J T
39:   rw [sameRun] at proj
40:   let P := erase G
41:   let F := forgeryProgram P
42:   have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
43:     rw [AspisRR.Round51.accepted_projection]
44:     rw [← erase_experiment]
45:     exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
46:   have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
47:     have out : (eval J P).2 = z.2.1.1 := by
48:       have h := congrArg (fun r => r.2.1) proj.symm
49:       simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
50:     simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
51:   have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
52:     rw [full]
53:     have ph := run_projection H T
54:     exact (congrArg (fun r => r.2.2) ph).trans accepted
55:   obtain ⟨_,_,p',q',ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ J
56:     (AspisR33.Run.accepted40 D F J acceptJ)
57:   have psame : p' = p := by
58:     apply Option.some.inj
59:     have parse := (AspisOneTx.parsedS _ _ p' hp).1
60:     rw [inputEq] at parse
61:     exact parse.symm.trans candidate.1
62:   subst p'
63:   have qsame : q' = q := by
64:     apply Option.some.inj
65:     have decoded : Round56.queries D z = some q' := by
66:       simpa only [Round56.queries,J,← inputEq] using hq
67:     exact decoded.symm.trans candidate.2.1
68:   subst q'
69:   obtain ⟨c,word,b,initial,payload,_⟩ := accepted_prefix D F J acceptJ
70:   have queryRead := query_squeeze_read D J (AspisR33.Run.input F J).statement
71:     (AspisR33.Run.input F J).proof (b 31) (payload 31 (by omega) (by omega)) d hd
72:   have payloadEq : queryPayload (AspisR33.Run.input F J).proof = b 31 := by
73:     simp only [queryPayload,payload 31 (by omega) (by omega)]
74:   have read : Read z.1 (actualQueryInput D J z.2.1.1.forgery d) := by
75:     have inRun := actual_row_inclusion D F J 31 (by omega) _ queryRead
76:     rw [full] at inRun
77:     have addr : Fixed.challengeInput (queryState D J (AspisR33.Run.input F J).statement
78:         (AspisR33.Run.input F J).proof (b 31) d) = actualQueryInput D J z.2.1.1.forgery d := by
79:       rw [← inputEq]
80:       simp only [actualQueryInput,payloadEq]
81:     exact List.mem_map.mpr ⟨_,inRun,addr⟩
82:   obtain ⟨value,atFirst⟩ := Round95.firstIdx_read z.1 _ read
83:   obtain ⟨f,atCut,fa,fv,len,origin,⟨tail,split⟩,calls⟩ :=
84:     Round73.read_attachment H T (firstIdx _ z.1) _ value atFirst
85:   have replayCuts := cuts_run_eq J H T (sameRun.trans rfl) [] []
86:   have decoded := accepted_decoder_at D F J iv Q acceptJ p q hp hq
87:     (by rw [full]; exact budget) (by
88:       rw [full]
89:       exact noCollision) d hd f.beforeLog tail value (by rw [full,inputEq]; simpa only [fa,fv] using split)
90:     ⟨kind,candidate.2.2.1⟩
91:   have fresh := Round95.firstIdx_fresh z.1 (actualQueryInput D J z.2.1.1.forgery d)
92:   refine ⟨_,f,atCut,fa,len,rfl,?_,?_,?_⟩
93:   · intro j earlier w hit
94:     exact fresh j earlier (f.address,w) (by simpa only [fa] using hit) (by simp [fa])
95:   · simpa only [inputEq,fa] using decoded.1
96:   · obtain ⟨frame,answer,prior,parsed⟩ := decoded.2
97:     have mem : (frame,answer) ∈ z.1 := by rw [split]; exact List.mem_append_left _ prior
98:     obtain ⟨j,atFrame⟩ := List.mem_iff_getElem?.mp prior
99:     have bound := (List.getElem?_eq_some_iff.mp atFrame).1
100:     have atWhole : z.1[j]? = some (frame,answer) := by
101:       have looked := congrArg (fun xs : List (Bytes × State) => xs[j]?) split
102:       rw [List.getElem?_append_left bound] at looked
103:       rw [looked]; exact atFrame
104:     refine ⟨frame,List.mem_map.mpr ⟨_,mem,rfl⟩,parsed,?_⟩
105:     have first := Round95.firstIdx_le_at z.1 frame answer j atWhole
106:     rw [fa]
107:     omega
108: 
109: #print axioms candidate_first_decoder_at
110: end AspisRR.Round103
111: end
```

## AspisRR103SimulatorExclusion.lean

SHA256 `e51160676dd794deae9608ff1ec1b17deae78faeefac37c02779e88d9d8c6c58`. Every binder and hypothesis is below.

```text
1: import AspisRR98SelectedOwner
2: import AspisRR86ConsumerRecheck
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round103
7: open Round98
8: open FS FS2 AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
12: open PVSim.Round23 PVSim.Round23.Provenance
13: attribute [local instance] Classical.propDecidable
14: 
15: theorem simulator_exclusion_at (H : Bytes → State) (iv : State) (n c Q : Nat)
16:     (sample : Nat → Fin n → Program Bytes State Public)
17:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
18:     (provider : ChronologicalProviderFixed n c code)
19:     (honest : Round86.HonestCodeWellFormed4' code)
20:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
21:     (coins : HonestIdeal.Coins) :
22:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
23:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
24:     let z := run H T
25:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
26:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
27:     ¬ Round56.Collision iv Q z →
28:     ∀ (d : Nat), d < 8 → ∀ f ∈ Round72.cuts H T [] [],
29:       f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d →
30:       f.origin ≠ .simulator := by
31:   intro G T z budget accepted noCollision d hd f cut address sim
32:   have coveredG := simCovered_game H n c sample code provider nc pc adv 0 [] [] 0
33:     ⟨emptyTable,[],[]⟩ (by intro a s hit; cases hit)
34:   have covered : SimCovered H T := by
35:     apply simCovered_seq H G _ coveredG
36:     intro a mem
37:     simp only [simInputs_seq,simInputs_lift,show VisitTrace.Origin.verifier ≠ .simulator by decide,
38:       ite_false,simInputs,List.append_nil] at mem
39:     cases mem
40:   obtain ⟨x,h,call,member,read⟩ := covered f.address (cut_simInput H T [] [] f cut sim)
41:   obtain ⟨v,vm,data⟩ := List.mem_map.mp member
42:   have callEq : v.call = call := congrArg (fun w : Public × History × JointCall SRun => w.2.2) data
43:   rw [← callEq] at read
44:   obtain ⟨av,mem,addr⟩ := List.mem_map.mp read
45:   obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
46:   have pair : av = (f.address,av.2) := Prod.ext addr rfl
47:   rw [pair,address] at hit
48:   let J := Round56.oracle z
49:   have sameRun : run J T = z := Round37.replay_run T H
50:   have replay : eval J (erase T) = eval H (erase T) := by
51:     rw [← run_projection J T,← run_projection H T,sameRun]
52:   have ph := run_projection J T
53:   rw [sameRun] at ph
54:   have inputEq : (eval J (erase T)).2.1.forgery = z.2.1.1.forgery :=
55:     congrArg (fun r => r.2.1.forgery) ph.symm
56:   have hit' : v.call.log[i]? = some (Round77.actualQueryInput D J (eval J (erase T)).2.1.forgery d,av.2) := by
57:     rw [inputEq]; exact hit
58:   have cases' := Round86.queried_or_collision_corrected J iv n c Q sample code provider honest nc pc adv D
59:     budget (by change (eval J (erase T)).2.2 = true; rw [replay]; exact accepted.1) v
60:       (by change v ∈ (run J T).2.2.2; rw [sameRun]; exact vm) d hd i av.2 hit'
61:   rcases cases' with queried | collision
62:   · change (eval J (erase T)).2.1.forgery.statement ∈ (eval J (erase T)).2.1.queried at queried
63:     rw [replay] at queried
64:     exact accepted.2.1 queried
65:   · apply noCollision
66:     change BinCombinedMerkleCollision.Coll iv Q (eval J (erase T)) at collision
67:     have bad := (Round56.collision_actual iv Q T J).mpr collision
68:     rw [sameRun] at bad
69:     exact bad
70: 
71: #print axioms simulator_exclusion_at
72: end AspisRR.Round103
73: end
```

## AspisRR103EarliestAttachment.lean

SHA256 `fe9f073035e4a6cff43b74e91782a98c74654d74f212818cc96871be4eb462d7`. Every binder and hypothesis is below.

```text
1: import AspisRR103CandidateDecoder
2: import AspisRR103SimulatorExclusion
3: import AspisRR100EarliestAudit
4: 
5: /-! Obligation 8 at the conditional authored operational-model boundary.
6: The paid family includes adversary and sampler occurrences and one final slot.
7: The final branch uses the actual first-definition verifier cut's prior log;
8: its completed-call inventory is exactly the final-submission inventory. -/
9: set_option autoImplicit false
10: noncomputable section
11: namespace AspisRR.Round103
12: open Round98
13: open FS FS2 AspisV8PairedCommitment AspisR1
14: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
15: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
16: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
17: open PVSim.Round23 PVSim.Round23.Provenance
18: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
19: attribute [local instance] Classical.propDecidable
20: 
21: /-- EVERY accepted reused candidate, SAME p/q/kind/owner and actual first
22: Q22 definition. Selection and prior coverage are outputs, including the fresh
23: verifier/final-submission branch. The earliest of all eight first definitions is used. No probability law is asserted. -/
24: theorem earliest_attachment (H : Bytes → State) (x0 : Public) (iv : State)
25:     (n c Q Q_H Q_S : Nat)
26:     (sample : Nat → Fin n → Program Bytes State Public)
27:     (runs : Public → History → Law SRun)
28:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
29:     (provider : ChronologicalProviderFixed n c code)
30:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
31:     (sourceBudget : Round71.SourceOpeningBudget code)
32:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
33:     (coins : HonestIdeal.Coins) :
34:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
35:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
36:     let z := run H T
37:     Round95.HonestRunsClassified code z.2.2.2 →
38:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
39:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
40:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
41:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
42:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
43:     ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
44:       Round56.Candidate D z p q kind k v →
45:       ∃ (d : Fin 8) (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection),
46:         (Round72.cuts H T [] [])[j]? = some f ∧
47:         f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d.val ∧
48:         f.beforeLog.length = j ∧
49:         (∀ block : Fin 8, ∀ b, b < j → ∀ value,
50:           z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value)) ∧
51:         decodeRootAt f.beforeLog f.address d.val kind = some (committedRoot p kind) ∧
52:         i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
53:         ((Round75.paid H T)[i]? = some f ∨
54:           (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
55:         Round96.selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
56:         (∃ w, f.beforeCalls[s.1]? = some w ∧
57:           Round56.Instance w s.2.1 s.2.2 (committedRoot p kind)) ∧
58:         Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
59:           Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
60:         (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
61:           (index q kind pos.val)) ∧
62:         Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
63:         Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind) ∧
64:         (Round73.opened f (s.2.1,kind)).card ≤
65:           264 * Round71.k f.beforeCalls f.beforeCalls.length s.2.1 := by
66:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
67:     hashBudget samplerTotal p q kind k v candidate
68:   obtain ⟨d,minimal⟩ := Round100.earliest_index (fun block : Fin 8 =>
69:     FS2.Duplex.firstIdx (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val) z.1)
70:   obtain ⟨j,f,atCut,address,len,firstEq,fresh,decoded,frame,frameRead,frameParsed,frameBefore⟩ :=
71:     candidate_first_decoder_at H G D iv Q d.val d.isLt p q kind k v accepted.1 candidate
72:       (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H) noCollision
73:   have cut := List.mem_of_getElem? atCut
74:   have noSim := simulator_exclusion_at H iv n c Q sample code provider honest.1.1 nc pc adv D coins
75:     budget accepted noCollision d.val d.isLt f cut address
76:   let cont : Outcome → Trace SRun (Outcome × Bool) := fun o => seq
77:     (VisitTrace.lift .verifier (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery))
78:     (fun ok => .done (o,ok))
79:   let tail := (run H (cont (run H G).2.1)).1
80:   have cutsEq : Round72.cuts H T [] [] =
81:       (Round72.cuts H G [] []).map (Round97.extendCut tail) ++
82:       Round72.cuts H (cont (run H G).2.1) (run H G).1
83:         ((run H G).2.2.2.map (Round97.extendCall tail)) := by
84:     change Round72.cuts H (seq G cont) [] [] = _
85:     simpa only [List.map_nil,List.nil_append] using Round97.cuts_seq H G cont [] []
86:   have attached : ∃ i,
87:       i ∈ Round75.family H T ∧
88:       ((Round75.paid H T)[i]? = some f ∨
89:         (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
90:       ∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
91:     rw [cutsEq] at cut
92:     rcases List.mem_append.mp cut with gameCut | finalCut
93:     · obtain ⟨g,gCut,eq⟩ := List.mem_map.mp gameCut
94:       have noVerifier := cut_noVerifier H G (noVerifier_game H sample code nc pc adv 0 [] [] 0
95:         ⟨emptyTable,[],[]⟩) [] [] g gCut
96:       have nonHonest : Round80.NonHonest g.origin := by
97:         cases ho : g.origin with
98:         | adversary => exact Or.inl rfl
99:         | sampler => exact Or.inr rfl
100:         | simulator => exact False.elim (noSim (by rw [← eq]; exact ho))
101:         | verifier => exact False.elim (noVerifier ho)
102:       have matched : ∃ w ∈ g.beforeCalls,
103:           committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
104:         by_contra absent
105:         have unmatched : ∀ w ∈ g.beforeCalls,
106:             committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots := by
107:           intro w mem root
108:           exact absent ⟨w,mem,root⟩
109:         have target : ∃ a : Bytes, FS2.Duplex.Read z.1 a ∧
110:             (∃ t : Fin 5, BinRawByteCollisionTargets.pred t a = some (committedRoot p kind)) ∧
111:             FS2.Duplex.firstIdx a z.1 < FS2.Duplex.firstIdx g.address z.1 :=
112:           ⟨frame,frameRead,inputRoot_target _ _ _ frameParsed,by simpa only [← eq,Round97.extendCut] using frameBefore⟩
113:         rcases unmatched_before_query H x0 iv n c Q sample runs code provider law nc pc adv D coins
114:           honest budget accepted p q kind k v candidate g gCut nonHonest target unmatched with
115:           ⟨id,t,pos,inst,pb,outside | reuse⟩ | duplicate | collision
116:         · exact noOutside ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,outside⟩
117:         · exact noReuse ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,reuse⟩
118:         · exact noDuplicate duplicate
119:         · exact noCollision collision
120:       have matchedF : ∃ w ∈ f.beforeCalls,
121:           committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
122:         rw [← eq]
123:         exact (Round97.publication_extend g tail _).mpr matched
124:       have paidMem : f ∈ Round75.paid H T := by
125:         apply List.mem_filter.mpr
126:         refine ⟨List.mem_of_getElem? atCut,?_⟩
127:         change decide (f.origin = .adversary ∨ f.origin = .sampler) = true
128:         rw [decide_eq_true_eq,← eq]
129:         exact nonHonest
130:       obtain ⟨i,paid⟩ := List.mem_iff_getElem?.mp paidMem
131:       have bound := (List.getElem?_eq_some_iff.mp paid).1
132:       exact ⟨i,Finset.mem_range.mpr (by omega),Or.inl paid,matchedF⟩
133:     · have final := verifier_cut_calls H _ (fun ok => ((run H G).2.1,ok)) _ _ f finalCut
134:       have allCalls : f.beforeCalls = z.2.2.2 := by
135:         rw [final.2]
136:         have eq := Round97.run_seq H G cont
137:         have tailEmpty : (run H (cont (run H G).2.1)).2.2.2 = [] := verifier_tail_calls H .verifier _ _
138:         have callsEq := congrArg (fun r => r.2.2.2) eq
139:         simp only [tailEmpty,List.append_nil] at callsEq
140:         exact callsEq.symm
141:       refine ⟨(Round75.paid H T).length,Finset.mem_range.mpr (by omega),
142:         Or.inr ⟨rfl,final.1,allCalls⟩,v,?_,candidate.2.2.2.2⟩
143:       rw [allCalls]
144:       exact List.mem_of_getElem? candidate.2.2.2.1
145:   obtain ⟨i,family,slot,matched⟩ := attached
146:   obtain ⟨s,selected,owner⟩ := published_owner H x0 iv n c Q sample runs code honest.1 provider law nc pc adv D coins
147:     budget accepted noCollision p q kind k v candidate f (List.mem_of_getElem? atCut) matched
148:   have prior := Round96.selected_prior H iv n c Q sample runs code provider law nc pc adv D coins
149:     honest budget accepted noMissing noCollision noDuplicate p q kind k v candidate f
150:     (List.mem_of_getElem? atCut) s selected
151:   have allFresh : ∀ block : Fin 8, ∀ b, b < j → ∀ value,
152:       z.1[b]? ≠ some (Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery block.val,value) := by
153:     intro block b earlier value hit
154:     exact Round95.firstIdx_fresh z.1 _ b
155:       (by rw [firstEq] at earlier; exact lt_of_lt_of_le earlier (minimal block)) _ hit rfl
156:   obtain ⟨w,whit,_,winst⟩ := Round96.ownerAt_calls _ _ s owner
157:   refine ⟨d,i,j,f,s,atCut,address,len,allFresh,decoded,family,
158:     Round75.experiment_count H sample code nc pc adv Q_H Q_S D AspisR33.dV_aspisR33 hashBudget samplerTotal,
159:     slot,selected,⟨w,whit,winst⟩,prior.1,prior.2.1,prior.2.2.1,prior.2.2.2,
160:     Round73.opened_cap H T j f atCut
161:       (Round71.operational_budgets H sample code sourceBudget nc pc adv D) (s.2.1,kind)⟩
162: 
163: #print axioms earliest_attachment
164: end AspisRR.Round103
165: end
```

## AspisRR103ChainInjection.lean

SHA256 `00108e804d00c33b55ef7f1ebe0be929dff68169e84777385d7737e009fab148`. Every binder and hypothesis is below.

```text
1: import AspisRR102Q22Distinct
2: 
3: /-! Off the existing Coll, a squeeze coordinate belongs to only one framed
4: non-advance chain and one offset. This is a logged-chain lemma. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round103
8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw
11: open Round102
12: 
13: private theorem advance_injective (s t : State)
14:     (eq : Fixed.advanceInput s = Fixed.advanceInput t) : s = t := by
15:   have h := congrArg (fun xs : Bytes => xs.take 32) eq
16:   have byteEq : bytes s = bytes t := by simpa [Fixed.advanceInput,bytes_length] using h
17:   exact List.ofFn_injective byteEq
18: 
19: /-- No two distinct framed chains can share a squeeze input in a clean
20: containing log. The receipt premises are deterministic logged branches. -/
21: theorem chain_overlap {O : Type} (H : Bytes → State)
22:     (iv : State) (Q : Nat) (v : View Bytes State O)
23:     (consistent : ∀ av ∈ v.1, av.2 = H av.1)
24:     (budget : firstReads emptyTable v.1 ≤ Q)
25:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
26:     (x y : AspisRR.Public) (a b : Bytes) (ka kb : Round84.Kind)
27:     (fa : Round84.Frame x ka a) (fb : Round84.Frame y kb b)
28:     (na : ka ≠ .advance) (nb : kb ≠ .advance)
29:     (ra : Read v.1 a) (rb : Read v.1 b)
30:     (sa : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H a n)))
31:     (sb : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H b n)))
32:     (i j : Nat) (hi : i < 8) (hj : j < 8)
33:     (same : Fixed.challengeInput (chainState H a i) =
34:       Fixed.challengeInput (chainState H b j)) : a = b ∧ i = j := by
35:   have inj := AllAddressCollisionTrace.outputs_injective iv
36:     BinRawByteCollisionTargets.pred H v.1 Q consistent budget noColl
37:   have equalInput : ∀ u w, Read v.1 u → Read v.1 w → H u = H w → u = w := by
38:     intro u w ru rw eq
39:     by_contra ne
40:     exact inj u w ru rw ne eq
41:   have advanceFrame (s : State) : Round84.Frame y .advance (Fixed.advanceInput s) :=
42:     Round84.Frame.advance s
43:   have descend : ∀ m n, m < 8 → n < 8 →
44:       chainState H a m = chainState H b n → a = b ∧ m = n := by
45:     intro m
46:     induction m with
47:     | zero =>
48:       intro n hm hn eq
49:       cases n with
50:       | zero => exact ⟨equalInput a b ra rb eq,rfl⟩
51:       | succ n =>
52:         have input := equalInput a _ ra (sb n (by omega)) eq
53:         exact False.elim ((Round84.frames_separate fa
54:           (Round84.Frame.advance (chainState H b n)) na) input)
55:     | succ m ih =>
56:       intro n hm hn eq
57:       cases n with
58:       | zero =>
59:         have input := equalInput b _ rb (sa m (by omega)) eq.symm
60:         exact False.elim ((Round84.frames_separate fb
61:           (Round84.Frame.advance (chainState H a m)) nb) input)
62:       | succ n =>
63:         have input := equalInput _ _ (sa m (by omega)) (sb n (by omega)) eq
64:         obtain ⟨ab,mn⟩ := ih n (by omega) (by omega) (advance_injective _ _ input)
65:         exact ⟨ab,congrArg Nat.succ mn⟩
66:   exact descend i j hi hj ((squeeze_eq_iff _ _).mp same)
67: 
68: #print axioms chain_overlap
69: end AspisRR.Round103
70: end
```

## AspisRR103PriorKernel.lean

SHA256 `7178e405c402bbf105fe3d99412628b884428d2921bdc1b15ff7641608b00ce1`. Every binder and hypothesis is below.

```text
1: import AspisRR102Q22Kernel
2: import AspisRR73QueryOccurrences
3: 
4: /-! The scanner bound against the actual prior inventory at an indexed cut.
5: This local continuation result does not sum over random chronological cuts. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round103
9: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
12: open AspisRR.VisitTrace AspisRR.Repaired
13: open PVSim.Round23 PVSim.Round23.Provenance
14: attribute [local instance] Classical.propDecidable
15: attribute [local irreducible] Nat.choose
16: 
17: /-- Apply the proved domination to the same actual indexed prior inventory;
18: the 264*k cap follows from the existing source opening budget. -/
19: theorem prior_scanner_bound {Seed O : Type} (H : Bytes → State)
20:     (sample : Nat → Seed → Program Bytes State AspisRR.Public)
21:     (code : Seed → AspisRR.Public → AspisRR.History → Program Bytes State (JointCall SRun))
22:     (sourceBudget : Round71.SourceOpeningBudget code)
23:     (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
24:     (j : Nat) (f : Round72.QueryCut) (id : CommitmentId) (kind : Nat) :
25:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
26:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
27:     (Round72.cuts H T [] [])[j]? = some f →
28:     ∀ (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
29:       (frameKind : Round84.Kind), Round84.Frame x frameKind absorb →
30:       frameKind ≠ .advance → frameKind ≠ .squeeze →
31:     ∀ (t : Table Bytes State),
32:       (∀ av ∈ f.beforeLog, t av.1 = some av.2) →
33:     ∀ (p : Program Bytes State O),
34:       lazyMean p t (fun r => if Round102.ChainScannerEvent iv Q f.beforeLog t absorb
35:         (Round102.RawScannerInside (Round73.opened f (id,kind))) r then 1 else 0) ≤
36:           Round44.coverage (Round71.k f.beforeCalls f.beforeCalls.length id) := by
37:   intro T atCut iv Q x absorb frameKind frame notAdvance notSqueeze t cached p
38:   have cap := Round73.opened_cap H T j f atCut
39:     (Round71.operational_budgets H sample code sourceBudget nc pc adv D) (id,kind)
40:   apply le_trans (Round102.earliestQ22_coverage iv Q x absorb frameKind frame
41:     notAdvance notSqueeze f.beforeLog t cached p (Round73.opened f (id,kind)))
42:   unfold Round44.coverage
43:   apply div_le_div_of_nonneg_right _ (by positivity)
44:   exact_mod_cast Nat.choose_le_choose 22 cap
45: 
46: /-- Exact constant; both binomial coefficients remain symbolic. -/
47: theorem kernel_one : Round44.coverage 1 =
48:     (Nat.choose 264 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
49:   simp only [Round44.coverage,Nat.mul_one]
50: 
51: #print axioms prior_scanner_bound
52: #print axioms kernel_one
53: end AspisRR.Round103
54: end
```
