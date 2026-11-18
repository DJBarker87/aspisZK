# Round 90 full statements and proofs

All results are conditional authored operational-model results. No emitted refinement or source conformance is claimed.

## AspisRR90AcceptedWitness.lean

SHA256 f6c51e924a3278a7fe61b8330f8026d47c039871d4a78a8410d6a63dca9d6a14

```lean
1: import AspisRR90SemanticTransport
2: import AspisRR90DrawnInvocation
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round90
7: open FS FS2 AspisV8PairedCommitment
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisRR.Repaired AspisRR.Operational
11: open PVSim.Round23 PVSim.Round23.Provenance
12: open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
13: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
14: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
15: attribute [local instance] Classical.propDecidable
16: 
17: 
18: /-- The parser, decoded challenge vector, invocation and reused-root candidate
19: are those of Round56 on the actual accepting experiment. The historical build
20: is obtained from THAT invocation, not a separately located receipt. Every one
21: of the 22 proof leaf addresses has an authenticated owner and the classification.
22: This theorem makes no information-or-label-recovery claim. -/
23: theorem accepted_witness_composition (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
24:     (sample : Nat → Fin n → Program Bytes State Public)
25:     (runs : Public → History → Law SRun)
26:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
27:     (honest : Round89.HonestRunsClassified code)
28:     (provider : ChronologicalProviderFixed n c code)
29:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
30:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
31:     (coins : HonestIdeal.Coins) :
32:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
33:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
34:     let z := VisitTrace.run H T
35:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
36:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
37:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
38:       Round56.Candidate D z p q kind k v ∧
39:       (Round56.Collision iv Q z ∨
40:         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
41:           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
42:           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
43:           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
44:           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
45:             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
46:             Round56.LeafRead z v j t l ∧
47:             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos)) ∧
48:           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
49:           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
50:   intro G T z budget accepted
51:   obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
52:   refine ⟨p,q,kind,k,v,candidate,?_⟩
53:   by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
54:   · exact Or.inl ((Round56.collision_actual iv Q T H).mpr collision)
55:   right
56:   have wfCode := honest.1.1.1.1
57:   have good : Round51.WellFormedVisits H T := by
58:     apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code wfCode nc pc adv
59:       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
60:     apply Round51.wellformed_lift; trivial
61:   obtain ⟨coreP,coreParse,coreResult⟩ := accepted_drawn_invocation H iv n c Q
62:     sample runs code honest provider law nc pc adv D coins budget accepted
63:   have sameParse : coreP = p := by
64:     have out : z.2.1.1 = (eval H (VisitTrace.erase G)).2 := by
65:       have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
66:       simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
67:     have parsed := candidate.1
68:     change AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p at parsed
69:     rw [out] at parsed
70:     exact Option.some.inj (coreParse.symm.trans parsed)
71:   subst coreP
72:   have invoked := List.mem_of_getElem? candidate.2.2.2.1
73:   have reused : committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) := by
74:     change _ ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T))
75:     rw [Round37.produced_at]
76:     exact List.mem_flatMap.mpr ⟨v,invoked,candidate.2.2.2.2⟩
77:   have built := (coreResult.resolve_left collision) kind candidate.2.2.1 reused
78:     v invoked candidate.2.2.2.2
79:   have wf := (Round51.wellformed_member H T good v invoked).2
80:   obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
81:   obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
82:   have included := Round50.operational_shared_log H n c sample runs code provider law nc pc adv
83:     D AspisR33.dV_aspisR33 v invoked
84:   have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
85:       av.2 = H av.1 := fun av mem => FS.eval_consistent H _ av (included.subset mem)
86:   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
87:   have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
88:     rw [← projection]; exact accepted.1
89:   obtain ⟨p',pathQueries,parsed,paths⟩ := Round51.accepted_paths D (VisitTrace.erase G) H accept
90:   have out : z.2.1.1 = (eval H (VisitTrace.erase G)).2 := by
91:     have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
92:     simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
93:   have actualParse : AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p := by
94:     have cp := candidate.1
95:     change AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p at cp
96:     rw [← out]
97:     exact cp
98:   have parseEq : p' = p := Option.some.inj (parsed.symm.trans actualParse)
99:   subst p'
100:   -- Only authenticated leaf addresses are exported here. pathQueries is the
101:   -- internal accepted-path witness; no equality with decoded q is assumed or
102:   -- needed for the address-only semantic arms.
103:   have align (pos : Nat) (posBound : pos < 22) :
104:       ∃ ap : Path (BinMultiproof.slots 18 (index pathQueries kind pos)),
105:         Round55.BuildRoute b (BinMultiproof.slots 18 (index pathQueries kind pos)) (leaf p kind pos)
106:           (inputTrace H ap (H (leaf p kind pos))) := by
107:     obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
108:     rw [← projection] at reads
109:     have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
110:     have route := Round55.build_alignment iv Q H (eval H (VisitTrace.erase T)) (FS.eval_consistent H _)
111:       (budget H) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
112:       b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
113:       (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
114:     rw [← leafEq] at route
115:     rcases route with route | bad
116:     · exact ⟨ap,route⟩
117:     · exact False.elim (collision bad)
118:   obtain ⟨ap0,route0⟩ := align 0 (by omega)
119:   have heightEq : height = 18 := by
120:     simpa only [BinMultiproof.slots_length] using
121:       (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
122:   subst height
123:   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,?_,?_⟩
124:   · intro pos bound
125:     obtain ⟨ap,route⟩ := align pos bound
126:     have aligned := Round55.opening_alignment H v.publicInput v.history v.call.privateRun
127:       consistent k id t _ b valid (index pathQueries kind pos) (by
128:         have bound := (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
129:         change (if kind = 2 then (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
130:           else (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
131:         split <;> omega) _ _ route
132:     obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
133:     have read := actual_leaf_read H x0 n c sample runs code wfCode provider law nc pc adv D k v candidate.2.2.2.1 j t l fallback pole commit origin event
134:     refine ⟨j,l,hi,hr,addr,mem,read,?_⟩
135:     simpa only [hi,addr] using leaf_classification H x0 n c sample runs code wfCode provider law nc pc adv D k v candidate.2.2.2.1 j t l read
136:   · intro pos bound reuse
137:     exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,reuse⟩
138:   · intro pos bound outside
139:     exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,outside⟩
140: 
141: #print axioms accepted_witness_composition
142: end AspisRR.Round90
143: end
```

## AspisRR90DrawnInvocation.lean

SHA256 cc18855d5109b7bf848696f1ac5effafe7f201cf2fdb18b44e2b73c4afa547d0

```lean
1: import AspisRR89OperationalCore
2: import AspisRR77ActualCalls
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round90
7: open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
11: open AspisV8R19.UniformStateFirstHit
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50 Round51 Round55 Round84 Round77 Round89
15: open OraclePortAllSelectedRecoveryC6
16: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortBatchDraft OraclePortSelectedDraft
17: attribute [local instance] Classical.propDecidable
18: 
19: /-- Invocation-preserving form of round89's core proof. Its read_answer_completed
20: lemma already proves completion in this same invocation. No new premise. -/
21: theorem accepted_drawn_invocation (H : Bytes → State) (iv : State) (n c Q : Nat)
22:     (sample : Nat → Fin n → Program Bytes State Public)
23:     (runs : Public → History → Law SRun)
24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
25:     (honest : Round89.HonestRunsClassified code)
26:     (provider : ChronologicalProviderFixed n c code)
27:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
29:     (coins : HonestIdeal.Coins) :
30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
32:     (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
33:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
34:     ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
35:       (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
36:         ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
37:           ∀ v ∈ (VisitTrace.run H T).2.2.2,
38:             committedRoot p kind ∈ (Round47.drawn v.publicInput v.history v.call).roots →
39:             Round54.BuiltRoot v.call.privateRun (committedRoot p kind)) := by
40:   intro G T budget accepted
41:   have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
42:   have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
43:     rw [← projection]; exact accepted.1
44:   obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
45:   refine ⟨p,parsed,?_⟩
46:   by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
47:   · exact Or.inl coll
48:   right
49:   intro kind bound reused
50:   intro v invoked drawn
51:   obtain ⟨weight,supported,_⟩ := VisitTrace.operational_visit_support H n sample
52:     (Round47.simulator runs) code law nc pc adv D AspisR33.dV_aspisR33 v invoked
53:   have replayed := supported_replay runs v.publicInput v.history v.call weight supported
54:   obtain ⟨a,logged⟩ := drawn_answer_logged v.publicInput v.history v.call replayed _ drawn
55:   obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp logged
56:   have initialAgree : TableAgrees H emptyTable := by intro a w hit; cases hit
57:   have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
58:     (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
59:   obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v invoked
60:   have classified := honest.2 seed v.publicInput v.history H i a (committedRoot p kind)
61:   dsimp only at classified
62:   rw [complete_agrees H v.history.table agree,callEq,logEq] at classified
63:   obtain ⟨k,hk,_⟩ := classified read
64:   have included := operational_shared_log H n c sample runs code provider law nc pc adv
65:     D AspisR33.dV_aspisR33 v invoked
66:   have logMem : (a,committedRoot p kind) ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun := by
67:     change _ ∈ v.history.log ++ (Round47.replay v.publicInput v.history v.call.privateRun).log
68:     rw [← replayed]
69:     exact List.mem_append_right _ logged
70:   have wfVisits : WellFormedVisits H T := by
71:     apply wellformed_seq H _ _ (wellformed_game H sample code
72:       (retained code honest).1.1.1.1 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
73:     apply wellformed_lift
74:     trivial
75:   have good := (wellformed_member H T wfVisits v invoked).2
76:   obtain ⟨path,root,recorded⟩ := paths kind bound 0 (by omega)
77:   rw [← projection] at recorded
78:   have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind 0 bound (by omega)).1
79:   have sourceReads : RecordedInputs H (eval H (VisitTrace.erase T)).1
80:       (BinMerkle32Leaf.fullTrace H path
81:         (BinMerkle32Leaf.leafInput (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0))) := by
82:     rw [← leafEq]; exact recorded
83:   have result := read_answer_completed iv Q H (eval H (VisitTrace.erase T))
84:     (FS.eval_consistent H _) (budget H) v.publicInput v.history v.call included good
85:     v.call.log i a (committedRoot p kind) k hk (included.subset logMem)
86:     (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0)
87:     (BinMultiproof.slots 18 (index q kind 0)) (BinMultiproof.slots_length _ _) path sourceReads
88:     (by rw [← leafEq]; exact root)
89:   exact result.resolve_right coll
90: 
91: #print axioms accepted_drawn_invocation
92: end AspisRR.Round90
93: end
```

## AspisRR90FirstDefinerCases.lean

SHA256 dca0e20c9be95c9e63ae926d3fdb1bf827904726ec0f69d4a1f3b7eaeb802b77

```lean
1: import AspisRR90RecoveryResidual
2: import AspisRR64MissingLabelSHA2
3: 
4: /-! Authorized event-definition revision (Round63 lead ruling). The original
5: label-window event is retained. The added branch charges proof-preimage queries
6: by the accepted terminal verifier; it has no probability bound here. -/
7: set_option autoImplicit false
8: noncomputable section
9: namespace AspisRR.Round90
10: open FS FS2 AspisV8PairedCommitment
11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
13: open AspisRR.Repaired AspisRR.Operational
14: open PVSim.Round23 PVSim.Round23.Provenance
15: open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
16: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
17: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
18: attribute [local instance] Classical.propDecidable
19: 
20: /-- Obligation 4 CLOSED at the conditional operational model level: the same
21: accepted witness, every opening and every first-definer case. Coverage and mass
22: are not claimed. ReuseAt/OutsideAt transports remain explicitly attached. -/
23: theorem accepted_first_definer_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
24:     (sample : Nat → Fin n → Program Bytes State Public)
25:     (runs : Public → History → Law SRun)
26:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
27:     (honest : Round89.HonestRunsClassified code)
28:     (provider : ChronologicalProviderFixed n c code)
29:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
30:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
31:     (coins : HonestIdeal.Coins) :
32:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
33:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
34:     let z := VisitTrace.run H T
35:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
36:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
37:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
38:       Round56.Candidate D z p q kind k v ∧
39:       (Round56.Collision iv Q z ∨
40:         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
41:           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
42:           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
43:           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
44:           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
45:             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
46:             Round56.LeafRead z v j t l ∧
47:             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
48:             (Round56.ReuseAt z id (leaf p kind pos) ∨
49:               Round56.OutsideAt z v id t (leaf p kind pos) ∨
50:               (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
51:               Round64.MissingLabelSHA2 D z)) ∧
52:           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
53:           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
54:   intro G T z budget accepted
55:   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
56:     accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
57:       nc pc adv D coins budget accepted
58:   refine ⟨p,q,kind,k,v,candidate,?_⟩
59:   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
60:   · exact Or.inl collision
61:   right
62:   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
63:   intro pos bound
64:   obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
65:   refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
66:   exact Or.inr (Or.inr (Round64.information_or_missing2 H G D p q kind k v id t j pos l
67:     candidate ⟨done,18,rootEvent,marker⟩ accepted.1 bound read hi hr addr))
68: 
69: #print axioms accepted_first_definer_cases
70: end AspisRR.Round90
71: end
```

## AspisRR90RecoveryResidual.lean

SHA256 dfa14bfd77d15d7cc7e4130be5764f1cbe77526c8d910c185ec2223916aa5a92

```lean
1: import AspisRR90AcceptedWitness
2: import AspisRR62RecoveryResidual
3: import AspisRR59MissingInterpretation
4: 
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round90
8: open FS FS2 AspisV8PairedCommitment
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
14: open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
15: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
16: attribute [local instance] Classical.propDecidable
17: 
18: 
19: /-- Same accepted witness and unchanged events as Round61, with the unresolved
20: no-information/no-stored-label arm retained explicitly. Does not close 4(b). -/
21: theorem accepted_recovery_residual (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
22:     (sample : Nat → Fin n → Program Bytes State Public)
23:     (runs : Public → History → Law SRun)
24:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
25:     (honest : Round89.HonestRunsClassified code)
26:     (provider : ChronologicalProviderFixed n c code)
27:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
28:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
29:     (coins : HonestIdeal.Coins) :
30:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
31:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
32:     let z := VisitTrace.run H T
33:     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
34:     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
35:     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
36:       Round56.Candidate D z p q kind k v ∧
37:       (Round56.Collision iv Q z ∨
38:         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
39:           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
40:           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
41:           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
42:           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
43:             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
44:             Round56.LeafRead z v j t l ∧
45:             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
46:             ((∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
47:               Round56.MissingAt z v id t (committedRoot p kind) ∨
48:               ((∀ root, l.label ∉ labels (scan H T) (scan H T).length id root) ∧
49:                 ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label))) ∧
50:           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
51:           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
52:   intro G T z budget accepted
53:   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
54:     accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
55:       nc pc adv D coins budget accepted
56:   refine ⟨p,q,kind,k,v,candidate,?_⟩
57:   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
58:   · exact Or.inl collision
59:   right
60:   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
61:   intro pos bound
62:   obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
63:   refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
64:   simpa only [hi,hr] using Round62.recovery_residual H T v j t l read
65: 
66: #print axioms accepted_recovery_residual
67: end AspisRR.Round90
68: end
```

## AspisRR90SemanticTransport.lean

SHA256 d09cb26db69ede9a383007c3e67bd5da48f27eb60986560f3cabd95288b02386

```lean
1: import AspisRR61SemanticComposition
2: import AspisRR89OperationalCore
3: 
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round90
7: open FS FS2 AspisV8PairedCommitment
8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
10: open AspisRR.Repaired AspisRR.Operational
11: open PVSim.Round23 PVSim.Round23.Provenance
12: open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
13: open AspisR1 OraclePortStoredExperimentC4
14: attribute [local instance] Classical.propDecidable
15: 
16: section Actual
17: variable (H : Bytes → State) (x0 : Public) (n c : Nat)
18:     (sample : Nat → Fin n → Program Bytes State Public)
19:     (runs : Public → History → Law SRun)
20:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
21:     (honest : Round50.HonestCodeWellFormed code)
22:     (provider : ChronologicalProviderFixed n c code)
23:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
24:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
25: include x0 honest provider law
26: 
27: /-- Every original commit has the unchanged LeafRead predicate, including
28: cache hits; its label is checked by the existing honest-code row. -/
29: theorem actual_leaf_read :
30:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
31:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
32:     ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
33:     ∀ j t l fallback pole commit origin,
34:       v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
35:       Round56.LeafRead (VisitTrace.run H T) v j t l := by
36:   intro T k v hit j t l fallback pole commit origin event
37:   have good : Round51.WellFormedVisits H T := by
38:     apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest nc pc adv
39:       0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
40:     apply Round51.wellformed_lift; trivial
41:   have wf := (Round51.wellformed_member H T good v (List.mem_of_getElem? hit)).1
42:   obtain ⟨pre,post,events,len⟩ := eventAt_split v.call.privateRun j _ event
43:   have label : receivedAt v.publicInput v.history v.call.privateRun j l.address fallback = l.label := by
44:     simpa [receivedAt,events,← len] using (wf pre post t l fallback pole commit origin events).symm
45:   obtain ⟨m,coord,reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v hit
46:   have included := Round50.commit_logged v.publicInput v.history v.call.privateRun j t l fallback pole commit origin event
47:   have actual := (Round50.operational_shared_log H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 v (List.mem_of_getElem? hit)).subset included
48:   have value := FS.eval_consistent H (VisitTrace.erase T) _ actual
49:   rw [label] at value
50:   have labelH : l.label = H l.address := value
51:   refine ⟨fallback,pole,commit,origin,event,label,?_⟩
52:   rw [labelH]
53:   exact (reads j t l fallback pole commit origin event).2
54: 
55: /-- Indexed inverse ownership. Neither the invocation nor readOffset equality
56: is a caller hypothesis. -/
57: theorem owned_first_coordinate :
58:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
59:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
60:     let es := scan H T
61:     ∀ (i : Nat) (r : Read) (m j : Nat) (key : Tag), (drive x0 0 Provenance.empty es).ledger[i]? = some r →
62:       r.origin = .owned m j key →
63:       ∃ (k : Nat) (v : Invocation SRun) (t : Tree) (l : Leaf), (VisitTrace.run H T).2.2.2[k]? = some v ∧
64:         Round56.LeafRead (VisitTrace.run H T) v j t l ∧
65:         l.instanceId = key.instanceId ∧ l.address = r.address ∧ Round56.readOffset v j = i := by
66:   intro T es i r m j key hit owner
67:   rcases indexed_location x0 es i r hit with outside | inside
68:   · obtain ⟨before,after,source,eq,idx,origin⟩ := outside
69:     rw [owner] at origin; cases origin
70:   obtain ⟨before,after,x,h,call,pre,e,post,offset,eq,events,idx,read,origin⟩ := inside
71:   rw [owner] at origin
72:   cases e with
73:   | ordinary e => cases origin
74:   | treeBuilt id t height rootEvent root => simp [eventLedger,SEvent.erase] at read
75:   | buildNode id t level index le re left right v pole commit o => cases origin
76:   | commit t l fallback pole commit o =>
77:     have ids : m = before.length ∧ j = pre.length ∧ key = ⟨l.instanceId,t,l.position⟩ := by
78:       simpa [eventOrigin] using origin
79:     obtain ⟨rfl,rfl,rfl⟩ := ids
80:     have narrow : offset = 0 ∧ ⟨l.address,fallback,.owned before.length pre.length ⟨l.instanceId,t,l.position⟩⟩ = r := by
81:       simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address,List.getElem?_cons] using read
82:     obtain ⟨off,rEq⟩ := narrow
83:     subst offset
84:     obtain ⟨k,v,atCall,vx,vh,vc⟩ := cell_invocation H T before after x h call eq
85:     have event : v.call.privateRun.eventAt pre.length = some (.commit t l fallback pole commit o) := by
86:       simp [vc,SRun.eventAt,events]
87:     have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
88:     have consistent : ∀ av ∈ raw es, av.2 = H av.1 := by
89:       rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
90:       exact FS.eval_consistent H _
91:     have prior := (invocation_prefix H x0 es before after x h call linear consistent eq).2.1
92:     have widths := congrArg List.length (call_addresses x before.length 0 pre)
93:     have lengths := congrArg List.length (drive_addresses x0 0 Provenance.empty before rfl)
94:     refine ⟨k,v,t,l,atCall,actual_leaf_read H x0 n c sample runs code honest provider law nc pc adv D k v atCall _ _ _ _ _ _ _ event,rfl,congrArg Read.address rEq,?_⟩
95:     simp only [List.length_map] at widths lengths
96:     have preLen : (drive x0 0 Provenance.empty before).ledger.length = h.log.length := by
97:       simpa only [prior] using lengths
98:     simpa [Round56.readOffset,vh,vc,vx,events,widths,preLen,allReads] using idx.symm
99: end Actual
100: 
101: section Actual
102: variable (H : Bytes → State) (x0 : Public) (n c : Nat)
103:     (sample : Nat → Fin n → Program Bytes State Public)
104:     (runs : Public → History → Law SRun)
105:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
106:     (honest : Round50.HonestCodeWellFormed code)
107:     (provider : ChronologicalProviderFixed n c code)
108:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
109:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
110: include honest provider law
111: 
112: theorem leaf_classification :
113:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
114:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
115:     ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
116:     ∀ j t l, Round56.LeafRead (VisitTrace.run H T) v j t l →
117:       ClassifiedLeaf x0 (scan H T) (VisitTrace.run H T) v l.instanceId t l.address := by
118:   intro T k v atCall j t l read
119:   obtain ⟨fallback,pole,commit,origin,event,received,logged⟩ := read
120:   have leafRead : Round56.LeafRead (VisitTrace.run H T) v j t l :=
121:     ⟨fallback,pole,commit,origin,event,received,logged⟩
122:   obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
123:   obtain ⟨receipt,r,first,firstAt,table,report⟩ := leaves j t l fallback pole commit origin event
124:   have mapped : (drive x0 0 Provenance.empty (scan H T)).ledger.map (Round57.received H) = (VisitTrace.run H T).1 := by
125:     rw [congrArg Prod.fst (run_projection H T)]
126:     exact (operational_replay H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2.2.1
127:   refine ⟨r,firstAt,?_⟩
128:   rcases leaf_definer_cases x0 (scan H T) l r firstAt with same | cross | ordinary | outside
129:   · exact Or.inl same
130:   · obtain ⟨other,different,defined⟩ := cross
131:     obtain ⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩ := defined
132:     obtain ⟨i,hit,log,transport⟩ := Round60.reuse_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
133:     obtain ⟨k',v',t',l',callHit,leafRead',instanceEq,addr',offset⟩ := owned_first_coordinate H x0 n c sample runs code honest provider law nc pc adv D i r before.length pre.length ⟨other,tree,leaf.position⟩ hit (by simpa only [idEq] using owner)
134:     have firstAddr := (Round60.first_index _ l.address r firstAt)
135:     obtain ⟨_,_,rAddr,_,_⟩ := firstAddr
136:     have semantic := transport l.instanceId k' v' pre.length t' l' callHit leafRead' offset
137:       (by simpa only [instanceEq] using different) (addr'.trans rAddr)
138:     exact Or.inr (Or.inl ⟨other,different,⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩,semantic⟩)
139:   · exact Or.inr (Or.inr (Or.inl ordinary))
140:   · obtain ⟨before,after,source,split,owner⟩ := outside
141:     obtain ⟨i,hit,log,transport⟩ := Round60.outside_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
142:     rcases indexed_location x0 (scan H T) i r hit with out | inside
143:     · obtain ⟨before',after',source',split',idx,owner'⟩ := out
144:       refine Or.inr (Or.inr (Or.inr ⟨before',after',source',split',owner',?_⟩))
145:       intro adversary
146:       have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
147:       have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
148:         rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
149:         exact FS.eval_consistent H _
150:       obtain ⟨width,tags⟩ := prefix_width H x0 (scan H T) before' _ linear consistent split'
151:       have sourceHit : (VisitTrace.run H T).2.2.1[i]? = some .adversary := by
152:         rw [← operational_tags H n c sample code provider nc pc adv D AspisR33.dV_aspisR33,split']
153:         rw [idx,width,← tags]
154:         simp [sourceTags,List.flatMap_append,adversary]
155:       obtain ⟨m',coord',reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
156:       exact transport v j l.instanceId t l _ leafRead rfl rfl
157:         (reads j t l fallback pole commit origin event).1 rfl
158:         (by rw [owner']; intro impossible; cases impossible) sourceHit
159:     · obtain ⟨b,a,x,h,call,pre,e,post,offset,eq,events,idx,atEvent,originEq⟩ := inside
160:       rw [owner] at originEq
161:       cases e <;> cases originEq
162: end Actual
163: 
164: #print axioms leaf_classification
165: #print axioms actual_leaf_read
166: #print axioms owned_first_coordinate
167: end AspisRR.Round90
168: end
```
