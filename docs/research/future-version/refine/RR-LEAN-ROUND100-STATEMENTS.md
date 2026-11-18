# Round 100 complete symbolic source and statements

These are model indexing/oracle-interpreter lemmas, not obligation 9.

```text
1: import AspisRR99RawLawAudit
2: 
3: /-! Earliest first-definition indexing and its local oracle law. These
4: symbolic facts do not identify the joint scanner law at an indexed cut. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round100
8: open FS FS2 FS2.Duplex
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisV8R19.OracleResampling
12: open AspisV8PairedCommitment AspisRR.VisitTrace
13: open PVSim.Round23 PVSim.Round23.Provenance
14: attribute [local instance] Classical.propDecidable
15: 
16: /-- Well-order the actual first-definition indices, rather than choosing
17: block zero. This is symbolic even when the indices themselves are large. -/
18: theorem earliest_index {Block : Type} [Nonempty Block] (index : Block → Nat) :
19:     ∃ d, ∀ b, index d ≤ index b := by
20:   have existsIndex : ∃ n, ∃ d, index d = n := ⟨index (Classical.choice inferInstance),
21:     Classical.choice inferInstance,rfl⟩
22:   obtain ⟨d,atMin⟩ := Nat.find_spec existsIndex
23:   refine ⟨d,?_⟩
24:   intro b
25:   rw [atMin]
26:   exact Nat.find_min' existsIndex ⟨b,rfl⟩
27: 
28: /-- For ANY nonempty block family actually read by this trace, choose the
29: first definition occurring earliest. No family address occurs before it.
30: No paid-origin, injectivity of chains, owner, or statistical claim is made. -/
31: theorem earliest_definition {Block : Type} [Nonempty Block]
32:     (H : Bytes → State) (T : Trace SRun (AspisRR.Outcome × Bool))
33:     (address : Block → Bytes)
34:     (recorded : ∀ b, Read (run H T).1 (address b)) :
35:     ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
36:       (Round72.cuts H T [] [])[j]? = some f ∧
37:       f.address = address d ∧ f.answer = H (address d) ∧ f.beforeLog.length = j ∧
38:       j = firstIdx (address d) (run H T).1 ∧
39:       (∀ b, j ≤ firstIdx (address b) (run H T).1) ∧
40:       (∀ b i, i < j → ∀ value, (run H T).1[i]? ≠ some (address b,value)) := by
41:   obtain ⟨d,minimal⟩ := earliest_index (fun b => firstIdx (address b) (run H T).1)
42:   obtain ⟨value,read⟩ := Round95.firstIdx_read _ _ (recorded d)
43:   have valueEq : value = H (address d) := by
44:     have mem := List.mem_of_getElem? read
45:     rw [congrArg Prod.fst (run_projection H T)] at mem
46:     exact FS.eval_consistent H _ _ mem
47:   obtain ⟨f,cut,addr,answer,len,_,_,_⟩ :=
48:     Round73.read_attachment H T _ _ value read
49:   refine ⟨d,firstIdx (address d) (run H T).1,f,cut,addr,
50:     answer.trans valueEq,len,rfl,minimal,?_⟩
51:   intro b i before value hit
52:   exact Round95.firstIdx_fresh (run H T).1 (address b) i
53:     (lt_of_lt_of_le before (minimal b)) (address b,value) hit rfl
54: 
55: /-- Exactly the available first-definition law, WITH the actual continuation
56: and retained table. It does not replace that continuation by an independent
57: whole-chain scanner. Freshness is the local branch condition. -/
58: theorem fresh_continuation {I A O : Type} [DecidableEq I] [Fintype A]
59:     (t : Table I A) (a : I) (next : A → Program I A O)
60:     (fresh : t a = none) (observe : View I A O → ℚ) :
61:     lazyMean (.ask a next) t observe =
62:       mean (fun answer => lazyMean (next answer) (put t a answer)
63:         (fun v => observe ((a,answer)::v.1,v.2))) := by
64:   simp only [lazyMean,fresh]
65: 
66: #print axioms earliest_index
67: #print axioms earliest_definition
68: #print axioms fresh_continuation
69: end AspisRR.Round100
70: end
```
