# Round 72 complete statements and hypothesis audit

Obligation 8 remains OPEN: these are charge-site accounting and prior-cut model theorems, not a challenge-transcript attachment, source refinement, conditional challenge law, join, or endpoint. Full statements and definitions, including all hypotheses, follow.

cuts_log, paid_length, final_slot and operational_count have no Prop premises. cut_prefix takes actual cut membership; charged_slot takes an actual list index bound. experiment_count adds only the intended pointwise runtime hashCalls bound. prior_cap takes actual cut membership and the existing per-invocation OpeningBudget. operational_prior_cap derives those budgets from Round71.SourceOpeningBudget and takes actual cut membership. later_inventory has no Prop premises and is only a local Trace diagnostic, not a counterexample in the accepted operational context. Every other parameter is DATA. No accepted-coverage-to-prior-cut implication, no one-candidate-per-query contract, and no oracle-origin exclusion is added as a premise.

## AspisRR72ChronologicalCandidates.lean

```lean
   1 import AspisRR71AcceptedCap
   2 import AspisRR28SemanticPaid
   3 
   4 /-! Chronological candidate-charge sites on the unchanged operational trace.
   5 These are query occurrences, not a transcript decoder or a Q22 law. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round72
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1 OraclePortStoredExperimentC4
  15 variable {O : Type}
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- DATA only. The prefix excludes the current answer and every later call. -/
  19 structure QueryCut where
  20   origin : VisitTrace.Origin
  21   address : Bytes
  22   answer : State
  23   beforeLog : List (Bytes × State)
  24   beforeCalls : List (Invocation SRun)
  25 
  26 def cuts (H : Bytes → State) : Trace SRun O →
  27     List (Bytes × State) → List (Invocation SRun) → List QueryCut
  28   | .done _, _, _ => []
  29   | .ask origin a next, log, calls =>
  30       ⟨origin,a,H a,log,calls⟩ :: cuts H (next (H a)) (log ++ [(a,H a)]) calls
  31   | .visit x h c next, log, calls =>
  32       cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])
  33 
  34 /-- Retain even duplicate/cached adversary asks as separate occurrences. -/
  35 def paid (H : Bytes → State) (T : Trace SRun O) : List QueryCut :=
  36   (cuts H T [] []).filter (fun f => f.origin = .adversary)
  37 
  38 /-- The last index is the unqueried final submission; earlier indices are
  39 actual adversary query occurrences. No challenge decoding is asserted. -/
  40 def family (H : Bytes → State) (T : Trace SRun O) : Finset Nat :=
  41   Finset.range ((paid H T).length + 1)
  42 
  43 theorem cuts_log (H : Bytes → State) (T : Trace SRun O)
  44     (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
  45     (cuts H T log calls).map (fun f => (f.address,f.answer)) = (VisitTrace.run H T).1 := by
  46   induction T generalizing log calls with
  47   | done o => rfl
  48   | ask origin a next ih =>
  49       simpa [cuts,VisitTrace.run] using
  50         (congrArg (List.cons (a,H a)) (ih (H a) (log ++ [(a,H a)]) calls))
  51   | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])
  52 
  53 /-- All origins remain in the log; payment filters only the charge sites. -/
  54 theorem paid_length (H : Bytes → State) (T : Trace SRun O)
  55     (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
  56     ((cuts H T log calls).filter (fun f => f.origin = .adversary)).length =
  57       AspisRR.MarkedMass.work H (mark (choose .adversary) T) := by
  58   induction T generalizing log calls with
  59   | done o => rfl
  60   | ask origin a next ih =>
  61       simp only [cuts,mark,AspisRR.MarkedMass.work]
  62       by_cases eq : origin = .adversary <;>
  63         simp [List.filter,eq,choose,ih,Nat.add_comm]
  64   | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])
  65 
  66 /-- Exact pre-answer prefix, with no public/private-log identification. -/
  67 theorem cut_prefix (H : Bytes → State) (T : Trace SRun O)
  68     (log : List (Bytes × State)) (calls : List (Invocation SRun))
  69     (f : QueryCut) (member : f ∈ cuts H T log calls) :
  70     (∃ suffix, log ++ (VisitTrace.run H T).1 =
  71       f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
  72     (∃ suffix, calls ++ (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  73   induction T generalizing log calls with
  74   | done o => cases member
  75   | ask origin a next ih =>
  76       rcases List.mem_cons.mp member with eq | tail
  77       · subst f
  78         exact ⟨⟨(VisitTrace.run H (next (H a))).1,rfl⟩,
  79           ⟨(VisitTrace.run H (next (H a))).2.2.2,rfl⟩⟩
  80       · obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := ih (H a) (log ++ [(a,H a)]) calls tail
  81         exact ⟨⟨s,by simpa [VisitTrace.run,List.append_assoc] using hs⟩,⟨t,ht⟩⟩
  82   | visit x h c next ih =>
  83       change f ∈ cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) at member
  84       obtain ⟨hs,⟨t,ht⟩⟩ := ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) member
  85       exact ⟨hs,⟨t,by simpa [VisitTrace.run,List.append_assoc] using ht⟩⟩
  86 
  87 /-- Every charged slot has its original actual query and chronological cuts. -/
  88 theorem charged_slot (H : Bytes → State) (T : Trace SRun O) (i : Nat)
  89     (hi : i < (paid H T).length) :
  90     i ∈ family H T ∧ ∃ f, (paid H T)[i]? = some f ∧ f.origin = .adversary ∧
  91       (∃ suffix, (VisitTrace.run H T).1 =
  92         f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
  93       (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  94   let f := (paid H T)[i]
  95   have member : f ∈ paid H T := List.getElem_mem hi
  96   obtain ⟨all,origin⟩ := List.mem_filter.mp member
  97   have pref := cut_prefix H T [] [] f all
  98   exact ⟨Finset.mem_range.mpr (by omega),f,List.getElem?_eq_getElem hi,
  99     by simpa using origin,by simpa using pref⟩
 100 
 101 theorem final_slot (H : Bytes → State) (T : Trace SRun O) :
 102     (paid H T).length ∈ family H T := Finset.mem_range.mpr (by omega)
 103 
 104 /-- Runtime accounting, including preprocessing and repeated adversary asks.
 105 Honest/sampler/verifier queries stay in T and its prefix logs, without being
 106 silently reclassified as paid work. -/
 107 theorem operational_count {Seed : Type} (H : Bytes → State)
 108     (sample : Nat → Seed → Program Bytes State Public)
 109     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 110     (nc pc : Nat → Seed) (adv : Adversary)
 111     (D : LiteralByteProtocol.Decoder) (d : Decision) :
 112     let T := VisitTrace.experiment D d
 113       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 114     (family H T).card = (eval H (VisitTrace.erase T)).2.1.hashCalls + 1 := by
 115   intro T
 116   simp only [family,Finset.card_range,paid]
 117   rw [paid_length,paid_work_counter]
 118 
 119 /-- The intended pointwise adversary query budget supplies the count. -/
 120 theorem experiment_count {Seed : Type} (H : Bytes → State)
 121     (sample : Nat → Seed → Program Bytes State Public)
 122     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
 123     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
 124     (D : LiteralByteProtocol.Decoder) (d : Decision) :
 125     let T := VisitTrace.experiment D d
 126       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 127     (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H →
 128       (family H T).card ≤ Q_H+1 := by
 129   intro T budget
 130   have count : (family H T).card = (eval H (VisitTrace.erase T)).2.1.hashCalls + 1 :=
 131     operational_count H sample code nc pc adv D d
 132   omega
 133 
 134 #print axioms cuts_log
 135 #print axioms paid_length
 136 #print axioms cut_prefix
 137 #print axioms charged_slot
 138 #print axioms final_slot
 139 #print axioms operational_count
 140 #print axioms experiment_count
 141 end AspisRR.Round72
 142 end
```

## AspisRR72PriorCutAudit.lean

```lean
   1 import AspisRR72ChronologicalCandidates
   2 
   3 /-! Prior inventories at actual query cuts, and the obstruction to promoting
   4 final-history coverage to those inventories. No accepted-context counterexample
   5 or conditional challenge law is asserted. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round72
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisR1 OraclePortStoredExperimentC4
  15 variable {O : Type}
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- The same Round71 cap applies to the genuinely PRIOR calls, without
  19 identifying that inventory with the larger final-history inventory. -/
  20 theorem prior_cap (H : Bytes → State) (T : Trace SRun O) (f : QueryCut)
  21     (member : f ∈ cuts H T [] [])
  22     (budget : ∀ v ∈ (VisitTrace.run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
  23     (id : CommitmentId) (kind : Nat) :
  24     (Round70.pullback kind (Round69.openedPositions f.beforeCalls f.beforeCalls.length id)).card ≤
  25       264 * Round71.k f.beforeCalls f.beforeCalls.length id := by
  26   obtain ⟨suffix,eq⟩ := (cut_prefix H T [] [] f member).2
  27   have budgets : ∀ v ∈ f.beforeCalls, Round71.OpeningBudget v.call.privateRun := by
  28     intro v hv
  29     apply budget v
  30     have all : (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix := by simpa using eq
  31     rw [all]
  32     exact List.mem_append_left suffix hv
  33   exact Round71.historical_cap f.beforeCalls f.beforeCalls.length id kind budgets
  34 
  35 /-- Operational traversal: the only source premise here is the existing
  36 Round71 syntactic source-opening budget. -/
  37 theorem operational_prior_cap {Seed : Type} (H : Bytes → State)
  38     (sample : Nat → Seed → Program Bytes State Public)
  39     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  40     (sourceBudget : Round71.SourceOpeningBudget code)
  41     (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  42     (f : QueryCut) (id : CommitmentId) (kind : Nat) :
  43     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  44       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  45     f ∈ cuts H T [] [] →
  46     (Round70.pullback kind (Round69.openedPositions f.beforeCalls f.beforeCalls.length id)).card ≤
  47       264 * Round71.k f.beforeCalls f.beforeCalls.length id := by
  48   intro T member
  49   exact prior_cap H T f member
  50     (Round71.operational_budgets H sample code sourceBudget nc pc adv D) id kind
  51 
  52 /-- A local trace diagnostic, NOT a counterexample under the complete
  53 accepted operational premises. A later opening changes the final inventory
  54 but not the inventory before an earlier query. -/
  55 theorem later_inventory (H : Bytes → State) (x : Public) (l : Leaf) (a : Bytes) :
  56     let v := Round56.shown x l
  57     let T : Trace SRun Unit := .ask .adversary a (fun _ =>
  58       .visit v.publicInput v.history v.call (.done ()))
  59     ∃ f, paid H T = [f] ∧ f.beforeCalls = [] ∧
  60       ¬ Round69.Available' f.beforeCalls f.beforeCalls.length l.instanceId l.position ∧
  61       Round69.Available' (VisitTrace.run H T).2.2.2
  62         (VisitTrace.run H T).2.2.2.length l.instanceId l.position := by
  63   intro v T
  64   refine ⟨⟨.adversary,a,H a,[],[]⟩,?_,rfl,Round69.violator _ _,?_⟩
  65   · simp [paid,T,cuts]
  66   · change Round69.Available' [Round56.shown x l] 1 l.instanceId l.position
  67     exact Round69.satisfier x l
  68 
  69 #print axioms prior_cap
  70 #print axioms operational_prior_cap
  71 #print axioms later_inventory
  72 end AspisRR.Round72
  73 end
```

