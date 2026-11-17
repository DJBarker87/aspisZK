# Round 75 complete statements

These are local/model theorems. No honest-origin exclusion or accepted-context counterexample is claimed. Parameters and hypotheses are reproduced in full below.

## AspisRR75BindingAudit.lean

```lean
   1 import AspisRR73TranscriptQueries
   2 
   3 /-! Exact local binding gap. These diagnostics are not accepted-context
   4 counterexamples and do not refute binding of the verifier's actual transcript. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round75.BindingAudit
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4
  14 
  15 /-- The state operand has no syntactic relationship to the owning statement. -/
  16 theorem challenge_input (x y : Public) (s : State) :
  17     frameAddress x (.challenge s) = frameAddress y (.challenge s) := rfl
  18 
  19 theorem advance_input (x y : Public) (s : State) :
  20     frameAddress x (.advance s) = frameAddress y (.advance s) := rfl
  21 
  22 /-- The chronological cut attaches an origin and input, but supplies no
  23 producing transcript. This is an actual local trace, not a game instance. -/
  24 theorem simulator_cut (H : Bytes → State) (x : Public) (s : State) :
  25     let a := frameAddress x (.challenge s)
  26     let T : Trace SRun Unit := .ask .simulator a (fun _ => .done ())
  27     Round72.cuts H T [] [] = [⟨.simulator,a,H a,[],[]⟩] := rfl
  28 
  29 #print axioms challenge_input
  30 #print axioms advance_input
  31 #print axioms simulator_cut
  32 end AspisRR.Round75.BindingAudit
  33 end
```

## AspisRR75SamplerCharge.lean

```lean
   1 import AspisRR72ChronologicalCandidates
   2 
   3 /-! Round 75: sampler reads are charged occurrence by occurrence. No new
   4 security event, origin exclusion, or challenge-law premise is introduced. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round75
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4
  14 variable {O : Type}
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Exact total sampler oracle reads, including cache hits and duplicates. -/
  18 def samplerReads (H : Bytes → State) (T : Trace SRun O) : Nat :=
  19   ((Round72.cuts H T [] []).filter (fun f => f.origin = .sampler)).length
  20 
  21 /-- Both origins are retained in their original chronological order. -/
  22 def paid (H : Bytes → State) (T : Trace SRun O) : List Round72.QueryCut :=
  23   (Round72.cuts H T [] []).filter
  24     (fun f => f.origin = .adversary ∨ f.origin = .sampler)
  25 
  26 /-- One additional final-submission slot, exactly as in round 72. -/
  27 def family (H : Bytes → State) (T : Trace SRun O) : Finset Nat :=
  28   Finset.range ((paid H T).length + 1)
  29 
  30 theorem split_count (xs : List Round72.QueryCut) :
  31     (xs.filter (fun f => f.origin = .adversary ∨ f.origin = .sampler)).length =
  32       (xs.filter (fun f => f.origin = .adversary)).length +
  33       (xs.filter (fun f => f.origin = .sampler)).length := by
  34   induction xs with
  35   | nil => rfl
  36   | cons f xs ih =>
  37       simp only [Bool.decide_or] at ih
  38       cases ho : f.origin <;> simp [List.filter,ho,ih] <;> omega
  39 
  40 /-- Before/after equality; the increase is precisely the sampler's work. -/
  41 theorem before_after (H : Bytes → State) (T : Trace SRun O) :
  42     (paid H T).length = (Round72.paid H T).length + samplerReads H T ∧
  43     (family H T).card = (Round72.family H T).card + samplerReads H T := by
  44   have eq := split_count (Round72.cuts H T [] [])
  45   constructor
  46   · exact eq
  47   · simp only [family,Round72.family,Finset.card_range]
  48     change (paid H T).length + 1 = (Round72.paid H T).length + 1 + samplerReads H T
  49     change (paid H T).length = (Round72.paid H T).length + samplerReads H T at eq
  50     omega
  51 
  52 /-- Every paid slot still carries its original strict prior cut. -/
  53 theorem charged_slot (H : Bytes → State) (T : Trace SRun O) (i : Nat)
  54     (hi : i < (paid H T).length) :
  55     i ∈ family H T ∧ ∃ f, (paid H T)[i]? = some f ∧
  56       (f.origin = .adversary ∨ f.origin = .sampler) ∧
  57       (∃ suffix, (VisitTrace.run H T).1 =
  58         f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
  59       (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  60   let f := (paid H T)[i]
  61   have member : f ∈ paid H T := List.getElem_mem hi
  62   obtain ⟨all,origin⟩ := List.mem_filter.mp member
  63   have pref := Round72.cut_prefix H T [] [] f all
  64   exact ⟨Finset.mem_range.mpr (by omega),f,List.getElem?_eq_getElem hi,
  65     by simpa using origin,by simpa using pref⟩
  66 
  67 /-- Q_S is an explicit numeric name for the exact sampler read total.
  68 The equality is accounting, not a sampler-domain or query-freedom premise. -/
  69 theorem experiment_count {Seed : Type} (H : Bytes → State)
  70     (sample : Nat → Seed → Program Bytes State Public)
  71     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  72     (nc pc : Nat → Seed) (adv : Adversary) (Q_H Q_S : Nat)
  73     (D : LiteralByteProtocol.Decoder) (d : Decision) :
  74     let T := VisitTrace.experiment D d
  75       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  76     (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H →
  77     samplerReads H T = Q_S → (family H T).card ≤ Q_H + Q_S + 1 := by
  78   intro T budget total
  79   have old : (Round72.family H T).card ≤ Q_H+1 :=
  80     Round72.experiment_count H sample code nc pc adv Q_H D d budget
  81   have eq := (before_after H T).2
  82   omega
  83 
  84 #print axioms split_count
  85 #print axioms before_after
  86 #print axioms charged_slot
  87 #print axioms experiment_count
  88 end AspisRR.Round75
  89 end
```

