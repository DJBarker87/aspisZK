# Round 79 complete source statements

All results are model helpers or local diagnostics; no source refinement or accepted-unmatched reduction is claimed.

## AspisRR79FreshPrediction.lean

```lean
   1 import AspisRR73TranscriptQueries
   2 import BinCombinedMerkleCollision
   3 
   4 /-! Existing-event coverage of a prediction of a later fresh answer.
   5 No new security event, mass term, or publication invariant is introduced. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round79
   9 open FS FS2 FS2.Duplex
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisR1
  13 
  14 /-- The row-zero public-initialization frame carries C1 at its trailing
  15 root position. This is one of the EXISTING five parsed targets. -/
  16 theorem initial_root_target (x : Public) (root : State) :
  17     BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress x root) = some root := by
  18   rw [BinRawByteCollisionTargets.pred_tail]
  19   exact BinRawByteCollisionTargets.trailing_frame _ root
  20 
  21 /-- The other commitment-root position is also an existing target. -/
  22 theorem middle_root_target (pre tail : Bytes) (root : State)
  23     (position : pre.length = 38) :
  24     BinRawByteCollisionTargets.pred 3 (pre ++ bytes root ++ tail) = some root := by
  25   rw [BinRawByteCollisionTargets.pred_middle]
  26   exact BinRawByteCollisionTargets.fixed_frame 38 pre root tail position
  27 
  28 /-- Full generic coverage check: a current/earlier parsed input target equal
  29 to an answer whose address has not preceded that input is already Coll.
  30 The read/parse/non-precedence premises describe the branch being classified;
  31 they do not assert publication or a source conformance invariant. -/
  32 theorem prediction_into_collision {O : Type} (iv : State) (Q : Nat)
  33     (H : Bytes → State) (v : View Bytes State O)
  34     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  35     (budget : firstReads emptyTable v.1 ≤ Q)
  36     (a frame : Bytes) (j : Fin 5)
  37     (rootRead : Read v.1 a) (frameRead : Read v.1 frame)
  38     (target : BinRawByteCollisionTargets.pred j frame = some (H a))
  39     (notEarlier : ¬ Before v.1 a frame) :
  40     BinCombinedMerkleCollision.Coll iv Q v := by
  41   by_contra outside
  42   exact notEarlier (AllAddressCollisionTrace.parsed_target_after iv
  43     BinRawByteCollisionTargets.pred H v.1 Q consistent budget outside
  44     j a frame rootRead frameRead target)
  45 
  46 /-- In particular no new event is required for the honest C1 root in the
  47 public initialization frame, IF its address was not already read earlier. -/
  48 theorem initial_prediction_into_collision {O : Type} (iv : State) (Q : Nat)
  49     (H : Bytes → State) (v : View Bytes State O)
  50     (consistent : ∀ q ∈ v.1, q.2 = H q.1)
  51     (budget : firstReads emptyTable v.1 ≤ Q)
  52     (x : Public) (a : Bytes) (rootRead : Read v.1 a)
  53     (frameRead : Read v.1 (Fixed.semanticStartAddress x (H a)))
  54     (notEarlier : ¬ Before v.1 a (Fixed.semanticStartAddress x (H a))) :
  55     BinCombinedMerkleCollision.Coll iv Q v :=
  56   prediction_into_collision iv Q H v consistent budget a _ 2 rootRead frameRead
  57     (initial_root_target x (H a)) notEarlier
  58 
  59 /-- Exact first-definition extraction from an UNREAD-ADDRESS branch. The
  60 frame index is strictly before the first answer at a. No hypothesis about
  61 previously published roots is substituted for the unread-address condition. -/
  62 theorem later_first_definition (H : Bytes → State) (log : List (Bytes × State))
  63     (a frame : Bytes) (i : Nat) (answer : State)
  64     (consistent : ∀ q ∈ log, q.2 = H q.1)
  65     (frameRead : log[i]? = some (frame,answer))
  66     (rootRead : Read log a) (different : a ≠ frame)
  67     (unread : ∀ k, k < i → ∀ w, log[k]? ≠ some (a,w)) :
  68     ∃ t, i < t ∧ log[t]? = some (a,H a) ∧
  69       ∀ k, k < t → ∀ w, log[k]? ≠ some (a,w) := by
  70   obtain ⟨av,mem,addr⟩ := List.mem_map.mp rootRead
  71   have val := consistent av mem
  72   have pair : av = (a,H a) := Prod.ext addr (val.trans (congrArg H addr))
  73   have existsRead : ∃ t : Nat, log[t]? = some (a,H a) := by
  74     obtain ⟨t,read⟩ := List.mem_iff_getElem?.mp mem
  75     exact ⟨t,by simpa only [pair] using read⟩
  76   let t := Nat.find existsRead
  77   have atRoot : log[t]? = some (a,H a) := Nat.find_spec existsRead
  78   have unequal : t ≠ i := by
  79     intro eq
  80     rw [eq,frameRead] at atRoot
  81     exact different (congrArg Prod.fst (Option.some.inj atRoot)).symm
  82   refine ⟨t,?_,atRoot,?_⟩
  83   · by_contra h
  84     exact unread t (by omega) (H a) atRoot
  85   · intro k earlier w read
  86     have value : w = H a := consistent (a,w) (List.mem_of_getElem? read)
  87     exact Nat.find_min existsRead earlier (by simpa only [value] using read)
  88 
  89 #print axioms initial_root_target
  90 #print axioms middle_root_target
  91 #print axioms prediction_into_collision
  92 #print axioms initial_prediction_into_collision
  93 #print axioms later_first_definition
  94 end AspisRR.Round79
  95 end
```

## AspisRR79PublicationAudit.lean

```lean
   1 import AspisRR79FreshPrediction
   2 
   3 /-! Audit of the extra step needed by round 79(a). These are local scheduling
   4 and cache facts, NOT a counterexample to the full ReusedAccept experiment. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round79
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisR1 OraclePortStoredExperimentC4
  14 
  15 /-- A legal sampler: learn a value, then put it in the transcript's literal
  16 root position, before the first invoke. There is no prediction in this prefix. -/
  17 def predefiningSample (x : Public) (a : Bytes) :
  18     Nat → Unit → Program Bytes State Public :=
  19   fun _ _ => .ask a fun root =>
  20     .ask (Fixed.semanticStartAddress x root) fun _ => .done x
  21 
  22 /-- This is the ACTUAL game constructor, for arbitrary subsequent code and
  23 submission. No invocation has completed at the paid sampler frame, but the
  24 root answer was already defined at index zero, also by the sampler.
  25 Thus nonpublication alone does not imply an unread root address. -/
  26 theorem unpublished_does_not_mean_unread (H : Bytes → State) (x : Public) (a : Bytes)
  27     (code : Unit → Public → History → Program Bytes State (JointCall SRun))
  28     (forgery : Input) :
  29     let G := VisitTrace.game (predefiningSample x a) code (fun _ => ()) (fun _ => ())
  30       (.prove_h 0 (fun _ => .output forgery)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
  31     ∃ f, (Round72.cuts H G [] [])[1]? = some f ∧
  32       f.origin = .sampler ∧ f.address = Fixed.semanticStartAddress x (H a) ∧
  33       f.beforeCalls = [] ∧ f.beforeLog = [(a,H a)] ∧
  34       (VisitTrace.run H G).1[0]? = some (a,H a) ∧
  35       (VisitTrace.run H G).2.2.1[0]? = some .sampler := by
  36   intro G
  37   exact ⟨⟨.sampler,Fixed.semanticStartAddress x (H a),
  38     H (Fixed.semanticStartAddress x (H a)),[(a,H a)],[]⟩,
  39     rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  40 
  41 /-- Completion and an honest owning root receipt are compatible with a
  42 prepopulated table. This is the depth-zero case explicitly allowed by the
  43 existing RootRead interface; Round53.fresh_outside_then_owning_read gives
  44 the corresponding internal-node cache equation. -/
  45 theorem cached_completed_root (x : Public) (h : History) (t : Tree) (l : Leaf)
  46     (root : l.label = l.root) (position : l.position = 0)
  47     (cached : h.table l.address = some l.root) :
  48     Round54.RootRead x h (Round50.completedSingle t l) l.root := by
  49   refine ⟨1,l.instanceId,t,0,0,rfl,Or.inl ⟨rfl,l,l.label,false,false,
  50     (l.label,[]),rfl,rfl,position,rfl,?_⟩⟩
  51   simp only [Round50.receivedAt,Round50.completedSingle,List.take_zero,
  52     List.flatMap_nil,List.foldl_nil,cached,Option.getD_some]
  53 
  54 #print axioms unpublished_does_not_mean_unread
  55 #print axioms cached_completed_root
  56 end AspisRR.Round79
  57 end
```
