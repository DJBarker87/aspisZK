# Round 62 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR62RecoveryResidual.lean (complete source with line numbers)

```lean
   1 import AspisRR61AcceptedWitness
   2 import AspisRR59MissingInterpretation
   3
   4 set_option autoImplicit false
   5 noncomputable section
   6 namespace AspisRR.Round62
   7 open FS FS2 AspisV8PairedCommitment
   8 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10 open AspisRR.Repaired AspisRR.Operational
  11 open PVSim.Round23 PVSim.Round23.Provenance
  12 open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
  13 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  14 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  15 attribute [local instance] Classical.propDecidable
  16
  17
  18 /-- Exact residual on the actual observation. This is NOT the requested
  19 information-or-recovery dichotomy: its third arm records the missing conjunct.
  20 No first-definer case, visibility or recovery premise is added. -/
  21 theorem recovery_residual (H : Bytes → State) (T : Trace SRun (Outcome × Bool))
  22     (v : Invocation SRun) (j : Nat) (t : Tree) (l : Leaf)
  23     (read : Round56.LeafRead (VisitTrace.run H T) v j t l) :
  24     (∃ root, l.label ∈ labels (scan H T) (scan H T).length l.instanceId root) ∨
  25     Round56.MissingAt (VisitTrace.run H T) v l.instanceId t l.root ∨
  26     ((∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
  27       ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) := by
  28   by_cases known : ∃ root, l.label ∈ labels (scan H T) (scan H T).length l.instanceId root
  29   · exact Or.inl known
  30   have absent : ∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root := by
  31     intro root mem
  32     exact known ⟨root,mem⟩
  33   by_cases supplied : Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label
  34   · exact Or.inr (Or.inl ((missing_on_actual H T v l.instanceId t l.root).mpr
  35       ⟨j,l,read,rfl,rfl,supplied,absent⟩))
  36   · exact Or.inr (Or.inr ⟨absent,supplied⟩)
  37
  38
  39 /-- Same accepted witness and unchanged events as Round61, with the unresolved
  40 no-information/no-stored-label arm retained explicitly. Does not close 4(b). -/
  41 theorem accepted_recovery_residual (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
  42     (sample : Nat → Fin n → Program Bytes State Public)
  43     (runs : Public → History → Law SRun)
  44     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  45     (honest : Round54.HonestCodeWellFormed2 code)
  46     (provider : ChronologicalProviderFixed n c code)
  47     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  48     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  49     (coins : HonestIdeal.Coins) :
  50     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  51     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  52     let z := VisitTrace.run H T
  53     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  54     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  55     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
  56       Round56.Candidate D z p q kind k v ∧
  57       (Round56.Collision iv Q z ∨
  58         ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
  59           v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
  60           b.event = rootEvent ∧ b.root = committedRoot p kind ∧
  61           b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
  62           (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
  63             l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
  64             Round56.LeafRead z v j t l ∧
  65             ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
  66             ((∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
  67               Round56.MissingAt z v id t (committedRoot p kind) ∨
  68               ((∀ root, l.label ∉ labels (scan H T) (scan H T).length id root) ∧
  69                 ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label))) ∧
  70           (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
  71           (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
  72   intro G T z budget accepted
  73   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
  74     accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
  75       nc pc adv D coins budget accepted
  76   refine ⟨p,q,kind,k,v,candidate,?_⟩
  77   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  78   · exact Or.inl collision
  79   right
  80   refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
  81   intro pos bound
  82   obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
  83   refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
  84   simpa only [hi,hr] using recovery_residual H T v j t l read
  85
  86 #print axioms recovery_residual
  87 #print axioms accepted_recovery_residual
  88 end AspisRR.Round62
  89 end
```
