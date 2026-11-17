# Round 65 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR65AllOpeningCoverage.lean (complete source with line numbers)

```lean
   1 import AspisRR64MissingLabelSHA2
   2
   3 /-! Obligation 5 audit. Same-instance label knowledge is not position coverage.
   4 No event, source predicate, or existing theorem is changed. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round65
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
  14 open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
  15 open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
  16 attribute [local instance] Classical.propDecidable
  17
  18 /-- The material promotion required by Owned is false, even with identical
  19 instance, root, address and label. Position is not encoded by Leaf.address.
  20 This is a counterexample to the local promotion, not an accepted forgery. -/
  21 theorem known_label_not_available (x : Public) (l : Leaf) :
  22     let m := { l with position := l.position + 1 }
  23     KnownLabel [Round56.shown x m] l.instanceId l.label ∧
  24     ¬ Round56.Available [Round56.shown x m] 1 l.instanceId l.root
  25       l.position l.address l.label := by
  26   intro m
  27   constructor
  28   · exact ⟨0,Round56.shown x m,m,by simp,by simp,
  29       Round56.visible_satisfier x m,rfl,rfl⟩
  30   · rintro ⟨k,v,q,bound,hit,visible,hi,hr,pos,addr,lab⟩
  31     have zero : k = 0 := by omega
  32     subst k
  33     simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
  34     subst v
  35     have same : q = m := by
  36       have opening := visible.1
  37       simpa [Round56.shown,Round47.replay,SRun.erase,SEvent.erase] using opening
  38     subst q
  39     change l.position + 1 = l.position at pos
  40     omega
  41
  42 /-- In particular, repeating the same unsatisfied requirement 22 times does
  43 not repair it. This retains duplicate indices and the exact Covered body. -/
  44 theorem known_labels_not_covered (x : Public) (l : Leaf) :
  45     let m := { l with position := l.position + 1 }
  46     (∀ _ : Fin 22, KnownLabel [Round56.shown x m] l.instanceId l.label) ∧
  47     ¬ Round56.Covered [Round56.shown x m] l.instanceId l.root
  48       (fun _ => (l.position,l.address,l.label)) := by
  49   intro m
  50   obtain ⟨known,missing⟩ := known_label_not_available x l
  51   refine ⟨fun _ => known,?_⟩
  52   intro covered
  53   exact missing (covered 0)
  54
  55 /-- Exact all-opening information consequence available from Round64. This
  56 keeps ONE candidate/instance/build/cut for every position, but does NOT claim
  57 Owned: the visible label's position/root/address have not been identified. -/
  58 theorem accepted_all_labels (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
  59     (sample : Nat → Fin n → Program Bytes State Public)
  60     (runs : Public → History → Law SRun)
  61     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  62     (honest : Round54.HonestCodeWellFormed2 code)
  63     (provider : ChronologicalProviderFixed n c code)
  64     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  65     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  66     (coins : HonestIdeal.Coins) :
  67     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  68     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  69     let z := VisitTrace.run H T
  70     (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
  71     RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
  72     ¬ Round56.Reuse D z → ¬ Round56.Outside D z →
  73     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  74     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
  75       (id : CommitmentId) (t : Tree),
  76       Round56.Candidate D z p q kind k v ∧
  77       Round56.Instance v id t (committedRoot p kind) ∧
  78       ∀ pos : Fin 22, ∃ j l, Round56.LeafRead z v j t l ∧
  79         l.instanceId = id ∧ l.root = committedRoot p kind ∧
  80         l.address = leaf p kind pos.val ∧
  81         ∃ root, l.label ∈ labels (scan H T) (scan H T).length id root := by
  82   intro G T z budget accepted noReuse noOutside noMissing noCollision
  83   obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
  84     Round64.accepted_first_definer_cases H x0 iv n c Q sample runs code honest
  85       provider law nc pc adv D coins budget accepted
  86   rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  87   · exact False.elim (noCollision collision)
  88   refine ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,?_⟩
  89   intro pos
  90   obtain ⟨j,l,hi,hr,addr,mem,read,classified,cases⟩ := leaves pos.val pos.isLt
  91   refine ⟨j,l,read,hi,hr,addr,?_⟩
  92   rcases cases with reused | planted | known | missing
  93   · exact False.elim (noReuse (reuse pos.val pos.isLt reused))
  94   · exact False.elim (noOutside (outside pos.val pos.isLt planted))
  95   · exact known
  96   · exact False.elim (noMissing missing)
  97
  98 #print axioms known_label_not_available
  99 #print axioms known_labels_not_covered
 100 #print axioms accepted_all_labels
 101 end AspisRR.Round65
 102 end
```
