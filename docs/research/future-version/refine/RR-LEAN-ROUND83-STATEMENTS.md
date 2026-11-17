# Round 83 — full statements and numbered source

Authored-model diagnostics only. No propositional hypotheses. Data parameters and explicit oracles are visible below. No HonestReadsClassified or HonestRunsClassified is installed; the requested bridge remains unproved.

```lean
   1 import AspisRR82ReadClassificationAudit
   2 import AspisRR77ChainedGuard
   3 
   4 /-! Round 83 separation STOP at the unrestricted model byte boundary.
   5 This is not a client execution or a source-to-model refinement. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round83
   9 open FS FS2 AspisV8PairedCommitment AspisR1
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisRR.Repaired AspisRR.Operational
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 open AspisRR.VisitTrace Round50
  15 attribute [local instance] Classical.propDecidable
  16 
  17 def absorbedState : State := fun j => if j.val = 0 then 0x10 else 0
  18 
  19 def overlappingSalt : State := fun j => if j.val = 26 then 160 else 0
  20 
  21 /-- Only 39 literal bytes reduce here. The leaf payload has length five.
  22 The source's production fixed-width leaves are not asserted to have this width. -/
  23 theorem row_zero_is_salted_leaf :
  24     RawTranscriptFrameBytes.rowZero absorbedState =
  25       Fixed.saltedLeafAddress 0 [0,0,0,0,0] overlappingSalt := by
  26   rfl
  27 
  28 /-- A genuine initial read and its received-state row-zero absorb. The empty
  29 returned event list is explicit; no ordinary opening is used. -/
  30 def prefixCode (root : State) :
  31     Unit → Public → History → Program Bytes State (JointCall SRun) :=
  32   fun _ x h => .ask (Fixed.semanticStartAddress x root) fun s =>
  33     .ask (RawTranscriptFrameBytes.rowZero s) fun _ =>
  34       .done (Round47.replay x h ⟨[],[],none⟩)
  35 
  36 theorem prefix_h4 (root : State) :
  37     Round77.HonestCodeWellFormed4 (prefixCode root) := by
  38   constructor
  39   · refine ⟨⟨?_,?_⟩,?_⟩
  40     · intro seed x h H
  41       simpa [prefixCode,Round49.emptyCode,eval] using
  42         Round54.honest_satisfier.1 seed x h H
  43     · intro seed x h H
  44       simpa [prefixCode,Round49.emptyCode,eval] using
  45         Round54.honest_satisfier.2 seed x h H
  46     · intro seed x h H
  47       simpa [prefixCode,Round49.emptyCode,eval] using
  48         Round68.honest_satisfier.2 seed x h H
  49   · intro seed x h H i s v hit
  50     cases i with
  51     | zero =>
  52       have eq := congrArg Prod.fst (Option.some.inj hit)
  53       exact False.elim (Round76.start_ne_challenge x root s eq)
  54     | succ i =>
  55       cases i with
  56       | zero =>
  57         have eq := congrArg List.length (congrArg Prod.fst (Option.some.inj hit))
  58         simp [RawTranscriptFrameBytes.rowZero,Fixed.challengeInput,bytes_length] at eq
  59       | succ i => simp [prefixCode,eval] at hit
  60 
  61 /-- The second read is FIRST at that exact salted-leaf byte address, has a
  62 received-state ChainAt witness in the same log, and has no structured save.
  63 No collision exclusion is assumed or concluded. -/
  64 theorem first_transcript_leaf_without_tree (x : Public) (root : State) :
  65     let K : Bytes → State := fun _ => absorbedState
  66     let z := eval K (prefixCode root () x Provenance.empty.history)
  67     let a := Fixed.saltedLeafAddress 0 [0,0,0,0,0] overlappingSalt
  68     z.1[1]? = some (a,absorbedState) ∧
  69     (∀ q ∈ z.1.take 1, q.1 ≠ a) ∧
  70     Round77.ChainAt x z.1 root (fun _ => []) 1 1 absorbedState ∧
  71     (∀ t l, ¬ Round49.Saved z.2.privateRun t l) := by
  72   intro K z a
  73   have different : Fixed.semanticStartAddress x root ≠ a := by
  74     intro eq
  75     have head := congrArg List.head? eq
  76     simp [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
  77       RawTranscriptFrameBytes.semanticDomain,a,Fixed.saltedLeafAddress,
  78       BinMerkle32Leaf.leafInput] at head
  79   refine ⟨?_,?_,?_,?_⟩
  80   · simpa [z,prefixCode,eval,K,a] using congrArg
  81       (fun b => some (b,absorbedState)) row_zero_is_salted_leaf
  82   · intro q mem
  83     have eq : q = (Fixed.semanticStartAddress x root,absorbedState) := by
  84       simpa [z,prefixCode,eval,K] using mem
  85     subst q
  86     exact different
  87   · apply Round77.ChainAt.step 0 0 1 absorbedState absorbedState
  88       (Round77.ChainAt.start 0 absorbedState (by rfl)) (by omega) (by omega)
  89     rfl
  90   · intro t l
  91     simp [z,prefixCode,eval,Round47.replay,Round49.Saved]
  92 
  93 /-- Equal input grammars alone do not imply the existing Coll. This singleton
  94 has budget one; it is a byte-grammar diagnostic, not an own-chain execution. -/
  95 theorem overlap_alone_not_coll :
  96     ¬ BinCombinedMerkleCollision.Coll (fun _ => 2) 1
  97       ([(RawTranscriptFrameBytes.rowZero absorbedState, (fun _ => 1 : State))], ()) := by
  98   have parsed : BinMerkleNodeCodec.parse
  99       (RawTranscriptFrameBytes.rowZero absorbedState) = none := by
 100     cases hit : BinMerkleNodeCodec.parse
 101         (RawTranscriptFrameBytes.rowZero absorbedState) with
 102     | none => rfl
 103     | some cs =>
 104       have head := congrArg List.head? (BinMerkleNodeCodec.parse_sound hit)
 105       simp [BinMerkle32Path.nodeInput,RawTranscriptFrameBytes.rowZero,
 106         bytes,absorbedState] at head
 107   have targets : ∀ j : Fin 5, BinRawByteCollisionTargets.pred j
 108       (RawTranscriptFrameBytes.rowZero absorbedState) ≠ some (fun _ => 1 : State) := by
 109     intro j
 110     fin_cases j
 111     · simp [BinRawByteCollisionTargets.pred,BinRawByteCollisionTargets.child,parsed]
 112     · simp [BinRawByteCollisionTargets.pred,BinRawByteCollisionTargets.child,parsed]
 113     · intro hit
 114       have eq := congrArg (fun o : Option State => o.map (fun s => s 0)) hit
 115       change some 0 = some 1 at eq
 116       cases eq
 117     · simp [BinRawByteCollisionTargets.pred,BinRawByteCollisionTargets.fixed,
 118         RawTranscriptFrameBytes.rowZero,bytes_length]
 119     · intro hit
 120       have eq := congrArg (fun o : Option State => o.map (fun s => s 0)) hit
 121       change some 16 = some 1 at eq
 122       cases eq
 123   intro bad
 124   rcases bad with ⟨_, _, equal | old | target⟩ | bad
 125   · have eq := congrArg (fun s : State => s 0) equal
 126     cases eq
 127   · obtain ⟨b,hit⟩ := old
 128     cases hit
 129   · obtain ⟨j,b,eq | defined,hit⟩ := target
 130     · subst b
 131       exact targets j hit
 132     · exact False.elim (defined rfl)
 133   · exact bad
 134 
 135 #print axioms overlap_alone_not_coll
 136 #print axioms row_zero_is_salted_leaf
 137 #print axioms prefix_h4
 138 #print axioms first_transcript_leaf_without_tree
 139 end AspisRR.Round83
 140 end
```
