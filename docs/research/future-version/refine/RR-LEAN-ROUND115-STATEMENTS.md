# Round 115 complete line-numbered sources

All results are conditional authored operational-model mathematics.

## AspisRR115FreshnessAudit.lean

```lean
   1: import AspisRR115OriginGate
   2:
   3: /-! Audit of current-address freshness versus whole-chain freshness.
   4: This is a local prefix-model witness, not an accepted-game counterexample. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round115.FreshnessAudit
   8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired AspisRR.VisitTrace
  12: open PVSim.Round23 PVSim.Round23.Provenance
  13: attribute [local instance] Classical.propDecidable
  14:
  15: def val (n : Fin 256) : State := fun _ => n
  16:
  17: theorem val_injective : Function.Injective val := by
  18:   intro a b h
  19:   exact congrFun h 0
  20:
  21: def rootFrame : Bytes := RawTranscriptFrameBytes.absorb (val 0) 30
  22:   (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes (val 0) ++ List.replicate 224 0)
  23: def opening : Bytes := Fixed.openingAbsorbAddress (val 2) 31 (List.replicate 2048 0)
  24: def log0 : List (Bytes × State) :=
  25:   [(rootFrame,val 1),(Fixed.advanceInput (val 1),val 2),(opening,val 3)]
  26: def log1 : List (Bytes × State) := log0 ++
  27:   [(Fixed.challengeInput (val 3),val 9),(Fixed.advanceInput (val 3),val 4)]
  28:
  29: private theorem producer0 (n : Fin 256) (log : List (Bytes × State))
  30:     (casesN : (n = 1 ∧ log = log0) ∨ (n = 2 ∧ log = log0) ∨ (n = 3 ∧ log = log0) ∨
  31:       (n = 1 ∧ log = log1) ∨ (n = 2 ∧ log = log1) ∨
  32:       (n = 3 ∧ log = log1) ∨ (n = 4 ∧ log = log1)) :
  33:     Round98.producer log (val n) = some
  34:       (if n = 1 then rootFrame else if n = 2 then Fixed.advanceInput (val 1)
  35:        else if n = 3 then opening else Fixed.advanceInput (val 3)) := by
  36:   rcases casesN with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
  37:     ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  38:   all_goals
  39:     apply Round98.producer_exact
  40:     · simp [log0,log1]
  41:     · intro a ha
  42:       simp only [log0,log1,List.mem_append,List.mem_cons,List.not_mem_nil,
  43:         or_false,Prod.mk.injEq] at ha
  44:       rcases ha with h | h | h | h | h <;>
  45:         simp_all [val_injective.eq_iff]
  46:
  47: private theorem fixed_prefix (s : State) (tail : Bytes) :
  48:     BinRawByteCollisionTargets.fixed 0 (bytes s ++ tail) = some s := by
  49:   apply BinRawByteCollisionTargets.prefix_of_take
  50:   simp [bytes_length]
  51:
  52: private theorem decoded :
  53:     Round103.decodeRootAt log0 (Fixed.challengeInput (val 3)) 0 2 = some (val 0) ∧
  54:     Round103.decodeRootAt log1 (Fixed.challengeInput (val 4)) 1 2 = some (val 0) := by
  55:   have p01 := producer0 1 log0 (Or.inl ⟨rfl,rfl⟩)
  56:   have p02 := producer0 2 log0 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  57:   have p03 := producer0 3 log0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  58:   have p11 := producer0 1 log1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  59:   have p12 := producer0 2 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  60:   have p13 := producer0 3 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))
  61:   have p14 := producer0 4 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))))
  62:   norm_num only [Fin.reduceEq,ite_true,ite_false] at p01 p02 p03 p11 p12 p13 p14
  63:   have op (n : Nat) (hn : n ≠ 55) : Round98.predecessor n opening = some (val 2) := by
  64:     rw [Round98.predecessor,if_neg hn]
  65:     exact fixed_prefix _ _
  66:   have ad (n : Nat) (hn : n ≠ 55) (s : State) :
  67:       Round98.predecessor n (Fixed.advanceInput s) = some s := by
  68:     rw [Round98.predecessor,if_neg hn]
  69:     exact fixed_prefix _ _
  70:   have step (log : List (Bytes × State)) (fuel n : Nat) (s t : State) (a : Bytes)
  71:       (hp : Round98.producer log s = some a)
  72:       (ht : Round98.predecessor n a = some t) :
  73:       Round98.traceBack log (fuel+1) n s = Round98.traceBack log fuel (n-1) t := by
  74:     change (Round98.producer log s).bind (fun a =>
  75:       (Round98.predecessor n a).bind (fun t => Round98.traceBack log fuel (n-1) t)) = _
  76:     rw [hp]
  77:     change (Round98.predecessor n a).bind (fun t => Round98.traceBack log fuel (n-1) t) = _
  78:     rw [ht]
  79:     rfl
  80:   have t0 : Round98.traceBack log0 2 64 (val 3) = some rootFrame := by
  81:     rw [step log0 1 64 _ _ _ p03 (op 64 (by omega)),
  82:       step log0 0 63 _ _ _ p02 (ad 63 (by omega) _)]
  83:     exact p01
  84:   have t1 : Round98.traceBack log1 3 65 (val 4) = some rootFrame := by
  85:     rw [step log1 2 65 _ _ _ p14 (ad 65 (by omega) _),
  86:       step log1 1 64 _ _ _ p13 (op 64 (by omega)),
  87:       step log1 0 63 _ _ _ p12 (ad 63 (by omega) _)]
  88:     exact p11
  89:   have root : Round98.inputRoot rootFrame = some (val 0,2) :=
  90:     Round98.row30_root (val 0) (val 0) (List.replicate 224 0)
  91:   have decode (log : List (Bytes × State)) (a : Bytes) (d : Nat) (s : State)
  92:       (frame : Bytes) (root : State)
  93:       (hf : BinRawByteCollisionTargets.fixed 0 a = some s)
  94:       (ht : Round98.traceBack log (64+d-Round98.rootPhase 2) (64+d) s = some frame)
  95:       (hr : Round98.inputRoot frame = some (root,2)) :
  96:       Round103.decodeRootAt log a d 2 = some root := by
  97:     rw [Round103.decodeRootAt,hf]
  98:     change (Round98.traceBack log (64+d-Round98.rootPhase 2) (64+d) s).bind _ = _
  99:     rw [ht]
 100:     change (Round98.inputRoot frame).bind _ = _
 101:     rw [hr]
 102:     rfl
 103:   exact ⟨decode log0 _ 0 _ rootFrame _ (fixed_prefix _ _) t0 root,
 104:     decode log1 _ 1 _ rootFrame _ (fixed_prefix _ _) t1 root⟩
 105:
 106: /-- Both exact Eligible' prefixes lie on one chain. The second prefix already
 107: contains the first squeeze, yet still passes Eligible'. No premises. x and
 108: base provide only data for a completed depth-zero publication. -/
 109: theorem two_eligible_prefixes (x : Public) (base : Leaf) :
 110:     ∃ (past : Round96.Past) (s0 s1 : Round105.Selection),
 111:       let f0 : Round105.Prefix := ⟨.verifier,Fixed.challengeInput (val 3),log0,past⟩
 112:       let f1 : Round105.Prefix := ⟨.verifier,Fixed.challengeInput (val 4),log1,past⟩
 113:       s0.block = 0 ∧ s1.block = 1 ∧
 114:       Round110.Eligible' f0 s0 ∧ Round110.Eligible' f1 s1 ∧
 115:       (Fixed.challengeInput (val 3),val 9) ∈ f1.log := by
 116:   let l : Leaf := { base with label := val 0, root := val 0 }
 117:   let call := Round47.replay x Provenance.empty.history (Round50.completedSingle .C1 l)
 118:   let past : Round96.Past := [(x,Provenance.empty.history,call)]
 119:   have own : Round96.OwnerAt past (val 0) (0,l.instanceId,.C1) := by
 120:     refine ⟨x,Provenance.empty.history,call,rfl,?_,1,0,0,rfl⟩
 121:     simp [call,Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
 122:       PVSim.Round23.drawn,drawData,receivedRoots,Round50.completedSingle,
 123:       SRun.erase,SEvent.erase,Provenance.empty,l]
 124:   obtain ⟨owner,selected,_⟩ := Round96.selectOwner_exists past (val 0) ⟨_,own⟩
 125:   let s0 : Round105.Selection := ⟨0,2,val 0,owner⟩
 126:   let s1 : Round105.Selection := ⟨1,2,val 0,owner⟩
 127:   have frame : Round84.Frame x .opening opening :=
 128:     Round84.Frame.opening (val 2) 31 2048 (List.replicate 2048 0) rfl (List.length_replicate ..)
 129:   have fresh0 : ∀ v, (Fixed.challengeInput (val 3),v) ∉ log0 := by
 130:     intro v h
 131:     simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 132:     rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
 133:     · have := congrArg List.length h
 134:       simp only [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,
 135:         List.length_append,bytes_length,List.length_cons,List.length_nil,List.length_replicate,
 136:         show (RawTranscriptFrameBytes.lengthBytes 256).length = 4 from rfl] at this
 137:       omega
 138:     · have := congrArg (fun a : Bytes => a.drop 32) h
 139:       simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
 140:     · have := congrArg List.length h
 141:       simp only [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
 142:         RawTranscriptFrameBytes.absorb,List.length_append,bytes_length,List.length_cons,
 143:         List.length_nil,List.length_replicate] at this
 144:       omega
 145:   have fresh1 : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log1 := by
 146:     intro v h
 147:     simp only [log1,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
 148:       Prod.mk.injEq] at h
 149:     rcases h with h | ⟨h,_⟩ | ⟨h,_⟩
 150:     · have h' : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log0 := by
 151:         intro v h
 152:         simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 153:         rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
 154:         · have := congrArg List.length h
 155:           simp only [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,
 156:             List.length_append,bytes_length,List.length_cons,List.length_nil,List.length_replicate,
 157:             show (RawTranscriptFrameBytes.lengthBytes 256).length = 4 from rfl] at this
 158:           omega
 159:         · have := congrArg (fun a : Bytes => a.drop 32) h
 160:           simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
 161:         · have := congrArg List.length h
 162:           simp only [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
 163:             RawTranscriptFrameBytes.absorb,List.length_append,bytes_length,List.length_cons,
 164:             List.length_nil,List.length_replicate] at this
 165:           omega
 166:       exact h' v h
 167:     · have := congrArg (fun a : Bytes => a.head?) h
 168:       norm_num [Fixed.challengeInput,bytes,val] at this
 169:     · have := congrArg (fun a : Bytes => a.drop 32) h
 170:       simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
 171:   refine ⟨past,s0,s1,rfl,rfl,⟨⟨fresh0,decoded.1,selected⟩,?_⟩,
 172:     ⟨⟨fresh1,decoded.2,selected⟩,?_⟩,by simp [log1]⟩
 173:   · exact ⟨x,opening,.opening,(fun _ => val 3),frame,(by intro h; cases h),
 174:       by simp [log0],by intro n hn; change n < 0 at hn; omega,rfl⟩
 175:   · refine ⟨x,opening,.opening,(fun n => if n = 0 then val 3 else val 4),frame,
 176:       (by intro h; cases h),by simp [log1,log0],?_,rfl⟩
 177:     intro n hn
 178:     change n < 1 at hn
 179:     have : n = 0 := by omega
 180:     subst n
 181:     simp [log1]
 182:
 183: #print axioms val_injective
 184: #print axioms two_eligible_prefixes
 185: end AspisRR.Round115.FreshnessAudit
 186: end
```

## AspisRR115Inclusion.lean

```lean
   1: import AspisRR115OriginGate
   2:
   3: /-! Prefix-only selection with unconditional chosen-chain coverage under the
   4: existing accepted operational-model premises. No probability bound is claimed. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round115
   8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  12: open PVSim.Round23 PVSim.Round23.Provenance
  13: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  14: open Round77 Round51 Round102 Round110 Round111
  15: attribute [local instance] Classical.propDecidable
  16:
  17: /-- Round113 inclusion with precisely the authorized gate replacement; no new premise. -/
  18: theorem accepted_E_double_prime_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
  19:     (n c Q Q_H Q_S : Nat)
  20:     (sample : Nat → Fin n → Program Bytes State Public)
  21:     (runs : Public → History → Law SRun)
  22:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
  23:     (provider : ChronologicalProviderFixed n c code)
  24:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
  25:     (sourceBudget : Round71.SourceOpeningBudget code)
  26:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  27:     (coins : HonestIdeal.Coins) :
  28:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  29:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
  30:     let z := run H T
  31:     Round95.HonestRunsClassified code z.2.2.2 →
  32:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
  33:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
  34:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
  35:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
  36:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
  37:     ∃ j, E''_j iv Q H T j := by
  38:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
  39:     hashBudget samplerTotal
  40:   obtain ⟨j,event⟩ := Round113.accepted_E_prime_inclusion H x0 iv n c Q Q_H Q_S
  41:     sample runs code provider law sourceBudget nc pc adv D coins honest budget accepted
  42:     noMissing noCollision noDuplicate noOutside noReuse hashBudget samplerTotal
  43:   exact ⟨j,E_prime_subset D iv Q H T j event⟩
  44:
  45: #print axioms accepted_E_double_prime_inclusion
  46: end AspisRR.Round115
  47: end
```

## AspisRR115OriginGate.lean

```lean
   1: import AspisRR113Inclusion
   2: import AspisRR114PrefixBound
   3:
   4: /-! The authorized prefix-origin replacement. The gate inspects no answer,
   5: completed observation, finalIndex or Invocation.after field. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round115
   9: open FS FS2 AspisV8PairedCommitment AspisR1
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisV8R19.OracleResampling AspisRR.VisitTrace
  13: open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  14: attribute [local instance] Classical.propDecidable
  15:
  16: def OriginGate (origin : VisitTrace.Origin) : Prop :=
  17:   origin = .adversary ∨ origin = .sampler ∨ origin = .verifier
  18:
  19: /-- Exactly the round-113 chronological event, with the authorized origin
  20: replacement and the unchanged full ChainScannerEvent. -/
  21: def E''_j (iv : State) (Q : Nat) (H : Bytes → State)
  22:     (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  23:   ∃ (f : Round72.QueryCut) (s : Round105.Selection),
  24:     (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
  25:     Round110.selector (Round105.prefixOfCut f) = some s ∧
  26:     Round110.Eligible' (Round105.prefixOfCut f) s ∧ OriginGate f.origin ∧
  27:     Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
  28:       (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
  29:       (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
  30:       ((run H T).1.drop j,())
  31:
  32: theorem paidOrFinal_origin (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  33:     (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut)
  34:     (old : Round113.PaidOrFinal D H T j f) : OriginGate f.origin := by
  35:   rcases old with (adv | sampler) | ⟨_,verifier,_⟩
  36:   · exact Or.inl adv
  37:   · exact Or.inr (Or.inl sampler)
  38:   · exact Or.inr (Or.inr verifier)
  39:
  40: theorem E_prime_subset (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
  41:     (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (j : Nat)
  42:     (old : Round113.E'_j D iv Q H T j) : E''_j iv Q H T j := by
  43:   obtain ⟨f,s,atCut,len,selected,eligible,gate,event⟩ := old
  44:   exact ⟨f,s,atCut,len,selected,eligible,paidOrFinal_origin D H T j f gate,event⟩
  45:
  46: /-- Explicit prefix invariance, with no completed-run premise. -/
  47: theorem originGate_prefix (f : Round72.QueryCut) :
  48:     OriginGate f.origin = OriginGate (Round105.prefixOfCut f).origin := rfl
  49:
  50: #print axioms paidOrFinal_origin
  51: #print axioms E_prime_subset
  52: #print axioms originGate_prefix
  53: end AspisRR.Round115
  54: end
```
