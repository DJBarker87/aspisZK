# Round 116 complete line-numbered sources

All results are conditional authored operational-model mathematics.

## AspisRR116CachedScanner.lean

```lean
   1: import AspisRR102Q22Kernel
   2: import AspisRR102BackgroundSampling
   3:
   4: /-! Unnormalised scanner domination under the actual lazy continuation.
   5: The finite advance-address background is integrated out symbolically. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round116.CachedScanner
   9: open AspisRR.Round102
  10: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
  11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  13: attribute [local instance] Classical.propDecidable
  14:
  15: /-- Full logged chain linkage, including squeeze answers. -/
  16: def ChainReceipt {O : Type} (absorb : Bytes) (states blocks : Fin 8 → State)
  17:     (r : View Bytes State O) : Prop :=
  18:   (absorb,states 0) ∈ r.1 ∧
  19:   (∀ i : Fin 7, (Fixed.advanceInput (states i.castSucc),states i.succ) ∈ r.1) ∧
  20:   (∀ i, (Fixed.challengeInput (states i),blocks i) ∈ r.1)
  21:
  22: def ChainScannerEvent {O : Type} (iv : State) (Q : Nat)
  23:     (before : List (Bytes × State)) (t : Table Bytes State)
  24:     (absorb : Bytes) (P : (Fin 8 → State) → Prop) (r : View Bytes State O) : Prop :=
  25:   let full : View Bytes State O := (before ++ r.1,r.2)
  26:   ∃ states blocks, ChainReceipt absorb states blocks full ∧
  27:     (∀ i, t (Fixed.challengeInput (states i)) = none) ∧
  28:     firstReads emptyTable full.1 ≤ Q ∧
  29:     ¬ BinCombinedMerkleCollision.Coll iv Q full ∧ P blocks
  30:
  31: private theorem receipt_states {O : Type} (H : Bytes → State)
  32:     (absorb : Bytes) (states blocks : Fin 8 → State) (r : View Bytes State O)
  33:     (consistent : ∀ av ∈ r.1, av.2 = H av.1)
  34:     (receipt : ChainReceipt absorb states blocks r) :
  35:     ∀ i, states i = chainState H absorb i.val := by
  36:   have step : ∀ n (h : n < 8), states ⟨n,h⟩ = chainState H absorb n := by
  37:     intro n
  38:     induction n with
  39:     | zero => intro h; exact consistent _ receipt.1
  40:     | succ n ih =>
  41:       intro h
  42:       have e := consistent _ (receipt.2.1 ⟨n,by omega⟩)
  43:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (chainState H absorb n))
  44:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (states ⟨n,by omega⟩)) at e
  45:       rw [e,ih (by omega)]
  46:   intro i
  47:   exact step i.val i.isLt
  48:
  49: private theorem receipt_distinct {O : Type} (H : Bytes → State)
  50:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
  51:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
  52:     (different : kind ≠ .advance) (states blocks : Fin 8 → State)
  53:     (r : View Bytes State O) (consistent : ∀ av ∈ r.1, av.2 = H av.1)
  54:     (receipt : ChainReceipt absorb states blocks r)
  55:     (budget : firstReads emptyTable r.1 ≤ Q)
  56:     (clean : ¬ BinCombinedMerkleCollision.Coll iv Q r) :
  57:     Round101.DistinctReservedCoordinates (fun i => Fixed.challengeInput (states i)) := by
  58:   have eq := receipt_states H absorb states blocks r consistent receipt
  59:   have derived := q22_distinct_off_Coll H iv Q r consistent budget clean
  60:     x absorb kind frame different
  61:     (List.mem_map.mpr ⟨_,receipt.1,rfl⟩)
  62:     (fun n hn => List.mem_map.mpr ⟨_,receipt.2.1 ⟨n,hn⟩,by rw [eq]; rfl⟩)
  63:   intro i j same
  64:   apply derived
  65:   simpa only [eq] using same
  66:
  67: private theorem complete_same (u : Table Bytes State) (H K : Bytes → State)
  68:     (a : Bytes) (present : ∃ value, u a = some value) :
  69:     complete u H a = complete u K a := by
  70:   obtain ⟨value,hit⟩ := present
  71:   rw [complete_cached u H a value hit,complete_cached u K a value hit]
  72:
  73: private theorem states_fixed (u : Table Bytes State) (H K : Bytes → State)
  74:     (absorb : Bytes) (base : ∃ value, u absorb = some value)
  75:     (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value) :
  76:     ∀ n, chainState (complete u H) absorb n = chainState (complete u K) absorb n := by
  77:   intro n
  78:   induction n with
  79:   | zero => exact complete_same u H K absorb base
  80:   | succ n ih =>
  81:     simp only [chainState,ih]
  82:     exact complete_same u H K _ (background _)
  83:
  84: private theorem full_consistent {O : Type} (before : List (Bytes × State))
  85:     (u : Table Bytes State) (H : Bytes → State) (p : Program Bytes State O)
  86:     (cached : ∀ av ∈ before, u av.1 = some av.2) :
  87:     ∀ av ∈ before ++ (eval (complete u H) p).1, av.2 = complete u H av.1 := by
  88:   intro av mem
  89:   rcases List.mem_append.mp mem with earlier | later
  90:   · exact (complete_cached u H av.1 av.2 (cached av earlier)).symm
  91:   · exact eval_entry _ p av later
  92:
  93: /-- The background is cached only for the internal presampling proof. It
  94: will be integrated out, not imposed as a protocol premise. -/
  95: private theorem cached_background_domination {O : Type}
  96:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
  97:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
  98:     (notAdvance : kind ≠ .advance)
  99:     (before : List (Bytes × State)) (original u : Table Bytes State)
 100:     (cached : ∀ av ∈ before, u av.1 = some av.2)
 101:     (base : ∃ value, u absorb = some value)
 102:     (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value)
 103:     (unchanged : ∀ s, u (Fixed.challengeInput s) = original (Fixed.challengeInput s))
 104:     (p : Program Bytes State O) (P : (Fin 8 → State) → Prop) :
 105:     lazyMean p u (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤
 106:       mean (fun blocks => if P blocks then (1 : ℚ) else 0) := by
 107:   let K : Bytes → State := fun _ => Classical.choice inferInstance
 108:   let states : Fin 8 → State := fun i => chainState (complete u K) absorb i.val
 109:   let address : Fin 8 → Bytes := fun i => Fixed.challengeInput (states i)
 110:   have matchStates : ∀ H ss bs,
 111:       ChainReceipt absorb ss bs (before ++ (eval (complete u H) p).1,(eval (complete u H) p).2) →
 112:       ss = states := by
 113:     intro H ss bs receipt
 114:     funext i
 115:     exact (receipt_states _ _ ss bs _ (full_consistent before u H p cached) receipt i).trans
 116:       (states_fixed u H K absorb base background i.val)
 117:   by_cases possible : ∃ H, ChainScannerEvent iv Q before original absorb P (eval (complete u H) p)
 118:   · obtain ⟨H,ss,bs,receipt,fresh,budget,clean,ok⟩ := possible
 119:     have eq := matchStates H ss bs receipt
 120:     subst ss
 121:     have distinct : Round101.DistinctReservedCoordinates address :=
 122:       receipt_distinct _ iv Q x absorb kind frame notAdvance states bs _
 123:         (full_consistent before u H p cached) receipt budget clean
 124:     have freshU : ∀ i, u (address i) = none := by
 125:       intro i; exact (unchanged _).trans (fresh i)
 126:     apply domination_from_linkage address distinct p u freshU P
 127:     intro values J event
 128:     have retained : ∀ a value, u a = some value → install address values u a = some value := by
 129:       intro a value hit
 130:       rw [install_outside address values u a]
 131:       · exact hit
 132:       · intro i eq
 133:         have impossible := freshU i
 134:         rw [eq,hit] at impossible
 135:         cases impossible
 136:     have newCached : ∀ av ∈ before, install address values u av.1 = some av.2 := by
 137:       intro av mem; exact retained _ _ (cached av mem)
 138:     obtain ⟨ss,bs,rcpt,_,_,_,ok⟩ := event
 139:     have newCons := full_consistent before (install address values u) J p newCached
 140:     have seq : ss = states := by
 141:       funext i
 142:       rw [receipt_states _ _ ss bs _ newCons rcpt i]
 143:       have hbg : ∀ a, (∃ value, u a = some value) →
 144:           complete (install address values u) J a = complete u K a := by
 145:         intro a present
 146:         obtain ⟨value,hit⟩ := present
 147:         rw [complete_cached _ J a value (retained a value hit),complete_cached u K a value hit]
 148:       have same : ∀ n, chainState (complete (install address values u) J) absorb n =
 149:           chainState (complete u K) absorb n := by
 150:         intro n
 151:         induction n with
 152:         | zero => exact hbg absorb base
 153:         | succ n ih => simp only [chainState,ih]; exact hbg _ (background _)
 154:       exact same i.val
 155:     subst ss
 156:     have beq : bs = values := by
 157:       funext i
 158:       have entry := newCons _ (rcpt.2.2 i)
 159:       exact entry.trans (complete_cached _ J (address i) (values i)
 160:         (install_at address distinct values u i))
 161:     simpa only [beq] using ok
 162:   · have zero : lazyMean p u
 163:         (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤ 0 := by
 164:       apply lazyMean_bound
 165:       intro H
 166:       have absent : ¬ ChainScannerEvent iv Q before original absorb P (eval (complete u H) p) :=
 167:         fun hit => possible ⟨H,hit⟩
 168:       simp only [if_neg absent,le_refl]
 169:     apply le_trans zero
 170:     apply FS.mean_nonneg
 171:     intro blocks
 172:     split <;> norm_num
 173:
 174: /-- A prefix-cached absorb needs no presampling. Only advance inputs are
 175: prefilled, and they are disjoint from all squeezes. This also covers malformed
 176: prefixes whose selected absorb frame itself has kind squeeze. -/
 177: theorem cached_absorb_coverage {O : Type}
 178:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
 179:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
 180:     (notAdvance : kind ≠ .advance)
 181:     (before : List (Bytes × State)) (t : Table Bytes State)
 182:     (cached : ∀ av ∈ before, t av.1 = some av.2)
 183:     (base : ∃ value, t absorb = some value)
 184:     (p : Program Bytes State O) (M : Finset (Fin (2^18))) :
 185:     lazyMean p t (fun r => if ChainScannerEvent iv Q before t absorb
 186:       (RawScannerInside M) r then 1 else 0) ≤
 187:       (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
 188:   apply le_trans ?_ (rawScanner_kernel M)
 189:   let addresses := Finset.univ.toList.map Fixed.advanceInput
 190:   rw [prefill_law addresses p t]
 191:   apply lazyMean_bound
 192:   intro H
 193:   let u := (eval (complete t H) (prefill addresses t)).2
 194:   apply cached_background_domination iv Q x absorb kind frame notAdvance before t u
 195:   · intro av mem
 196:     exact prefill_extension _ t H _ _ (cached av mem)
 197:   · obtain ⟨value,hit⟩ := base
 198:     exact ⟨value,prefill_extension _ t H _ _ hit⟩
 199:   · intro s
 200:     exact ⟨complete t H (Fixed.advanceInput s),prefill_present _ t (complete t H) _
 201:       (by simp [addresses])⟩
 202:   · intro s
 203:     apply prefill_outside
 204:     simp only [addresses,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,not_exists]
 205:     intro y
 206:     exact (Round84.frames_separate (x := x) (Round84.Frame.advance y) (Round84.Frame.squeeze s)
 207:       (by intro eq; cases eq))
 208:
 209: #print axioms cached_absorb_coverage
 210: end AspisRR.Round116.CachedScanner
 211: end
```

## AspisRR116ChainUniqueness.lean

```lean
   1: import AspisRR116EarliestEligible
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round116
   6: open FS FS2 AspisV8PairedCommitment
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  10:
  11: /-- Actual chronological cuts have nested strict prefixes. In particular an
  12: earlier cut's current input is in every later cut's strict prefix. -/
  13: theorem cut_order {O : Type} (H : Bytes → State) (T : Trace SRun O)
  14:     (i j : Nat) (f g : Round72.QueryCut)
  15:     (fi : (Round72.cuts H T [] [])[i]? = some f)
  16:     (gj : (Round72.cuts H T [] [])[j]? = some g) (lt : i < j) :
  17:     (∀ av ∈ f.beforeLog, av ∈ g.beforeLog) ∧ (f.address,f.answer) ∈ g.beforeLog := by
  18:   have flen : f.beforeLog.length = i := by simpa using (Round73.indexed_cut H T [] [] i f fi).1
  19:   have glen : g.beforeLog.length = j := by simpa using (Round73.indexed_cut H T [] [] j g gj).1
  20:   obtain ⟨ft,fs⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? fi)).1
  21:   obtain ⟨gt,gs⟩ := (Round72.cut_prefix H T [] [] g (List.mem_of_getElem? gj)).1
  22:   have fw : (run H T).1 = f.beforeLog ++ (f.address,f.answer)::ft := by simpa using fs
  23:   have gw : (run H T).1 = g.beforeLog ++ (g.address,g.answer)::gt := by simpa using gs
  24:   have inG : ∀ b av, b < j → (run H T).1[b]? = some av → av ∈ g.beforeLog := by
  25:     intro b av bound hit
  26:     rw [gw,List.getElem?_append_left (by omega)] at hit
  27:     exact List.mem_of_getElem? hit
  28:   constructor
  29:   · intro av mem
  30:     obtain ⟨b,hit⟩ := List.mem_iff_getElem?.mp mem
  31:     have bound := (List.getElem?_eq_some_iff.mp hit).1
  32:     apply inG b av (by omega)
  33:     rw [fw,List.getElem?_append_left bound]
  34:     exact hit
  35:   · apply inG i (f.address,f.answer) lt
  36:     rw [fw,← flen,List.getElem?_append_right (le_refl _),Nat.sub_self]
  37:     rfl
  38:
  39: /-- At most ONE actual index per selected chain satisfies EarliestEligible.
  40: Chain identity here is equality of the prefix-selected absorb, not an
  41: assumption of uniqueness or a verifier-count hypothesis. -/
  42: theorem at_most_one_per_chain {O : Type} (H : Bytes → State) (T : Trace SRun O)
  43:     (i j : Nat) (f g : Round72.QueryCut) (s t : Round105.Selection)
  44:     (fi : (Round72.cuts H T [] [])[i]? = some f)
  45:     (gj : (Round72.cuts H T [] [])[j]? = some g)
  46:     (first : EarliestEligible (Round105.prefixOfCut f) s)
  47:     (second : EarliestEligible (Round105.prefixOfCut g) t)
  48:     (same : Round113.selectedAbsorb (Round105.prefixOfCut f) s =
  49:       Round113.selectedAbsorb (Round105.prefixOfCut g) t) : i = j := by
  50:   rcases lt_trichotomy i j with lt | eq | gt
  51:   · have order := cut_order H T i j f g fi gj lt
  52:     exact False.elim (later_excluded _ _ s t order.1 first.1 same ⟨f.answer,order.2⟩ second)
  53:   · exact eq
  54:   · have order := cut_order H T j i g f gj fi gt
  55:     exact False.elim (later_excluded _ _ t s order.1 second.1 same.symm ⟨g.answer,order.2⟩ first)
  56:
  57: #print axioms cut_order
  58: #print axioms at_most_one_per_chain
  59: end AspisRR.Round116
  60: end
```

## AspisRR116EarliestEligible.lean

```lean
   1: import AspisRR115OriginGate
   2:
   3: /-! The additional test uses only logged producers and strict-prefix inputs.
   4: No current answer, future oracle, or completed observation is an argument. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round116
   8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  12: attribute [local instance] Classical.propDecidable
  13:
  14: /-- State i is determined precisely when the absorb and all its advances
  15: through i have answers in the strict prefix. The witness contains only data. -/
  16: def Determined (log : List (Bytes × State)) (a : Bytes) (i : Nat) (v : State) : Prop :=
  17:   ∃ states : Nat → State, (a,states 0) ∈ log ∧
  18:     (∀ n, n < i → (Fixed.advanceInput (states n),states (n+1)) ∈ log) ∧ states i = v
  19:
  20: /-- Eligible' plus absence of every prefix-determined squeeze of the decoded
  21: chain. The existing selector and decoded block/kind/owner remain unchanged. -/
  22: def EarliestEligible (f : Round105.Prefix) (s : Round105.Selection) : Prop :=
  23:   Round110.Eligible' f s ∧
  24:   ∀ (i : Fin 8) (v : State),
  25:     Determined f.log (Round113.selectedAbsorb f s) i.val v →
  26:     ∀ answer, (Fixed.challengeInput v,answer) ∉ f.log
  27:
  28: /-- An actual stopped-prefix program computes the test. This does not evaluate
  29: the current query, any undetermined state, or the suffix. -/
  30: def checkProgram {O : Type} (j : Nat) (T : Trace SRun O) : Program Bytes State Bool :=
  31:   bind (Round105.prefixProgram j T [] []) (fun f => .done
  32:     (match f with
  33:     | none => false
  34:     | some p => match Round110.selector p with
  35:       | none => false
  36:       | some s => decide (EarliestEligible p s)))
  37:
  38: theorem prefix_checkable {O : Type} (H : Bytes → State) (T : Trace SRun O)
  39:     (j : Nat) :
  40:     (eval H (checkProgram j T)).2 =
  41:       match ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut with
  42:       | none => false
  43:       | some p => match Round110.selector p with
  44:         | none => false
  45:         | some s => decide (EarliestEligible p s) := by
  46:   simp only [checkProgram,eval_bind,eval]
  47:   rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
  48:     ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
  49:       Round105.prefixProgram_eval H T j [] []]
  50:
  51: /-- Prefix replay identifies any determined state; no all-eight freshness
  52: or collision exclusion is assumed by this elementary lemma. -/
  53: theorem determined_eq (H : Bytes → State) (log : List (Bytes × State))
  54:     (consistent : ∀ av ∈ log, av.2 = H av.1) (a : Bytes) (i : Nat) (v : State)
  55:     (known : Determined log a i v) : v = Round102.chainState H a i := by
  56:   obtain ⟨states,start,steps,eq⟩ := known
  57:   rw [← eq]
  58:   exact Round110.prefixChain_states H log consistent a states i start steps i (le_refl _)
  59:
  60: /-- In particular the selected current block is determined by the prefix. -/
  61: theorem current_determined (f : Round105.Prefix) (s : Round105.Selection)
  62:     (eligible : Round110.Eligible' f s) :
  63:     ∃ v, Determined f.log (Round113.selectedAbsorb f s) s.block.val v ∧
  64:       f.address = Fixed.challengeInput v := by
  65:   obtain ⟨x,k,states,frame,na,start,steps,address⟩ :=
  66:     Round113.selectedAbsorb_spec f s eligible
  67:   exact ⟨states s.block.val,⟨states,start,steps,rfl⟩,address⟩
  68:
  69: /-- All-eight absence at an earliest cut implies the new prefix test.
  70: The premise is the deterministic receipt supplied by round 103, transported
  71: to the selected chain by round 113; it is not an added game hypothesis. -/
  72: theorem of_all_absent (H : Bytes → State) (f : Round105.Prefix) (s : Round105.Selection)
  73:     (consistent : ∀ av ∈ f.log, av.2 = H av.1)
  74:     (eligible : Round110.Eligible' f s)
  75:     (absent : ∀ i : Fin 8, ∀ answer,
  76:       (Fixed.challengeInput (Round102.chainState H (Round113.selectedAbsorb f s) i.val),answer)
  77:         ∉ f.log) : EarliestEligible f s := by
  78:   refine ⟨eligible,?_⟩
  79:   intro i v known answer
  80:   rw [determined_eq H f.log consistent _ i.val v known]
  81:   exact absent i answer
  82:
  83: /-- Once any determined squeeze of this chain is logged, no later prefix
  84: with the same selected absorb can satisfy EarliestEligible. -/
  85: theorem later_excluded (f g : Round105.Prefix) (s t : Round105.Selection)
  86:     (sub : ∀ av ∈ f.log, av ∈ g.log)
  87:     (eligible : Round110.Eligible' f s)
  88:     (sameChain : Round113.selectedAbsorb f s = Round113.selectedAbsorb g t)
  89:     (queried : ∃ answer, (f.address,answer) ∈ g.log) :
  90:     ¬ EarliestEligible g t := by
  91:   intro later
  92:   obtain ⟨v,⟨states,start,steps,eq⟩,address⟩ := current_determined f s eligible
  93:   have known : Determined g.log (Round113.selectedAbsorb g t) s.block.val v :=
  94:     ⟨states,by rw [← sameChain]; exact sub _ start,
  95:       (fun n hn => sub _ (steps n hn)),eq⟩
  96:   obtain ⟨answer,hit⟩ := queried
  97:   rw [address] at hit
  98:   exact later.2 s.block v known answer hit
  99:
 100: #print axioms prefix_checkable
 101: #print axioms determined_eq
 102: #print axioms current_determined
 103: #print axioms of_all_absent
 104: #print axioms later_excluded
 105: end AspisRR.Round116
 106: end
```

## AspisRR116Inclusion.lean

```lean
   1: import AspisRR116Prediction
   2: import AspisRR115Inclusion
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round116
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
  11: open PVSim.Round23 PVSim.Round23.Provenance
  12: open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  13: attribute [local instance] Classical.propDecidable
  14:
  15: /-- The authorized strengthening, retaining the exact selector, origin gate,
  16: chronological index, inventory and full scanner event of round 115. -/
  17: def E_j (iv : State) (Q : Nat) (H : Bytes → State)
  18:     (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  19:   ∃ (f : Round72.QueryCut) (s : Round105.Selection),
  20:     (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
  21:     Round110.selector (Round105.prefixOfCut f) = some s ∧
  22:     EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate f.origin ∧
  23:     Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
  24:       (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
  25:       (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
  26:       ((run H T).1.drop j,())
  27:
  28: /-- Exact cache receipt, derived from consistency of the actual prefix. -/
  29: theorem prefixTable_cached (H : Bytes → State) (log : List (Bytes × State))
  30:     (consistent : ∀ av ∈ log, av.2 = H av.1) :
  31:     ∀ av ∈ log, Round113.prefixTable log av.1 = some av.2 := by
  32:   have preserve : ∀ xs : List (Bytes × State),
  33:       (∀ av ∈ xs, av.2 = H av.1) → ∀ t : Table Bytes State,
  34:       ∀ a, t a = some (H a) →
  35:       xs.foldl (fun t av => put t av.1 av.2) t a = some (H a) := by
  36:     intro xs
  37:     induction xs with
  38:     | nil => intro _ t a hit; exact hit
  39:     | cons av xs ih =>
  40:       intro con t a hit
  41:       apply ih (fun x hx => con x (List.mem_cons_of_mem _ hx))
  42:       by_cases eq : a = av.1
  43:       · rw [eq]
  44:         simp only [put,ite_true]
  45:         rw [con av List.mem_cons_self]
  46:       · simp only [put,if_neg eq,hit]
  47:   have member : ∀ xs : List (Bytes × State),
  48:       (∀ av ∈ xs, av.2 = H av.1) → ∀ t : Table Bytes State,
  49:       ∀ av ∈ xs, xs.foldl (fun t av => put t av.1 av.2) t av.1 = some av.2 := by
  50:     intro xs
  51:     induction xs with
  52:     | nil => intro _ t av mem; cases mem
  53:     | cons x xs ih =>
  54:       intro con t av mem
  55:       rcases List.mem_cons.mp mem with eq | old
  56:       · subst av
  57:         rw [List.foldl_cons,con x List.mem_cons_self]
  58:         apply preserve xs (fun av h => con av (List.mem_cons_of_mem _ h))
  59:         simp only [put,ite_true,con x List.mem_cons_self]
  60:       · exact ih (fun av h => con av (List.mem_cons_of_mem _ h)) (put t x.1 x.2) av old
  61:   exact member log consistent emptyTable
  62:
  63: /-- Public finite-chain replay helper; no kernel reduction of states. -/
  64: theorem receipt_states (H : Bytes → State) (log : List (Bytes × State))
  65:     (a : Bytes) (states blocks : Fin 8 → State)
  66:     (consistent : ∀ av ∈ log, av.2 = H av.1)
  67:     (receipt : Round102.ChainReceipt a states blocks (log,())) :
  68:     ∀ i, states i = Round102.chainState H a i.val := by
  69:   have step : ∀ n (h : n < 8), states ⟨n,h⟩ = Round102.chainState H a n := by
  70:     intro n
  71:     induction n with
  72:     | zero => intro h; exact consistent _ receipt.1
  73:     | succ n ih =>
  74:       intro h
  75:       have e := consistent _ (receipt.2.1 ⟨n,by omega⟩)
  76:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (Round102.chainState H a n))
  77:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (states ⟨n,by omega⟩)) at e
  78:       rw [e,ih (by omega)]
  79:   exact fun i => step i.val i.isLt
  80:
  81: /-- The unchanged full scanner event already certifies all-eight absence;
  82: it therefore supplies the new prefix test at the same selected cut. -/
  83: theorem E_double_prime_subset (iv : State) (Q : Nat) (H : Bytes → State)
  84:     (T : Trace SRun (Outcome × Bool)) (j : Nat)
  85:     (old : Round115.E''_j iv Q H T j) : E_j iv Q H T j := by
  86:   obtain ⟨f,s,atCut,len,selected,eligible,origin,event⟩ := old
  87:   obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  88:   have whole : (run H T).1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  89:   have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
  90:     rw [congrArg Prod.fst (run_projection H T)]
  91:     exact FS.eval_consistent H _
  92:   have cp : ∀ av ∈ f.beforeLog, av.2 = H av.1 := by
  93:     intro av mem
  94:     apply consistent av
  95:     rw [whole]
  96:     exact List.mem_append_left _ mem
  97:   have recombine : f.beforeLog ++ (run H T).1.drop j = (run H T).1 := by
  98:     rw [whole,← len,List.drop_left]
  99:   have fresh : ∀ i : Fin 8, ∀ answer,
 100:       (Fixed.challengeInput (Round102.chainState H
 101:         (Round113.selectedAbsorb (Round105.prefixOfCut f) s) i.val),answer) ∉ f.beforeLog := by
 102:     obtain ⟨states,blocks,receipt,absent,_,_,_⟩ := event
 103:     change Round102.ChainReceipt _ states blocks (f.beforeLog ++ (run H T).1.drop j,()) at receipt
 104:     rw [recombine] at receipt
 105:     have eq := receipt_states H _ _ states blocks consistent receipt
 106:     intro i answer hit
 107:     have cached := prefixTable_cached H f.beforeLog cp _ hit
 108:     have missing := absent i
 109:     rw [eq i] at missing
 110:     rw [cached] at missing
 111:     contradiction
 112:   exact ⟨f,s,atCut,len,selected,of_all_absent H _ s cp eligible fresh,origin,event⟩
 113:
 114: /-- Prefix-gate definition for the requested per-index product and count.
 115: There is no completed-observation gate hidden here. -/
 116: def Gate (f : Round105.Prefix) : Prop :=
 117:   ∃ s, Round110.selector f = some s ∧ EarliestEligible f s ∧ Round115.OriginGate f.origin
 118:
 119: /-- Accepted earliest inclusion, with precisely the existing operational premises. -/
 120: theorem accepted_E_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
 121:     (n c Q Q_H Q_S : Nat)
 122:     (sample : Nat → Fin n → Program Bytes State Public)
 123:     (runs : Public → History → Law SRun)
 124:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
 125:     (provider : ChronologicalProviderFixed n c code)
 126:     (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
 127:     (sourceBudget : Round71.SourceOpeningBudget code)
 128:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
 129:     (coins : HonestIdeal.Coins) :
 130:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
 131:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
 132:     let z := run H T
 133:     Round95.HonestRunsClassified code z.2.2.2 →
 134:     (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
 135:     RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
 136:     ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
 137:     ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
 138:     (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
 139:     ∃ j, E_j iv Q H T j := by
 140:   intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
 141:     hashBudget samplerTotal
 142:   obtain ⟨j,event⟩ := Round115.accepted_E_double_prime_inclusion H x0 iv n c Q Q_H Q_S
 143:     sample runs code provider law sourceBudget nc pc adv D coins honest budget accepted
 144:     noMissing noCollision noDuplicate noOutside noReuse hashBudget samplerTotal
 145:   exact ⟨j,E_double_prime_subset iv Q H T j event⟩
 146:
 147: #print axioms accepted_E_inclusion
 148: #print axioms prefixTable_cached
 149: #print axioms receipt_states
 150: #print axioms E_double_prime_subset
 151: end AspisRR.Round116
 152: end
```

## AspisRR116IndexedEvent.lean

```lean
   1: import AspisRR116IndexedScanner
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round116
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  10: attribute [local instance] Classical.propDecidable
  11:
  12: /-- Boolean observer of exactly the same selected cut and suffix event. -/
  13: def cutTest (iv : State) (Q : Nat) (f : Round72.QueryCut)
  14:     (suffix : List (Bytes × State)) : Bool :=
  15:   match Round110.selector (Round105.prefixOfCut f) with
  16:   | none => false
  17:   | some s => decide (EarliestEligible (Round105.prefixOfCut f) s ∧
  18:       Round115.OriginGate f.origin ∧
  19:       Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
  20:         (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
  21:         (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val))) (suffix,()))
  22:
  23: theorem scanAt_eval {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
  24:     (T : Trace SRun O) (j : Nat) (log : List (Bytes × State))
  25:     (calls : List (Invocation SRun)) :
  26:     (eval H (scanAt iv Q j T log (calls.map Round57.invocationData))).2 =
  27:       match (Round72.cuts H T log calls)[j]? with
  28:       | none => false
  29:       | some f => cutTest iv Q f ((run H T).1.drop j) := by
  30:   induction T generalizing j log calls with
  31:   | done o => simp only [scanAt,eval,Round72.cuts,List.getElem?_nil]
  32:   | visit x h call next ih =>
  33:     have eq := ih j log (calls ++ [⟨x,h,call,(run H next).1⟩])
  34:     rw [List.map_append] at eq
  35:     exact eq
  36:   | ask origin a next ih =>
  37:     cases j with
  38:     | succ j =>
  39:       simpa only [scanAt,eval,Round72.cuts,List.getElem?_cons_succ,run,List.drop_succ_cons]
  40:         using ih (H a) j (log ++ [(a,H a)]) calls
  41:     | zero =>
  42:       let f : Round72.QueryCut := ⟨origin,a,H a,log,calls⟩
  43:       change (eval H (scanAt iv Q 0 (.ask origin a next) log
  44:         (calls.map Round57.invocationData))).2 = cutTest iv Q f ((run H (.ask origin a next)).1)
  45:       cases selected : Round110.selector (Round105.prefixOfCut f) with
  46:       | none =>
  47:         simp only [scanAt,show Round110.selector ⟨origin,a,log,calls.map Round57.invocationData⟩ = none from selected,
  48:           eval,cutTest,selected]
  49:       | some s =>
  50:         simp only [scanAt,show Round110.selector ⟨origin,a,log,calls.map Round57.invocationData⟩ = some s from selected,
  51:           eval_bind,Round104.materialize_eval,eval,cutTest,selected]
  52:         rw [← prefixOpened_cut f s]
  53:         rfl
  54:
  55: /-- No event or game premise: the stopped observer recognizes E_j exactly,
  56: for every oracle and every chronological index, including absent indices. -/
  57: theorem scanAt_iff (H : Bytes → State) (iv : State) (Q : Nat)
  58:     (T : Trace SRun (Outcome × Bool)) (j : Nat) :
  59:     (eval H (scanAt iv Q j T [] [])).2 = true ↔ E_j iv Q H T j := by
  60:   rw [show (eval H (scanAt iv Q j T [] [])).2 =
  61:     (match (Round72.cuts H T [] [])[j]? with
  62:       | none => false
  63:       | some f => cutTest iv Q f ((run H T).1.drop j)) from scanAt_eval H iv Q T j [] []]
  64:   cases atCut : (Round72.cuts H T [] [])[j]? with
  65:   | none =>
  66:     simp only [Bool.false_eq_true,false_iff]
  67:     rintro ⟨f,s,hit,_⟩
  68:     rw [atCut] at hit
  69:     contradiction
  70:   | some f =>
  71:     have len : f.beforeLog.length = j := by
  72:       simpa only [List.length_nil,Nat.zero_add] using (Round73.indexed_cut H T [] [] j f atCut).1
  73:     unfold cutTest
  74:     cases chosen : Round110.selector (Round105.prefixOfCut f) with
  75:     | none =>
  76:       simp only [chosen,Bool.false_eq_true,false_iff]
  77:       rintro ⟨g,s,hit,_,selected,_⟩
  78:       have eq : g = f := Option.some.inj (hit.symm.trans atCut)
  79:       subst g
  80:       rw [chosen] at selected
  81:       contradiction
  82:     | some s =>
  83:       simp only [chosen]
  84:       rw [decide_eq_true_eq]
  85:       constructor
  86:       · rintro ⟨earliest,origin,event⟩
  87:         exact ⟨f,s,atCut,len,chosen,earliest,origin,event⟩
  88:       · rintro ⟨g,t,hit,_,selected,earliest,origin,event⟩
  89:         have eq : g = f := Option.some.inj (hit.symm.trans atCut)
  90:         subst g
  91:         have st : t = s := Option.some.inj (selected.symm.trans chosen)
  92:         subst t
  93:         exact ⟨earliest,origin,event⟩
  94:
  95: #print axioms scanAt_eval
  96: #print axioms scanAt_iff
  97: end AspisRR.Round116
  98: end
```

## AspisRR116IndexedScanner.lean

```lean
   1: import AspisRR116PrefixScanner
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round116
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisV8R19.OracleResampling
  10: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  11: attribute [local instance] Classical.propDecidable
  12:
  13: private theorem map_mass {O R : Type} (p : Program Bytes State O)
  14:     (t : Table Bytes State) (f : O → R) (g : R → ℚ) :
  15:     lazyMean (bind p (fun o => .done (f o))) t (fun r => g r.2) =
  16:       lazyMean p t (fun r => g (f r.2)) := by
  17:   induction p generalizing t with
  18:   | done o => rfl
  19:   | ask a next ih =>
  20:     simp only [AspisV8R19.OracleProgramOps.bind,lazyMean]
  21:     cases hit : t a with
  22:     | none => simp only [hit]; exact mean_congr (fun v => ih v _)
  23:     | some v => simp only [hit]; exact ih v _
  24:
  25: private theorem put_hit (t : Table Bytes State) (a : Bytes) (v : State)
  26:     (hit : t a = some v) : put t a v = t := by
  27:   funext b
  28:   by_cases eq : b = a <;> simp_all [put]
  29:
  30: private theorem append_table (log : List (Bytes × State)) (a : Bytes) (v : State) :
  31:     Round113.prefixTable (log ++ [(a,v)]) = put (Round113.prefixTable log) a v := by
  32:   simp only [Round113.prefixTable,List.foldl_append,List.foldl_cons,List.foldl_nil]
  33:
  34: private theorem new_cached (log : List (Bytes × State)) (t : Table Bytes State)
  35:     (cached : ∀ av ∈ log, t av.1 = some av.2) (a : Bytes) (v : State)
  36:     (compatible : t a = none ∨ t a = some v) :
  37:     ∀ av ∈ log ++ [(a,v)], put t a v av.1 = some av.2 := by
  38:   intro av mem
  39:   rcases List.mem_append.mp mem with old | new
  40:   · by_cases eq : av.1 = a
  41:     · have value : av.2 = v := by
  42:         have prior := cached av old
  43:         rw [eq] at prior
  44:         rcases compatible with absent | hit
  45:         · rw [absent] at prior; contradiction
  46:         · exact Option.some.inj (prior.symm.trans hit)
  47:       simp only [put,eq,ite_true,value]
  48:     · simp only [put,if_neg eq,cached av old]
  49:   · have eq := List.mem_singleton.mp new
  50:     subst av
  51:     simp only [put,ite_true]
  52:
  53: /-- The deterministic-index kernel bound keeps each actual prefix's mass
  54: and exact inventory cardinality. The induction is the same stopped-query
  55: recursion as Round104.trace_indexed_law; no conditional law is a premise. -/
  56: theorem indexed_scanner_bound {O : Type} (iv : State) (Q : Nat)
  57:     (T : Trace SRun O) (j : Nat)
  58:     (log : List (Bytes × State)) (past : Round96.Past)
  59:     (t : Table Bytes State) (table : t = Round113.prefixTable log)
  60:     (cached : ∀ av ∈ log, t av.1 = some av.2) :
  61:     lazyMean (scanAt iv Q j T log past) t (fun r => if r.2 then (1 : ℚ) else 0) ≤
  62:       lazyMean (weightAt j T log past) t (fun r => r.2) := by
  63:   induction T generalizing j log past t with
  64:   | done o =>
  65:     simp only [scanAt,weightAt,Round105.prefixProgram,AspisV8R19.OracleProgramOps.bind,lazyMean,Bool.false_eq_true,ite_false,le_refl]
  66:   | visit x h call next ih =>
  67:     exact ih j log (past ++ [(x,h,call)]) t table cached
  68:   | ask origin a next ih =>
  69:     cases j with
  70:     | zero =>
  71:       let f : Round105.Prefix := ⟨origin,a,log,past⟩
  72:       cases chosen : Round110.selector f with
  73:       | none =>
  74:         simp only [scanAt,show Round110.selector ⟨origin,a,log,past⟩ = none from chosen,
  75:           weightAt,Round105.prefixProgram,AspisV8R19.OracleProgramOps.bind,lazyMean,weight,chosen,
  76:           Bool.false_eq_true,ite_false,le_refl]
  77:       | some s =>
  78:         have eligible := Round110.selector_spec f s chosen
  79:         have bound := selected_prefix_kernel iv Q f s eligible t cached
  80:           (Round104.materialize (Trace.ask origin a next))
  81:         have scoreEq : lazyMean (Round104.materialize (Trace.ask origin a next)) t
  82:             (fun r => if EarliestEligible f s ∧ Round115.OriginGate origin ∧
  83:               Round102.ChainScannerEvent iv Q log t (Round113.selectedAbsorb f s)
  84:                 (Round102.RawScannerInside (prefixOpened f s)) (r.2.1,()) then (1 : ℚ) else 0) =
  85:             lazyMean (Round104.materialize (Trace.ask origin a next)) t
  86:             (fun r => if EarliestEligible f s ∧ Round115.OriginGate origin ∧
  87:               Round102.ChainScannerEvent iv Q log t (Round113.selectedAbsorb f s)
  88:                 (Round102.RawScannerInside (prefixOpened f s)) r then (1 : ℚ) else 0) := by
  89:           apply Round102.lazyMean_eval_congr
  90:           intro H
  91:           rw [Round104.materialize_eval]
  92:           rfl
  93:         simp only [scanAt,show Round110.selector ⟨origin,a,log,past⟩ = some s from chosen,
  94:           ]
  95:         let test : Round104.Observation O → Bool := fun z => decide
  96:           (EarliestEligible f s ∧ Round115.OriginGate origin ∧
  97:             Round102.ChainScannerEvent iv Q log (Round113.prefixTable log)
  98:               (Round113.selectedAbsorb f s) (Round102.RawScannerInside (prefixOpened f s)) (z.1,()))
  99:         rw [map_mass (Round104.materialize (Trace.ask origin a next)) t test
 100:           (fun b : Bool => if b then (1 : ℚ) else 0)]
 101:         simp only [test,decide_eq_true_eq]
 102:         rw [← table,scoreEq]
 103:         apply le_trans bound
 104:         change _ ≤ weight f
 105:         rw [weight,chosen]
 106:         by_cases gate : EarliestEligible f s ∧ Round115.OriginGate f.origin <;>
 107:           simp only [gate,true_and,ite_true,ite_false,one_mul,zero_mul,zero_div,le_refl]
 108:     | succ j =>
 109:       change lazyMean (.ask a (fun v => scanAt iv Q j (next v) (log ++ [(a,v)]) past)) t _ ≤
 110:         lazyMean (.ask a (fun v => weightAt j (next v) (log ++ [(a,v)]) past)) t _
 111:       simp only [lazyMean]
 112:       cases hit : t a with
 113:       | none =>
 114:         simp only [hit]
 115:         apply FS.mean_mono
 116:         intro v
 117:         apply ih v j (log ++ [(a,v)]) past (put t a v)
 118:         · rw [append_table,← table]
 119:         · exact new_cached log t cached a v (Or.inl hit)
 120:       | some v =>
 121:         simp only [hit]
 122:         apply ih v j (log ++ [(a,v)]) past t
 123:         · rw [append_table,← table,put_hit t a v hit]
 124:         · rw [← put_hit t a v hit]
 125:           exact new_cached log t cached a v (Or.inr hit)
 126:
 127: /-- Empty-cache specialization, at every chronological query index. -/
 128: theorem empty_indexed_scanner_bound {O : Type} (iv : State) (Q : Nat)
 129:     (T : Trace SRun O) (j : Nat) :
 130:     lazyMean (scanAt iv Q j T [] []) emptyTable (fun r => if r.2 then (1 : ℚ) else 0) ≤
 131:       lazyMean (weightAt j T [] []) emptyTable (fun r => r.2) :=
 132:   indexed_scanner_bound iv Q T j [] [] emptyTable rfl (fun _ h => by cases h)
 133:
 134: #print axioms indexed_scanner_bound
 135: #print axioms empty_indexed_scanner_bound
 136: end AspisRR.Round116
 137: end
```

## AspisRR116OperationalBound.lean

```lean
   1: import AspisRR116ProductBound
   2:
   3: set_option autoImplicit false
   4: noncomputable section
   5: namespace AspisRR.Round116
   6: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   7: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   8: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
   9: open AspisRR.Repaired AspisRR.VisitTrace
  10: open PVSim.Round23 PVSim.Round23.Provenance
  11: attribute [local instance] Classical.propDecidable
  12:
  13: /-- Instantiate the per-index bound on the existing operational experiment.
  14: The per-call envelope is derived from SourceOpeningBudget. The scalar K
  15: specialization retains its explicit selected-owner k ≤ K precondition;
  16: no count, final-slot test, or conditional independence is assumed. -/
  17: theorem operational_per_index_product {Seed : Type}
  18:     (sample : Nat → Seed → Program Bytes State Public)
  19:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
  20:     (sourceBudget : Round71.SourceOpeningBudget code)
  21:     (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
  22:     (iv : State) (Q K j : Nat) :
  23:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  24:       (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  25:     (∀ H f s, (Round72.cuts H T [] [])[j]? = some f →
  26:       Round110.selector (Round105.prefixOfCut f) = some s →
  27:       Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
  28:     lazyMean (Round104.materialize T) emptyTable
  29:       (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
  30:       lazyMean (Round105.prefixProgram j T [] []) emptyTable
  31:         (fun r => if ∃ f, r.2 = some f ∧ Gate f then (1 : ℚ) else 0) * Round44.coverage K := by
  32:   intro T ownerBound
  33:   exact per_index_product iv Q K T j
  34:     (fun H => Round71.operational_budgets H sample code sourceBudget nc pc adv D) ownerBound
  35:
  36: /-- Exact inventory-weighted form needs no uniform selected-owner bound.
  37: It applies to every trace, hence to the same operational experiment. -/
  38: theorem per_index_inventory_bound (iv : State) (Q : Nat)
  39:     (T : Trace SRun (Outcome × Bool)) (j : Nat) :
  40:     lazyMean (Round104.materialize T) emptyTable
  41:       (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
  42:       lazyMean (weightAt j T [] []) emptyTable (fun r => r.2) := by
  43:   rw [observed_event_mass]
  44:   exact empty_indexed_scanner_bound iv Q T j
  45:
  46: #print axioms operational_per_index_product
  47: #print axioms per_index_inventory_bound
  48: end AspisRR.Round116
  49: end
```

## AspisRR116Prediction.lean

```lean
   1: import AspisRR116EarliestEligible
   2:
   3: /-! An undetermined chain state used in an earlier squeeze predicts a fresh
   4: producer answer. This uses the existing parsed-target arm of Coll. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round116
   8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open Round102
  12: attribute [local instance] Classical.propDecidable
  13:
  14: private theorem prefix_target (s : State) (tail : Bytes) :
  15:     BinRawByteCollisionTargets.pred 4 (bytes s ++ tail) = some s := by
  16:   rw [BinRawByteCollisionTargets.pred_prefix]
  17:   apply BinRawByteCollisionTargets.prefix_of_take
  18:   simp [bytes_length]
  19:
  20: /-- A squeeze present in a prefix forces its full producing chain into that
  21: same prefix, off Coll. No producer-order invariant is added. -/
  22: theorem queried_determined (H : Bytes → State) (iv : State) (Q : Nat)
  23:     (log pre tail : List (Bytes × State)) (b : Bytes) (answer : State)
  24:     (whole : log = pre ++ (b,answer)::tail)
  25:     (consistent : ∀ av ∈ log, av.2 = H av.1)
  26:     (budget : firstReads emptyTable log ≤ Q)
  27:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
  28:     (a : Bytes) (i : Fin 8)
  29:     (start : (a,H a) ∈ log)
  30:     (steps : ∀ n, n < i.val →
  31:       (Fixed.advanceInput (chainState H a n),chainState H a (n+1)) ∈ log)
  32:     (queried : Read pre (Fixed.challengeInput (chainState H a i.val))) :
  33:     Determined pre a i.val (chainState H a i.val) := by
  34:   have read (av : Bytes × State) (mem : av ∈ log) : Read log av.1 :=
  35:     List.mem_map.mpr ⟨av,mem,rfl⟩
  36:   have descend : ∀ n, n ≤ i.val → ∀ frame,
  37:       Read log frame →
  38:       BinRawByteCollisionTargets.pred 4 frame = some (chainState H a n) →
  39:       firstIdx frame log < pre.length →
  40:       (a,H a) ∈ pre ∧ ∀ m, m < n →
  41:         (Fixed.advanceInput (chainState H a m),chainState H a (m+1)) ∈ pre := by
  42:     intro n
  43:     induction n with
  44:     | zero =>
  45:       intro hn frame frameRead target cutoff
  46:       have before := AllAddressCollisionTrace.parsed_target_after iv
  47:         BinRawByteCollisionTargets.pred H log Q consistent budget noColl
  48:         4 a frame (read _ start) frameRead target
  49:       have strict := before.2
  50:       exact ⟨Round98.pair_in_prefix H log pre tail b answer whole consistent a
  51:         (read _ start) (by omega),fun m hm => by omega⟩
  52:     | succ n ih =>
  53:       intro hn frame frameRead target cutoff
  54:       have hit := steps n (by omega)
  55:       have before := AllAddressCollisionTrace.parsed_target_after iv
  56:         BinRawByteCollisionTargets.pred H log Q consistent budget noColl
  57:         4 (Fixed.advanceInput (chainState H a n)) frame (read _ hit) frameRead target
  58:       have strict := before.2
  59:       have cutoff' : firstIdx (Fixed.advanceInput (chainState H a n)) log < pre.length := by omega
  60:       obtain ⟨base,prior⟩ := ih (by omega) _ (read _ hit)
  61:         (prefix_target _ _) cutoff'
  62:       refine ⟨base,?_⟩
  63:       intro m hm
  64:       by_cases eq : m = n
  65:       · subst m
  66:         exact Round98.pair_in_prefix H log pre tail b answer whole consistent _ (read _ hit) cutoff'
  67:       · exact prior m (by omega)
  68:   obtain ⟨av,mem,address⟩ := List.mem_map.mp queried
  69:   have memFull : av ∈ log := by rw [whole]; exact List.mem_append_left _ mem
  70:   have queryRead : Read log (Fixed.challengeInput (chainState H a i.val)) := by
  71:     rw [← address]
  72:     exact read _ memFull
  73:   obtain ⟨j,atQuery⟩ := List.mem_iff_getElem?.mp mem
  74:   have jBound := (List.getElem?_eq_some_iff.mp atQuery).1
  75:   have atFull : log[j]? = some av := by
  76:     rw [whole,List.getElem?_append_left jBound]
  77:     exact atQuery
  78:   have cutoff : firstIdx (Fixed.challengeInput (chainState H a i.val)) log < pre.length :=
  79:     lt_of_le_of_lt (Round95.firstIdx_le_at log _ av.2 j (by
  80:       simpa only [← address,Prod.mk.eta] using atFull)) jBound
  81:   obtain ⟨base,prior⟩ := descend i.val (le_refl _) _ queryRead (prefix_target _ _) cutoff
  82:   exact ⟨chainState H a,base,prior,rfl⟩
  83:
  84: /-- All eight actual squeeze inputs are absent before an EarliestEligible
  85: cut, including states not initially computable from the prefix. -/
  86: theorem all_eight_fresh (H : Bytes → State) (iv : State) (Q : Nat)
  87:     (log tail : List (Bytes × State)) (f : Round105.Prefix) (s : Round105.Selection)
  88:     (answer : State) (whole : log = f.log ++ (f.address,answer)::tail)
  89:     (consistent : ∀ av ∈ log, av.2 = H av.1)
  90:     (budget : firstReads emptyTable log ≤ Q)
  91:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
  92:     (earliest : EarliestEligible f s)
  93:     (receipt : ChainReceipt (Round113.selectedAbsorb f s)
  94:       (fun i => chainState H (Round113.selectedAbsorb f s) i.val)
  95:       (fun i => H (Fixed.challengeInput (chainState H (Round113.selectedAbsorb f s) i.val)))
  96:       (log,())) :
  97:     ∀ i : Fin 8, ∀ value,
  98:       (Fixed.challengeInput (chainState H (Round113.selectedAbsorb f s) i.val),value) ∉ f.log := by
  99:   intro i value hit
 100:   have determined := queried_determined H iv Q log f.log tail f.address answer whole
 101:     consistent budget noColl _ i receipt.1
 102:     (fun n hn => receipt.2.1 ⟨n,by omega⟩)
 103:     (List.mem_map.mpr ⟨_,hit,rfl⟩)
 104:   exact earliest.2 i _ determined value hit
 105:
 106: #print axioms queried_determined
 107: #print axioms all_eight_fresh
 108: end AspisRR.Round116
 109: end
```

## AspisRR116PrefixScanner.lean

```lean
   1: import AspisRR116Inclusion
   2: import AspisRR116CachedScanner
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round116
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  11: attribute [local instance] Classical.propDecidable
  12:
  13: /-- Actual prior inventory computed solely from completed-call data. -/
  14: def prefixOpened (f : Round105.Prefix) (s : Round105.Selection) : Finset (Fin 262144) :=
  15:   Round70.pullback s.kind.val
  16:     (((f.past.flatMap fun v => Round58.visibleLeaves v.1 v.2.1 v.2.2).filter
  17:       (fun l => l.instanceId = s.owner.2.1)).toFinset.image Leaf.position)
  18:
  19: theorem prefixOpened_cut (f : Round72.QueryCut) (s : Round105.Selection) :
  20:     prefixOpened (Round105.prefixOfCut f) s = Round73.opened f (s.owner.2.1,s.kind.val) := by
  21:   simp only [prefixOpened,Round105.prefixOfCut,Round73.opened,Round69.openedPositions,
  22:     List.take_length,List.flatMap_map,Round57.invocationData]
  23:
  24: /-- Every selected eligible prefix has a framed non-advance absorb already
  25: cached. No not-squeeze premise, source refinement, or independence is assumed. -/
  26: theorem selected_prefix_kernel {O : Type} (iv : State) (Q : Nat)
  27:     (f : Round105.Prefix) (s : Round105.Selection)
  28:     (eligible : Round110.Eligible' f s)
  29:     (t : Table Bytes State) (cached : ∀ av ∈ f.log, t av.1 = some av.2)
  30:     (p : Program Bytes State O) :
  31:     lazyMean p t (fun r => if EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
  32:       Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
  33:         (Round102.RawScannerInside (prefixOpened f s)) r then (1 : ℚ) else 0) ≤
  34:       (if EarliestEligible f s ∧ Round115.OriginGate f.origin then (1 : ℚ) else 0) *
  35:         ((prefixOpened f s).card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
  36:   by_cases gate : EarliestEligible f s ∧ Round115.OriginGate f.origin
  37:   · have same : ∀ r : View Bytes State O, (EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
  38:         Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
  39:           (Round102.RawScannerInside (prefixOpened f s)) r) ↔
  40:         Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
  41:           (Round102.RawScannerInside (prefixOpened f s)) r := by
  42:       intro r; exact ⟨fun h => h.2.2,fun h => ⟨gate.1,gate.2,h⟩⟩
  43:     simp only [same,if_pos gate,one_mul]
  44:     obtain ⟨x,k,states,frame,na,start,steps,address⟩ := Round113.selectedAbsorb_spec f s eligible
  45:     exact CachedScanner.cached_absorb_coverage iv Q x _ k frame na f.log t cached
  46:       ⟨states 0,cached _ start⟩ p (prefixOpened f s)
  47:   · have never : ∀ r : View Bytes State O, ¬ (EarliestEligible f s ∧ Round115.OriginGate f.origin ∧
  48:         Round102.ChainScannerEvent iv Q f.log t (Round113.selectedAbsorb f s)
  49:           (Round102.RawScannerInside (prefixOpened f s)) r) := fun r h => gate ⟨h.1,h.2.1⟩
  50:     simp only [if_neg gate,zero_mul,zero_div,if_neg (never _)]
  51:     exact le_of_eq (FS.lazyMean_const p t 0)
  52:
  53: /-- Exact stopped-index observer. At j it computes the prefix selection,
  54: then evaluates the unchanged full scanner event on the real suffix log. -/
  55: def scanAt {O : Type} (iv : State) (Q : Nat) : Nat → Trace SRun O →
  56:     List (Bytes × State) → Round96.Past → Program Bytes State Bool
  57:   | _, .done _, _, _ => .done false
  58:   | 0, T@(.ask origin a _), log, past =>
  59:       let f : Round105.Prefix := ⟨origin,a,log,past⟩
  60:       match Round110.selector f with
  61:       | none => .done false
  62:       | some s => bind (Round104.materialize T) (fun z => .done (decide
  63:           (EarliestEligible f s ∧ Round115.OriginGate origin ∧
  64:            Round102.ChainScannerEvent iv Q log (Round113.prefixTable log)
  65:              (Round113.selectedAbsorb f s) (Round102.RawScannerInside (prefixOpened f s))
  66:              (z.1,()))))
  67:   | j+1, .ask _ a next, log, past =>
  68:       .ask a (fun v => scanAt iv Q j (next v) (log ++ [(a,v)]) past)
  69:   | j, .visit x h call next, log, past =>
  70:       scanAt iv Q j next log (past ++ [(x,h,call)])
  71:
  72: /-- Prefix weight: the sharp inventory kernel is retained under the prefix
  73: mass, with no post-query conditioning and no independent-union hypothesis. -/
  74: def weight (f : Round105.Prefix) : ℚ :=
  75:   match Round110.selector f with
  76:   | none => 0
  77:   | some s => if EarliestEligible f s ∧ Round115.OriginGate f.origin then
  78:       ((prefixOpened f s).card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) else 0
  79:
  80: def weightAt {O : Type} (j : Nat) (T : Trace SRun O)
  81:     (log : List (Bytes × State)) (past : Round96.Past) : Program Bytes State ℚ :=
  82:   bind (Round105.prefixProgram j T log past)
  83:     (fun f => .done (match f with | none => 0 | some f => weight f))
  84:
  85: #print axioms prefixOpened_cut
  86: #print axioms selected_prefix_kernel
  87: end AspisRR.Round116
  88: end
```

## AspisRR116ProductBound.lean

```lean
   1: import AspisRR116IndexedEvent
   2: import OracleProgramLawExt
   3:
   4: set_option autoImplicit false
   5: noncomputable section
   6: namespace AspisRR.Round116
   7: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
   8: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  10: open AspisV8R19.OracleResampling
  11: open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
  12: attribute [local instance] Classical.propDecidable
  13:
  14: /-- Oracle agreement is needed only on the original trace's actual reads.
  15: The event observer introduces no extra oracle queries. -/
  16: theorem scanAt_agrees {O : Type} (H J : Bytes → State) (iv : State) (Q : Nat)
  17:     (T : Trace SRun O) (agree : ∀ av ∈ (run H T).1, J av.1 = av.2)
  18:     (j : Nat) (log : List (Bytes × State)) (past : Round96.Past) :
  19:     (eval J (scanAt iv Q j T log past)).2 = (eval H (scanAt iv Q j T log past)).2 := by
  20:   induction T generalizing j log past with
  21:   | done o => rfl
  22:   | visit x h call next ih => exact ih agree j log (past ++ [(x,h,call)])
  23:   | ask origin a next ih =>
  24:     have head : J a = H a := agree (a,H a) (List.mem_cons_self)
  25:     cases j with
  26:     | succ j =>
  27:       simpa only [scanAt,eval,head] using ih (H a)
  28:         (fun av mem => agree av (List.mem_cons_of_mem _ mem)) j (log ++ [(a,H a)]) past
  29:     | zero =>
  30:       have same := Round37.run_agrees (.ask origin a next) H J agree
  31:       simp only [scanAt]
  32:       cases chosen : Round110.selector ⟨origin,a,log,past⟩ with
  33:       | none => rfl
  34:       | some s => simp only [eval_bind,Round104.materialize_eval,eval,same]
  35:
  36: /-- Mass of the exact chronological event on the complete original
  37: observation, not just correctness of a new Boolean observer. -/
  38: theorem observed_event_mass (iv : State) (Q : Nat)
  39:     (T : Trace SRun (Outcome × Bool)) (j : Nat) :
  40:     lazyMean (Round104.materialize T) emptyTable
  41:       (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) =
  42:       lazyMean (scanAt iv Q j T [] []) emptyTable (fun r => if r.2 then (1 : ℚ) else 0) := by
  43:   apply OracleProgramLawExt.lazyMean_eq_of_eval
  44:   intro H
  45:   rw [Round104.materialize_eval]
  46:   have agree : ∀ av ∈ (run H T).1, Round56.oracle (run H T) av.1 = av.2 := by
  47:     intro av mem
  48:     have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
  49:       rw [congrArg Prod.fst (run_projection H T)]
  50:       exact FS.eval_consistent H _
  51:     exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
  52:       (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm
  53:   rw [← scanAt_iff (Round56.oracle (run H T)) iv Q T j,
  54:     scanAt_agrees H (Round56.oracle (run H T)) iv Q T agree j [] []]
  55:   by_cases hit : (eval H (scanAt iv Q j T [] [])).2 = true <;>
  56:     simp only [hit,ite_true,ite_false]
  57:
  58: /-- Round104's exact chronological disintegration for this same E_j score. -/
  59: def event_disintegration (iv : State) (Q : Nat)
  60:     (T : Trace SRun (Outcome × Bool)) (j : Nat) :=
  61:   Round104.trace_indexed_law j T emptyTable
  62:     (fun z => if E_j iv Q (Round56.oracle z) T j then (1 : ℚ) else 0)
  63:
  64: private theorem lazyMean_mul {O : Type} (p : Program Bytes State O)
  65:     (t : Table Bytes State) (score : View Bytes State O → ℚ) (c : ℚ) :
  66:     lazyMean p t (fun r => score r * c) = lazyMean p t score * c := by
  67:   induction p generalizing t score with
  68:   | done o => rfl
  69:   | ask a next ih =>
  70:     simp only [lazyMean]
  71:     cases hit : t a with
  72:     | some v => exact ih v t (fun r => score ((a,v)::r.1,r.2))
  73:     | none =>
  74:       simp only [ih]
  75:       unfold mean
  76:       rw [← Finset.sum_mul]
  77:       ring
  78:
  79: /-- Conditional per-index product bound. OpeningBudget is the existing
  80: source envelope; ownerBound is the explicit uniform selected-owner k ≤ K
  81: precondition of the fixed-envelope bound. Neither is an independence law,
  82: an event bound, or an at-most-one/count hypothesis. -/
  83: theorem per_index_product (iv : State) (Q K : Nat)
  84:     (T : Trace SRun (Outcome × Bool)) (j : Nat)
  85:     (openingBudget : ∀ H, ∀ v ∈ (run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
  86:     (ownerBound : ∀ H f s, (Round72.cuts H T [] [])[j]? = some f →
  87:       Round110.selector (Round105.prefixOfCut f) = some s →
  88:       Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) :
  89:     lazyMean (Round104.materialize T) emptyTable
  90:       (fun r => if E_j iv Q (Round56.oracle r.2) T j then (1 : ℚ) else 0) ≤
  91:       lazyMean (Round105.prefixProgram j T [] []) emptyTable
  92:         (fun r => if ∃ f, r.2 = some f ∧ Gate f then (1 : ℚ) else 0) * Round44.coverage K := by
  93:   rw [observed_event_mass]
  94:   apply le_trans (empty_indexed_scanner_bound iv Q T j)
  95:   rw [← lazyMean_mul]
  96:   apply OracleProgramLawExt.lazyMean_le_of_eval
  97:   intro H
  98:   simp only [weightAt,eval_bind,eval]
  99:   rw [show (eval H (Round105.prefixProgram j T [] [])).2 =
 100:       ((Round72.cuts H T [] [])[j]?).map Round105.prefixOfCut from
 101:         Round105.prefixProgram_eval H T j [] []]
 102:   cases atCut : (Round72.cuts H T [] [])[j]? with
 103:   | none => simp only [Option.map_none,reduceCtorEq,false_and,exists_false,ite_false,zero_mul,le_refl]
 104:   | some f =>
 105:     simp only [Option.map_some,Option.some.injEq]
 106:     have eg : (∃ g, Round105.prefixOfCut f = g ∧ Gate g) ↔ Gate (Round105.prefixOfCut f) := by
 107:       constructor
 108:       · rintro ⟨g,eq,h⟩; exact eq.symm ▸ h
 109:       · intro h; exact ⟨_,rfl,h⟩
 110:     rw [eg]
 111:     cases selected : Round110.selector (Round105.prefixOfCut f) with
 112:     | none =>
 113:       have noGate : ¬ Gate (Round105.prefixOfCut f) := by
 114:         rintro ⟨s,chosen,_⟩; rw [selected] at chosen; contradiction
 115:       simp only [weight,selected,if_neg noGate,zero_mul,le_refl]
 116:     | some s =>
 117:       have gateEq : Gate (Round105.prefixOfCut f) ↔
 118:           EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate (Round105.prefixOfCut f).origin := by
 119:         constructor
 120:         · rintro ⟨t,chosen,earliest,origin⟩
 121:           have eq : t = s := Option.some.inj (chosen.symm.trans selected)
 122:           subst t
 123:           exact ⟨earliest,origin⟩
 124:         · rintro ⟨earliest,origin⟩; exact ⟨s,selected,earliest,origin⟩
 125:       simp only [weight,selected,gateEq]
 126:       by_cases gate : EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate (Round105.prefixOfCut f).origin
 127:       · simp only [gate,true_and,ite_true,one_mul]
 128:         have cap := Round73.opened_cap H T j f atCut (openingBudget H) (s.owner.2.1,s.kind.val)
 129:         have bound := ownerBound H f s atCut selected
 130:         rw [prefixOpened_cut]
 131:         unfold Round44.coverage
 132:         apply div_le_div_of_nonneg_right _ (by positivity)
 133:         exact_mod_cast Nat.choose_le_choose 22 (le_trans cap (Nat.mul_le_mul_left 264 bound))
 134:       · simp only [gate,ite_false,zero_mul,le_refl]
 135:
 136: #print axioms scanAt_agrees
 137: #print axioms observed_event_mass
 138: #check event_disintegration
 139: #print axioms event_disintegration
 140: #print axioms per_index_product
 141: end AspisRR.Round116
 142: end
```
