# Round 133 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR133HiddenLabelQuery.lean

SHA256: f935134da660f2ced394d981f202d46d8853aac4ce4783291b30e19bf657ccba

```lean
   1: import AspisRR132PreimageWindow
   2:
   3: /-! Authorized conservative widening. The old Round131 definition is kept.
   4: Inventories remain indexed by the cut, with the same literal window test. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round133
   8: open FS FS2 AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisRR.Repaired
  12: open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace Round50
  13: open OraclePortCompactDraft OraclePortSelectedDraft
  14: attribute [local instance] Classical.propDecidable
  15:
  16: /-- Before: adversary or sampler. After: also verifier, never simulator. -/
  17: def QueryOrigin (origin : VisitTrace.Origin) : Prop :=
  18:   Round80.NonHonest origin ∨ origin = .verifier
  19:
  20: def HiddenLabelQuery (reads : List (VisitTrace.Origin × Bytes))
  21:     (honest shown : Nat → List State) : Prop :=
  22:   ∃ k origin input label, reads[k]? = some (origin,input) ∧
  23:     QueryOrigin origin ∧ label ∈ honest k ∧ label ∉ shown k ∧
  24:     Round56.SuppliedLabel input label
  25:
  26: theorem old_included (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State) :
  27:     Round131.HiddenLabelQuery reads honest shown → HiddenLabelQuery reads honest shown := by
  28:   rintro ⟨k,o,a,l,read,origin,owned,unseen,hit⟩
  29:   exact ⟨k,o,a,l,read,Or.inl origin,owned,unseen,hit⟩
  30:
  31: /-- Exact same-instance historical owning inventory at the pre-verifier cut.
  32: Symbolic enumeration only; there is no normalization over State. -/
  33: def honestFor (z : Round56.Observation) (id : CommitmentId) : List State :=
  34:   (Finset.univ.toList : List State).filter (fun label =>
  35:     ∃ v event t l, Round56.LeafRead z v event t l ∧ l.instanceId = id ∧ l.label = label)
  36:
  37: /-- Terminal queries happen after this inventory cut. All retain verifier origin. -/
  38: def terminalReads (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
  39:     List (VisitTrace.Origin × Bytes) := (Round64.terminal D z).1.map (fun av => (.verifier,av.1))
  40:
  41: /-- Old PreimageAt implies the widened chronological input event on its exact
  42: terminal trace, with the old same-instance KnownLabel visibility unchanged. -/
  43: theorem preimage_included (D : LiteralByteProtocol.Decoder)
  44:     (z : Round56.Observation) (p : Parsed) (q : Fin 22 → Fin 262144)
  45:     (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
  46:     (candidate : Round56.Candidate D z p q kind k v)
  47:     (preimage : Round64.PreimageAt D z p kind v id t) :
  48:     HiddenLabelQuery (terminalReads D z) (fun _ => honestFor z id)
  49:       (fun _ => Round132.shownFor z.2.2.2 id) := by
  50:   obtain ⟨event,l,input,value,read,hi,logged,window,unseen⟩ :=
  51:     Round132.preimage_terminal_window D z p q kind k v id t candidate preimage
  52:   have mem : (VisitTrace.Origin.verifier,input) ∈ terminalReads D z :=
  53:     List.mem_map.mpr ⟨(input,value),logged,rfl⟩
  54:   obtain ⟨i,hitAt⟩ := List.mem_iff_getElem?.mp mem
  55:   refine ⟨i,.verifier,input,l.label,hitAt,Or.inr rfl,?_,unseen,window⟩
  56:   simp only [honestFor,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
  57:   exact ⟨v,event,t,l,read,hi,rfl⟩
  58:
  59: /-- Whole old semantic preimage arm, retaining its instance witness. This
  60: is an inclusion, not a uniform-label law or a campaign-inventory attachment. -/
  61: theorem semantic_preimage_included (D : LiteralByteProtocol.Decoder)
  62:     (z : Round56.Observation)
  63:     (arm : Round56.Semantic D z (fun p _ kind v id t =>
  64:       Round64.PreimageAt D z p kind v id t)) :
  65:     ∃ id, HiddenLabelQuery (terminalReads D z) (fun _ => honestFor z id)
  66:       (fun _ => Round132.shownFor z.2.2.2 id) := by
  67:   obtain ⟨p,q,kind,k,v,id,t,candidate,_,preimage⟩ := arm
  68:   exact ⟨id,preimage_included D z p q kind k v id t candidate preimage⟩
  69:
  70: #print axioms old_included
  71: #print axioms preimage_included
  72: #print axioms semantic_preimage_included
  73: end AspisRR.Round133
```

## AspisRR133StoppedKernel.lean

SHA256: 58b876727f7b0dc96afdd9604679cb633529b9bcc405cf153379ca6bd37ce16a

```lean
   1: import AspisRR133WindowBudget
   2: import AspisRR132StoppedTransport
   3:
   4: /-! Widened generic stopped kernel and deterministic first-hit preservation.
   5: The actual full-cache history certificate is not constructed here. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round133
   9: open FS FS2 AspisV8PairedCommitment
  10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12: open AspisV8R19.OracleResampling
  13: attribute [local instance] Classical.propDecidable
  14:
  15: /-- Stop AFTER the triggering input, retaining its bad-event marker. This
  16: is a trace transformer, not a claim about its adaptive distribution. -/
  17: def stopAtFirst (reads : List (VisitTrace.Origin × Bytes))
  18:     (honest shown : Nat → List State) : List (VisitTrace.Origin × Bytes) :=
  19:   if h : HiddenLabelQuery reads honest shown then reads.take (Nat.find h + 1) else reads
  20:
  21: theorem first_hit_preserved (reads : List (VisitTrace.Origin × Bytes))
  22:     (honest shown : Nat → List State) :
  23:     HiddenLabelQuery (stopAtFirst reads honest shown) honest shown ↔
  24:       HiddenLabelQuery reads honest shown := by
  25:   unfold stopAtFirst
  26:   split
  27:   · rename_i h
  28:     constructor
  29:     · intro _; exact h
  30:     · intro _
  31:       obtain ⟨origin,input,label,hit,paid,owned,unseen,window⟩ := Nat.find_spec h
  32:       exact ⟨Nat.find h,origin,input,label,by
  33:         rw [List.getElem?_take_of_succ]; exact hit,paid,owned,unseen,window⟩
  34:   · exact Iff.rfl
  35:
  36: /-- Test all windows, with their exact coefficient. The reference program is
  37: label blind. The hypothesis is the syntactic stopped-cache certificate above,
  38: not an assumed probability bound or conditional-entropy assertion. Its
  39: construction for the complete honest game remains a separate obligation. -/
  40: theorem stopped_window_kernel (B windowCap : Nat)
  41:     (D : Bytes → Bytes → (State ≃ State) → Prop)
  42:     (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
  43:     (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
  44:     (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
  45:     (coverage : ∀ labels, Round132.StoppedCoverage D (p labels) q (t labels) u)
  46:     (budget : ∀ H, ∀ reads, (eval (complete u H) q).2 = some reads → W reads ≤ windowCap) :
  47:     mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
  48:       r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
  49:         QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)
  50:         then (1:ℚ) else 0))) ≤ (windowCap:ℚ)*B/(2:ℚ)^256 := by
  51:   let test := fun (labels : Fin B → State) (reads : List (VisitTrace.Origin × Bytes)) =>
  52:     if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
  53:       Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0
  54:   have step := FS.mean_mono (fun labels => Round132.stopped_coupling D (p labels) q
  55:     (t labels) u (coverage labels) (test labels) (fun _ => by dsimp [test]; split <;> norm_num))
  56:   apply le_trans step
  57:   change mean (fun labels => lazyMean q u (fun r => r.2.elim 0 (test labels))) ≤ _
  58:   rw [← lazyMean_mean q u (fun labels r => r.2.elim 0 (test labels))]
  59:   apply Round102.lazyMean_bound
  60:   intro H
  61:   cases out : (eval (complete u H) q).2 with
  62:   | none => simp only [out,Option.elim_none,mean_const]; positivity
  63:   | some reads =>
  64:       simp only [out,Option.elim_some]
  65:       apply le_trans (fixed_windows B reads)
  66:       apply div_le_div_of_nonneg_right _ (by positivity)
  67:       apply mul_le_mul_of_nonneg_right _ (by positivity)
  68:       exact_mod_cast budget H reads out
  69:
  70: /-- Conditional generic work-form bound. The coverage premise remains
  71: UNINSTANTIATED for the actual honest campaign; this is not its certificate. -/
  72: theorem stopped_compression_kernel (B C_H k : Nat)
  73:     (D : Bytes → Bytes → (State ≃ State) → Prop)
  74:     (p : (Fin B → State) → Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
  75:     (q : Program Bytes State (Option (List (VisitTrace.Origin × Bytes))))
  76:     (t : (Fin B → State) → Table Bytes State) (u : Table Bytes State)
  77:     (coverage : ∀ labels, Round132.StoppedCoverage D (p labels) q (t labels) u)
  78:     (paid : ∀ H reads, (eval (complete u H) q).2 = some reads → Round132.C_H reads ≤ C_H)
  79:     (verifier : ∀ H reads, (eval (complete u H) q).2 = some reads →
  80:       verifierCompressions reads ≤ k * C_V) :
  81:     mean (fun labels => lazyMean (p labels) (t labels) (fun r =>
  82:       r.2.elim 0 (fun reads => if ∃ i input origin, (origin,input) ∈ reads ∧
  83:         QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)
  84:         then (1:ℚ) else 0))) ≤
  85:       64 * ((C_H:ℚ) + k * C_V) * B / (2:ℚ)^256 := by
  86:   have h := stopped_window_kernel B (64 * (C_H + k * C_V)) D p q t u coverage
  87:     (fun H reads out => window_budget reads C_H k (paid H reads out) (verifier H reads out))
  88:   simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using h
  89:
  90: #print axioms first_hit_preserved
  91: #print axioms stopped_window_kernel
  92: #print axioms stopped_compression_kernel
  93: end AspisRR.Round133
```

## AspisRR133VerifierBudget.lean

SHA256: ac3a66e0784c3f6640d31b8a414ae5b4058378b28a86f63156e1149322c1e670

```lean
   1: import AspisRR133HiddenLabelQuery
   2:
   3: /-! Conservative all-input MODEL verifier compression bound. The transcript
   4: uses bounded Addr 131072; Merkle leaves have at most 514 bytes and parents
   5: 65. Issued reads, including cached reads and rejection prefixes, are charged.
   6: No emitted-code or client refinement is asserted. -/
   7: set_option autoImplicit false
   8: noncomputable section
   9: namespace AspisRR.Round133
  10: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1 AspisOneTx
  11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13: open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
  14: attribute [local instance] Classical.propDecidable
  15:
  16: /-- Conservative maximum address length, from SelectedTranscriptParams.L. -/
  17: def verifierMaxBytes : Nat := 131072
  18: /-- 2049 compression calls at that maximum length. -/
  19: def verifierMaxBlocks : Nat := Round132.compressionCalls verifierMaxBytes
  20: /-- A proved upper bound, rather than an exact cost of each verification. -/
  21: def C_V : Nat := 1111 * verifierMaxBlocks
  22:
  23: def ReadBound {O : Type} (H : Bytes → State) (p : Program Bytes State O) : Prop :=
  24:   ∀ av ∈ (eval H p).1, av.1.length ≤ verifierMaxBytes
  25:
  26: theorem bound_done {O : Type} (H : Bytes → State) (o : O) : ReadBound H (.done o) := by
  27:   simp [ReadBound,eval]
  28:
  29: theorem bound_bind {O R : Type} (H : Bytes → State) (p : Program Bytes State O)
  30:     (f : O → Program Bytes State R) (hp : ReadBound H p) (hf : ∀ o, ReadBound H (f o)) :
  31:     ReadBound H (bind p f) := by
  32:   intro av mem
  33:   rw [eval_bind] at mem
  34:   rcases List.mem_append.mp mem with h | h
  35:   · exact hp av h
  36:   · exact hf _ av h
  37:
  38: theorem bound_ask {O : Type} (H : Bytes → State) (a : Bytes)
  39:     (f : State → Program Bytes State O) (ha : a.length ≤ verifierMaxBytes)
  40:     (hf : ∀ v, ReadBound H (f v)) : ReadBound H (.ask a f) := by
  41:   intro av mem
  42:   rcases List.mem_cons.mp mem with rfl | h
  43:   · exact ha
  44:   · exact hf _ av h
  45:
  46: theorem addr_length {L : Nat} (a : Addr L) : a.toBytes.length ≤ L := by
  47:   exact (List.length_filterMap_le _ _).trans (by simp)
  48:
  49: theorem sampler_bound (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
  50:     (m : LiteralTranscript.Message) : ReadBound H (LiteralByteSampler.samp i P m).toProgram := by
  51:   intro av mem
  52:   rw [LiteralByteSampler.eval_eq] at mem
  53:   obtain ⟨a,_,same⟩ := List.mem_map.mp mem
  54:   subst av
  55:   exact addr_length a.1
  56:
  57: theorem rows_bound (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
  58:     (s : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
  59:     (n i : Nat) (P : LiteralTranscript.Prefix) :
  60:     ReadBound H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) s pf n i P) := by
  61:   induction n generalizing i P with
  62:   | zero => exact bound_done H P
  63:   | succ n ih =>
  64:     apply bound_bind
  65:     · exact sampler_bound H i P _
  66:     · intro c; exact ih (i+1) _
  67:
  68: theorem leaf_length (p : Parsed) (kind pos : Nat) :
  69:     (leaf p kind pos).length ≤ verifierMaxBytes := by
  70:   simp only [leaf,BinMerkle32Leaf.leafInput]
  71:   split <;> (try split) <;>
  72:     simp only [List.length_cons,List.length_append,List.length_take,slice,List.length_drop] <;>
  73:     unfold verifierMaxBytes <;> omega
  74:
  75: theorem leaves_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
  76:     (kind : Nat) (ps : List Nat) (live : Live) : ReadBound H (hashLeaves p q kind ps live) := by
  77:   induction ps generalizing live with
  78:   | nil => exact bound_done H _
  79:   | cons pos rest ih =>
  80:     apply bound_ask H _ _ (leaf_length p kind pos)
  81:     intro d
  82:     cases live with
  83:     | nil => exact ih _
  84:     | cons j tail =>
  85:       dsimp only
  86:       split
  87:       · split
  88:         · exact ih _
  89:         · exact bound_done H _
  90:       · exact ih _
  91:
  92: theorem level_bound (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
  93:     ReadBound H (runLevel fuel live nodes) := by
  94:   induction fuel generalizing live nodes with
  95:   | zero => exact bound_done H _
  96:   | succ fuel ih =>
  97:     cases live with
  98:     | nil => exact bound_done H _
  99:     | cons iv rest =>
 100:       cases rest with
 101:       | nil =>
 102:         simp only [runLevel,Bool.false_eq_true,ite_false]
 103:         split
 104:         · exact bound_done H _
 105:         · apply bound_ask
 106:           · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
 107:           · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
 108:       | cons j tail =>
 109:         simp only [runLevel]
 110:         split
 111:         · apply bound_ask
 112:           · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
 113:           · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
 114:         · split
 115:           · exact bound_done H _
 116:           · apply bound_ask
 117:             · rw [BinMerkle32Path.nodeInput_length]; unfold verifierMaxBytes; omega
 118:             · intro d; exact bound_bind H _ _ (ih _ _) (fun _ => bound_done H _)
 119:
 120: theorem levels_bound (H : Bytes → State) (n : Nat) (live : Live) (nodes : Bytes) :
 121:     ReadBound H (runLevels n live nodes) := by
 122:   induction n generalizing live nodes with
 123:   | zero => exact bound_done H _
 124:   | succ n ih =>
 125:     apply bound_bind H _ _ (level_bound H _ _ _)
 126:     intro o
 127:     cases o with
 128:     | none => exact bound_done H _
 129:     | some pair => exact ih pair.1 pair.2
 130:
 131: theorem inPlace_bound (H : Bytes → State) (n : Nat) (root : State) (live : Live) (nodes : Bytes) :
 132:     ReadBound H (verifyInPlaceB n root live nodes) := by
 133:   unfold verifyInPlaceB
 134:   split
 135:   · exact bound_bind H _ _ (levels_bound H _ _ _) (fun _ => bound_done H _)
 136:   · exact bound_done H _
 137:
 138: theorem tail_bound (H : Bytes → State) (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
 139:     ReadBound H (tailB n cap start p kind live) := by
 140:   simp only [tailB]
 141:   split
 142:   · split
 143:     · exact inPlace_bound H _ _ _ _
 144:     · exact bound_done H _
 145:   · exact bound_done H _
 146:
 147: theorem slot_bound (H : Bytes → State) (n cap start : Nat) (ps : List Nat)
 148:     (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
 149:     ReadBound H (slotB n cap start ps p q kind) := by
 150:   apply bound_bind H _ _ (leaves_bound H p q kind ps [])
 151:   intro o
 152:   cases o with
 153:   | none => exact bound_done H _
 154:   | some live => exact tail_bound H n cap start p kind live
 155:
 156: theorem short_bound (H : Bytes → State) (ps : List (Program Bytes State Bool))
 157:     (each : ∀ p ∈ ps, ReadBound H p) : ReadBound H (OraclePortShortCircuit.short ps) := by
 158:   induction ps with
 159:   | nil => exact bound_done H _
 160:   | cons p ps ih =>
 161:     apply bound_bind H _ _ (each p (by simp))
 162:     intro ok
 163:     cases ok with
 164:     | false => exact bound_done H _
 165:     | true => exact ih (fun p hp => each p (by simp [hp]))
 166:
 167: theorem merged_bound (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) :
 168:     ReadBound H (verifyMergedAll p q) := by
 169:   apply short_bound
 170:   intro prog mem
 171:   obtain ⟨kind,_,rfl⟩ := List.mem_map.mp mem
 172:   exact slot_bound H _ _ _ _ p q kind
 173:
 174: theorem decision_bound (H : Bytes → State) (s : Bytes)
 175:     (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage) :
 176:     ReadBound H (AspisR33.dV_aspisR33 s tr m) := by
 177:   unfold AspisR33.dV_aspisR33
 178:   split
 179:   · split
 180:     · exact bound_bind H _ _ (merged_bound H _ _) (fun _ => bound_done H _)
 181:     · exact bound_done H _
 182:   · exact bound_done H _
 183:
 184: theorem verifier_bound (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
 185:     (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
 186:     ReadBound H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf) := by
 187:   apply bound_bind
 188:   · exact rows_bound D _ s H pf 40 0 _
 189:   · intro P; exact decision_bound H s _ _
 190:
 191: /-- General list cost bound, independent of the verifier structure. -/
 192: theorem compression_sum_bound (reads : List (Bytes × State))
 193:     (lengths : ∀ av ∈ reads, av.1.length ≤ verifierMaxBytes) :
 194:     (reads.map (fun av => Round132.compressionCalls av.1.length)).sum ≤
 195:       reads.length * verifierMaxBlocks := by
 196:   induction reads with
 197:   | nil => simp
 198:   | cons av rest ih =>
 199:     have head := lengths av (by simp)
 200:     have blocks : Round132.compressionCalls av.1.length ≤ verifierMaxBlocks := by
 201:       simp only [verifierMaxBlocks,verifierMaxBytes,Round132.compressionCalls] at *
 202:       omega
 203:     have tail := ih (fun a ha => lengths a (by simp [ha]))
 204:     simp only [List.map_cons,List.sum_cons,List.length_cons]
 205:     nlinarith
 206:
 207: /-- All-input verifier bound; no new hypothesis about reads or input lengths. -/
 208: theorem verifier_compressions (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
 209:     (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
 210:     (((eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).1).map
 211:       (fun av => Round132.compressionCalls av.1.length)).sum ≤ C_V := by
 212:   apply (compression_sum_bound _ (verifier_bound D s H pub pf)).trans
 213:   exact Nat.mul_le_mul_right verifierMaxBlocks (AspisR33.verifier_issued D s H pub pf)
 214:
 215: theorem C_V_value : C_V = 2276439 := by norm_num [C_V,verifierMaxBlocks,verifierMaxBytes,Round132.compressionCalls]
 216:
 217: #print axioms addr_length
 218: #print axioms sampler_bound
 219: #print axioms rows_bound
 220: #print axioms leaf_length
 221: #print axioms leaves_bound
 222: #print axioms level_bound
 223: #print axioms levels_bound
 224: #print axioms inPlace_bound
 225: #print axioms tail_bound
 226: #print axioms slot_bound
 227: #print axioms short_bound
 228: #print axioms merged_bound
 229: #print axioms decision_bound
 230: #print axioms verifier_bound
 231: #print axioms compression_sum_bound
 232: #print axioms verifier_compressions
 233: #print axioms C_V_value
 234: end AspisRR.Round133
```

## AspisRR133WindowBudget.lean

SHA256: e6091dfd152acc082020e7658c283daef36d9f3fabedf4a7327d2e8b842bb253

```lean
   1: import AspisRR133VerifierBudget
   2:
   3: /-! Exact widened trace accounting. C_V is proved from the model verifier,
   4: not supplied as a premise. Campaign ledger attachment is stated explicitly. -/
   5: set_option autoImplicit false
   6: noncomputable section
   7: namespace AspisRR.Round133
   8: open FS FS2 AspisV8PairedCommitment AspisR1
   9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11: open AspisV8R19.OracleResampling
  12: attribute [local instance] Classical.propDecidable
  13:
  14: def W (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  15:   ((reads.filter (fun r => QueryOrigin r.1)).map (fun r => r.2.length - 31)).sum
  16:
  17: def verifierCompressions (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  18:   ((reads.filter (fun r => r.1 = .verifier)).map
  19:     (fun r => Round132.compressionCalls r.2.length)).sum
  20:
  21: theorem W_le_compressions (reads : List (VisitTrace.Origin × Bytes)) :
  22:     W reads ≤ 64 * (Round132.C_H reads + verifierCompressions reads) := by
  23:   induction reads with
  24:   | nil => simp [W,Round132.C_H,verifierCompressions]
  25:   | cons r reads ih =>
  26:     have h := Round132.windows_le_compressions r.2.length
  27:     cases r with | mk origin input =>
  28:       cases origin <;>
  29:         simp [W,Round132.C_H,verifierCompressions,QueryOrigin,Round80.NonHonest] at h ih ⊢ <;>
  30:         omega
  31:
  32: /-- Named work bounds, with C_H still counting adversary/sampler compressions. -/
  33: theorem window_budget (reads : List (VisitTrace.Origin × Bytes)) (C_H k : Nat)
  34:     (paid : Round132.C_H reads ≤ C_H)
  35:     (verifier : verifierCompressions reads ≤ k * C_V) :
  36:     W reads ≤ 64 * (C_H + k * C_V) := by
  37:   exact (W_le_compressions reads).trans (by omega)
  38:
  39: /-- Each member is an actual evaluated model-verifier log; no assumed
  40: compression bound on individual verification logs. Oracles may differ. -/
  41: theorem campaign_verifier_compressions (D : LiteralByteProtocol.Decoder)
  42:     (logs : List (List (Bytes × State))) (k : Nat) (count : logs.length ≤ k)
  43:     (issued : ∀ log ∈ logs, ∃ s H pub pf,
  44:       log = (eval H (AspisR33.Decision.verifier D s (AspisR33.dV_aspisR33 s) pub pf)).1) :
  45:     verifierCompressions (logs.flatten.map (fun av => (.verifier,av.1))) ≤ k * C_V := by
  46:   have total : (logs.map (fun log =>
  47:       (log.map (fun av => Round132.compressionCalls av.1.length)).sum)).sum ≤ logs.length * C_V := by
  48:     induction logs with
  49:     | nil => simp
  50:     | cons log logs ih =>
  51:       obtain ⟨s,H,pub,pf,rfl⟩ := issued log (by simp)
  52:       have head := verifier_compressions D s H pub pf
  53:       have tail := ih (by simp only [List.length_cons] at count; omega)
  54:         (fun log hl => issued log (by simp [hl]))
  55:       simp only [List.map_cons,List.sum_cons,List.length_cons]
  56:       nlinarith
  57:   have eq : verifierCompressions (logs.flatten.map (fun av => (.verifier,av.1))) =
  58:       (logs.map (fun log => (log.map (fun av => Round132.compressionCalls av.1.length)).sum)).sum := by
  59:     have filtered (log : List (Bytes × State)) :
  60:         ((log.map (fun av => (VisitTrace.Origin.verifier,av.1))).filter
  61:           (fun r => r.1 = .verifier)) = log.map (fun av => (.verifier,av.1)) := by
  62:       apply List.filter_eq_self.mpr
  63:       intro r hr
  64:       obtain ⟨av,_,rfl⟩ := List.mem_map.mp hr
  65:       simp
  66:     simp [verifierCompressions,List.map_flatten,List.sum_flatten,List.map_map,
  67:       Function.comp_def,filtered]
  68:   rw [eq]
  69:   exact total.trans (Nat.mul_le_mul_right C_V count)
  70:
  71: /-- The window enumerator retains every offset, overlap and repeated read. -/
  72: def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  73:   (reads.filter (fun r => QueryOrigin r.1)).flatMap (fun r => Round125.windows r.2)
  74:
  75: theorem queryWindows_length (reads : List (VisitTrace.Origin × Bytes)) :
  76:     (queryWindows reads).length = W reads := by
  77:   induction reads with
  78:   | nil => simp [queryWindows,W]
  79:   | cons r reads ih =>
  80:     by_cases origin : QueryOrigin r.1
  81:     · simp [queryWindows,W,origin,Round125.windows_length] at ih ⊢
  82:     · simpa [queryWindows,W,origin] using ih
  83:
  84: /-- Fixed-trace kernel. Honest/shown inventory restrictions can only reduce
  85: this event; adaptive attachment still requires stopped-history transport. -/
  86: theorem fixed_windows (B : Nat) (reads : List (VisitTrace.Origin × Bytes)) :
  87:     mean (fun labels : Fin B → State =>
  88:       if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
  89:         Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) ≤
  90:       (W reads : ℚ)*B/(2:ℚ)^256 := by
  91:   have equivalence (labels : Fin B → State) :
  92:       (∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
  93:         Round56.SuppliedLabel input (labels i)) ↔
  94:       (∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q) := by
  95:     constructor
  96:     · rintro ⟨i,input,origin,mem,nh,hit⟩
  97:       refine ⟨i,bytes (labels i),List.mem_flatMap.mpr
  98:         ⟨(origin,input),List.mem_filter.mpr ⟨mem,by simpa using nh⟩,
  99:           (Round125.supplied_iff input (labels i)).mp hit⟩,?_⟩
 100:       simp [Round123.seedSuffix,bytes_length]
 101:     · rintro ⟨i,q,mem,eq⟩
 102:       obtain ⟨⟨origin,input⟩,hr,hw⟩ := List.mem_flatMap.mp mem
 103:       obtain ⟨mem,nh⟩ := List.mem_filter.mp hr
 104:       have len := Round125.window_width input q hw
 105:       have suffix : Round123.seedSuffix q = q := by simp [Round123.seedSuffix,len]
 106:       rw [suffix] at eq
 107:       refine ⟨i,input,origin,mem,by simpa using nh,
 108:         (Round125.supplied_iff input (labels i)).mpr ?_⟩
 109:       rw [eq]; exact hw
 110:   have same : (fun labels : Fin B → State =>
 111:       if ∃ i input origin, (origin,input) ∈ reads ∧ QueryOrigin origin ∧
 112:         Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) =
 113:       (fun labels : Fin B → State =>
 114:       if ∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q
 115:         then (1:ℚ) else 0) := by
 116:     funext labels; simp only [equivalence]
 117:   rw [same]
 118:   simpa only [queryWindows_length] using Round123.campaign_seed_guess (a := B) (queryWindows reads)
 119:
 120: #print axioms bound_done
 121: #print axioms bound_bind
 122: #print axioms bound_ask
 123: #print axioms W_le_compressions
 124: #print axioms window_budget
 125: #print axioms campaign_verifier_compressions
 126: #print axioms queryWindows_length
 127: #print axioms fixed_windows
 128: end AspisRR.Round133
```
