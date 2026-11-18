# Round 134 — complete source statements and definitions

All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR134StoppedExecution.lean

SHA256: 92e2157bee03fe74697c247ae02a0278a3a856469c3bb7cdcaf647c5afa0aa7b

```lean
   1: import AspisRR133StoppedKernel
   2: import AspisRR26OperationalVisits
   3:
   4: /-! Online stopping of the actual operational trace. This establishes its
   5: execution law, not the two-run history certificate or a label probability law.
   6: The cache-stop loss is retained explicitly. -/
   7: set_option autoImplicit false
   8: noncomputable section
   9: namespace AspisRR.Round134
  10: open FS FS2 AspisV8PairedCommitment
  11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13: open AspisV8R19.OracleResampling
  14: open AspisRR.VisitTrace
  15: attribute [local instance] Classical.propDecidable
  16:
  17: variable {Tape O R : Type}
  18: abbrev Read := VisitTrace.Origin × (Bytes × State)
  19:
  20: inductive Exit (O : Type) where
  21:   | finished (o : O)
  22:   | hidden
  23:   | cached
  24:   deriving DecidableEq
  25:
  26: def hiddenAt (honest shown : Nat → List State) (n : Nat)
  27:     (origin : VisitTrace.Origin) (input : Bytes) : Prop :=
  28:   Round133.QueryOrigin origin ∧ ∃ label, label ∈ honest n ∧
  29:     label ∉ shown n ∧ Round56.SuppliedLabel input label
  30:
  31: /-- Full-table cache test, including earlier private reads. No cache repair.
  32: Only simulator parent inputs trigger this second stop. -/
  33: def cachedParent (t : Table Bytes State) (origin : VisitTrace.Origin) (input : Bytes) : Prop :=
  34:   origin = .simulator ∧ (∃ a b, input = Fixed.nodeAddress a b) ∧ t input ≠ none
  35:
  36: def mapOutput {I A X Y : Type} (f : X → Y) : Program I A X → Program I A Y
  37:   | .done o => .done (f o)
  38:   | .ask i next => .ask i (fun a => mapOutput f (next a))
  39:
  40: theorem map_law {I A X Y : Type} [Fintype A] [DecidableEq I]
  41:     (f : X → Y) (p : Program I A X) (t : Table I A)
  42:     (score : View I A Y → ℚ) :
  43:     lazyMean (mapOutput f p) t score =
  44:       lazyMean p t (fun r => score (r.1,f r.2)) := by
  45:   induction p generalizing t score with
  46:   | done o => rfl
  47:   | ask i next ih =>
  48:       simp only [mapOutput,lazyMean]
  49:       cases h : t i with
  50:       | some a => simp only [h]; exact ih a t _
  51:       | none => simp only [h]; exact mean_congr (fun a => ih a (put t i a) _)
  52:
  53: theorem eval_map {I A X Y : Type} (H : I → A) (f : X → Y)
  54:     (p : Program I A X) :
  55:     eval H (mapOutput f p) = ((eval H p).1,f (eval H p).2) := by
  56:   induction p with
  57:   | done o => rfl
  58:   | ask i next ih => simp only [mapOutput,eval,ih]
  59:
  60: /-- Full execution, preserving the origin of EVERY issued read and all answers.
  61: Visits remain on the source tree; they issue no hash query. -/
  62: def collect : Trace Tape O → Program Bytes State (List Read × O)
  63:   | .done o => .done ([],o)
  64:   | .ask origin input next => .ask input (fun a =>
  65:       mapOutput (fun r => ((origin,input,a)::r.1,r.2)) (collect (next a)))
  66:   | .visit _ _ _ next => collect next
  67:
  68: /-- Attachment to the unchanged operational interpreter: exact ordinary log,
  69: exact origin-tagged answers, exact final outcome, including rejected calls. -/
  70: theorem collect_run (H : Bytes → State) (P : Trace Tape O) :
  71:     eval H (collect P) = ((VisitTrace.run H P).1,
  72:       (List.zipWith (fun origin av => (origin,av))
  73:         (VisitTrace.run H P).2.2.1 (VisitTrace.run H P).1,
  74:         (VisitTrace.run H P).2.1)) := by
  75:   induction P with
  76:   | done o => rfl
  77:   | visit x h call next ih => exact ih
  78:   | ask origin input next ih =>
  79:       simp only [collect,eval,eval_map,VisitTrace.run,ih,List.zipWith_cons_cons]
  80:
  81: /-- The triggering input is issued and retained, with its real cached/fresh
  82: answer. Hidden takes priority when both tests hold. No suffix is executed. -/
  83: def stopped (honest shown : Nat → List State) (t : Table Bytes State) (n : Nat) :
  84:     Trace Tape O → Program Bytes State (List Read × Exit O)
  85:   | .done o => .done ([],.finished o)
  86:   | .ask origin input next => .ask input fun a =>
  87:       if hiddenAt honest shown n origin input then .done ([(origin,input,a)],.hidden)
  88:       else if cachedParent t origin input then .done ([(origin,input,a)],.cached)
  89:       else mapOutput (fun r => ((origin,input,a)::r.1,r.2))
  90:         (stopped honest shown (put t input a) (n+1) (next a))
  91:   | .visit _ _ _ next => stopped honest shown t n next
  92:
  93: /-- Deterministic observation of the same full execution. -/
  94: def cut (honest shown : Nat → List State) (t : Table Bytes State) (n : Nat) :
  95:     List Read × O → List Read × Exit O
  96:   | ([],o) => ([],.finished o)
  97:   | ((origin,input,a)::tail,o) =>
  98:       if hiddenAt honest shown n origin input then ([(origin,input,a)],.hidden)
  99:       else if cachedParent t origin input then ([(origin,input,a)],.cached)
 100:       else let r := cut honest shown (put t input a) (n+1) (tail,o)
 101:         ((origin,input,a)::r.1,r.2)
 102:
 103: theorem constant_law {I A X : Type} [Fintype A] [Nonempty A] [DecidableEq I]
 104:     (p : Program I A X) (t : Table I A) (c : ℚ) :
 105:     lazyMean p t (fun _ => c) = c := by
 106:   induction p generalizing t with
 107:   | done o => rfl
 108:   | ask i next ih => cases h : t i <;> simp [lazyMean,h,ih,mean_const]
 109:
 110: /-- Exact stopping law under EVERY joint test of the retained tagged prefix
 111: and exit reason. It applies directly to VisitTrace.game / experiment. -/
 112: theorem stopping_law (honest shown : Nat → List State) (t : Table Bytes State)
 113:     (n : Nat) (P : Trace Tape O) (score : List Read × Exit O → ℚ) :
 114:     lazyMean (stopped honest shown t n P) t (fun r => score r.2) =
 115:       lazyMean (collect P) t (fun r => score (cut honest shown t n r.2)) := by
 116:   induction P generalizing t n score with
 117:   | done o => simp [stopped,collect,lazyMean,cut]
 118:   | visit x h call next ih => exact ih t n score
 119:   | ask origin input next ih =>
 120:       simp only [stopped,collect,lazyMean]
 121:       have step (a : State) :
 122:           lazyMean (if hiddenAt honest shown n origin input then
 123:               .done ([(origin,input,a)],Exit.hidden)
 124:             else if cachedParent t origin input then .done ([(origin,input,a)],Exit.cached)
 125:             else mapOutput (fun r => ((origin,input,a)::r.1,r.2))
 126:               (stopped honest shown (put t input a) (n+1) (next a))) (put t input a)
 127:             (fun r => score r.2) =
 128:           lazyMean (mapOutput (fun r => ((origin,input,a)::r.1,r.2)) (collect (next a))) (put t input a)
 129:             (fun r => score (cut honest shown t n r.2)) := by
 130:         rw [map_law]
 131:         by_cases hidden : hiddenAt honest shown n origin input
 132:         · simp only [if_pos hidden,lazyMean,cut]
 133:           exact (constant_law _ _ _).symm
 134:         · simp only [if_neg hidden]
 135:           by_cases cached : cachedParent t origin input
 136:           · simp only [if_pos cached,lazyMean,cut,if_neg hidden]
 137:             exact (constant_law _ _ _).symm
 138:           · simp only [if_neg cached]
 139:             rw [map_law]
 140:             simpa only [cut,if_neg hidden,if_neg cached] using
 141:               ih a (put t input a) (n+1)
 142:                 (fun r => score ((origin,input,a)::r.1,r.2))
 143:       cases hit : t input with
 144:       | some a =>
 145:           simp only [hit]
 146:           have same : put t input a = t := by
 147:             funext i; by_cases h : i = input
 148:             · subst i; simp [put,hit]
 149:             · simp [put,h]
 150:           have s := step a
 151:           -- next table is unchanged on a cache hit
 152:           simpa only [same] using s
 153:       | none => simp only [hit]; exact mean_congr (fun a => step a)
 154:
 155: /-- Recursive form of the chronological window event. Inventories are the
 156: same supplied cut-indexed inventories as Round133, not a new entropy premise. -/
 157: def hiddenEver (honest shown : Nat → List State) (n : Nat) : List Read → Prop
 158:   | [] => False
 159:   | (origin,input,_)::tail => hiddenAt honest shown n origin input ∨
 160:       hiddenEver honest shown (n+1) tail
 161:
 162: theorem hiddenEver_iff (honest shown : Nat → List State) (n : Nat) (reads : List Read) :
 163:     hiddenEver honest shown n reads ↔
 164:       Round133.HiddenLabelQuery (reads.map (fun r => (r.1,r.2.1)))
 165:         (fun i => honest (n+i)) (fun i => shown (n+i)) := by
 166:   induction reads generalizing n with
 167:   | nil => simp [hiddenEver,Round133.HiddenLabelQuery]
 168:   | cons r tail ih =>
 169:       rcases r with ⟨origin,input,a⟩
 170:       rw [hiddenEver,ih]
 171:       constructor
 172:       · rintro (⟨paid,label,owned,unseen,window⟩ | hit)
 173:         · exact ⟨0,origin,input,label,rfl,paid,by simpa using owned,
 174:             by simpa using unseen,window⟩
 175:         · obtain ⟨i,o,b,l,hitAt,paid,owned,unseen,window⟩ := hit
 176:           exact ⟨i+1,o,b,l,hitAt,paid,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using owned,
 177:             by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using unseen,window⟩
 178:       · rintro ⟨i,o,b,l,hitAt,paid,owned,unseen,window⟩
 179:         cases i with
 180:         | zero =>
 181:             have eq := Option.some.inj hitAt
 182:             have oe := congrArg Prod.fst eq
 183:             have be := congrArg Prod.snd eq
 184:             dsimp at oe be
 185:             subst o; subst b
 186:             exact Or.inl ⟨paid,l,by simpa using owned,by simpa using unseen,window⟩
 187:         | succ i =>
 188:             exact Or.inr ⟨i,o,b,l,hitAt,paid,
 189:               by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using owned,
 190:               by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using unseen,window⟩
 191:
 192: /-- A hidden hit in the full run is either retained or preceded by an explicit
 193: cache stop. Discarding the second disjunct would be an unproved loss. -/
 194: theorem cut_cover (honest shown : Nat → List State) (t : Table Bytes State)
 195:     (n : Nat) (reads : List Read) (o : O) :
 196:     hiddenEver honest shown n reads →
 197:       (cut honest shown t n (reads,o)).2 = .hidden ∨
 198:       (cut honest shown t n (reads,o)).2 = .cached := by
 199:   induction reads generalizing t n with
 200:   | nil => intro hit; exact False.elim hit
 201:   | cons r tail ih =>
 202:       rcases r with ⟨origin,input,a⟩
 203:       intro hit
 204:       by_cases hidden : hiddenAt honest shown n origin input
 205:       · exact Or.inl (by simp [cut,hidden])
 206:       · by_cases cached : cachedParent t origin input
 207:         · exact Or.inr (by simp [cut,hidden,cached])
 208:         · simpa only [cut,if_neg hidden,if_neg cached] using
 209:             ih (put t input a) (n+1) (hit.resolve_left hidden)
 210:
 211: theorem cut_hidden_sound (honest shown : Nat → List State) (t : Table Bytes State)
 212:     (n : Nat) (reads : List Read) (o : O) :
 213:     (cut honest shown t n (reads,o)).2 = .hidden → hiddenEver honest shown n reads := by
 214:   induction reads generalizing t n with
 215:   | nil => simp [cut]
 216:   | cons r tail ih =>
 217:       rcases r with ⟨origin,input,a⟩
 218:       by_cases hidden : hiddenAt honest shown n origin input
 219:       · intro _; exact Or.inl hidden
 220:       · by_cases cached : cachedParent t origin input
 221:         · simp [cut,hidden,cached]
 222:         · intro hit
 223:           exact Or.inr (ih (put t input a) (n+1)
 224:             (by simpa only [cut,if_neg hidden,if_neg cached] using hit))
 225:
 226: /-- Exact first-hit preservation when there was no earlier cache stop. This
 227: condition is an explicit limit of the statement, not a discharged game fact. -/
 228: theorem first_hit_unless_cached (honest shown : Nat → List State) (t : Table Bytes State)
 229:     (n : Nat) (reads : List Read) (o : O)
 230:     (survives : (cut honest shown t n (reads,o)).2 ≠ .cached) :
 231:     hiddenEver honest shown n reads ↔ (cut honest shown t n (reads,o)).2 = .hidden := by
 232:   exact ⟨fun hit => (cut_cover honest shown t n reads o hit).resolve_right survives,
 233:     cut_hidden_sound honest shown t n reads o⟩
 234:
 235: theorem output_mono {I A X : Type} [Fintype A] [DecidableEq I]
 236:     (p : Program I A X) (t : Table I A) (f g : X → ℚ)
 237:     (bound : ∀ x, f x ≤ g x) :
 238:     lazyMean p t (fun r => f r.2) ≤ lazyMean p t (fun r => g r.2) := by
 239:   induction p generalizing t with
 240:   | done o => exact bound o
 241:   | ask i next ih =>
 242:       cases h : t i with
 243:       | some a => simpa only [lazyMean,h] using ih a t
 244:       | none => simpa only [lazyMean,h] using mean_mono (fun a => ih a (put t i a))
 245:
 246: /-- Actual full-run window-hit mass is bounded by the stopped hidden OR cached
 247: marker mass. This is not the requested numerical bound: the cache loss still
 248: needs a routing certificate, and the cut inventories still need attachment. -/
 249: theorem stopped_event_cover (honest shown : Nat → List State) (t : Table Bytes State)
 250:     (n : Nat) (P : Trace Tape O) :
 251:     lazyMean (collect P) t
 252:       (fun r => if hiddenEver honest shown n r.2.1 then 1 else 0) ≤
 253:     lazyMean (stopped honest shown t n P) t
 254:       (fun r => if r.2.2 = .hidden ∨ r.2.2 = .cached then 1 else 0) := by
 255:   let score : List Read × Exit O → ℚ := fun r =>
 256:     if r.2 = .hidden ∨ r.2 = .cached then 1 else 0
 257:   change _ ≤ lazyMean (stopped honest shown t n P) t (fun r => score r.2)
 258:   rw [stopping_law honest shown t n P score]
 259:   apply output_mono (collect P) t
 260:     (fun r => if hiddenEver honest shown n r.1 then 1 else 0)
 261:     (fun r => score (cut honest shown t n r))
 262:   intro r
 263:   dsimp only [score]
 264:   by_cases hit : hiddenEver honest shown n r.1
 265:   · rw [if_pos hit,if_pos (cut_cover honest shown t n r.1 r.2 hit)]
 266:   · rw [if_neg hit]; split <;> norm_num
 267:
 268: #print axioms eval_map
 269: #print axioms collect_run
 270: #print axioms output_mono
 271: #print axioms stopped_event_cover
 272: #print axioms map_law
 273: #print axioms constant_law
 274: #print axioms stopping_law
 275: #print axioms hiddenEver_iff
 276: #print axioms cut_cover
 277: #print axioms cut_hidden_sound
 278: #print axioms first_hit_unless_cached
 279: end AspisRR.Round134
```
