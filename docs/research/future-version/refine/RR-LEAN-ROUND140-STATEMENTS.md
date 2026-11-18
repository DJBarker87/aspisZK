# Round 140 — complete source statements and definitions

Fresh-tape address-only STOP; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR140FreshTapeObstruction.lean

SHA256: 90d22d2ca04b7ab7d45c517e580923f1c9df7680e64ea25f2d03286293696d24

```lean
   1: import AspisRR139FreshTape
   2: import Mathlib.Algebra.BigOperators.Fin
   3:
   4: /-! Round 140 STOP: address-only use does not erase last-write cache effects.
   5: All non-shared asks renew. No actual-game probability is asserted. -/
   6: set_option autoImplicit false
   7: noncomputable section
   8: namespace AspisRR.Round140
   9: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  10: open AspisV8PairedCommitment AspisRR.Round139
  11: attribute [local instance] Classical.propDecidable
  12:
  13: abbrev A := Fin 4
  14: abbrev Pi := A × A × A
  15:
  16: def shared : Nat → Prop := fun _ => False
  17: def H : Nat → A := fun _ => 0
  18:
  19: /-- Five fixed asks: two earlier label answers, two salted-leaf reads,
  20: then a parent addressed by the two leaf answers. Publish the root and open
  21: leaf zero. The hidden label (position 1) occurs ONLY as address material. -/
  22: def honest : Program Nat A Pi :=
  23:   .ask 10 (fun label0 => .ask 11 (fun label1 =>
  24:     .ask label0.val (fun opened => .ask label1.val (fun leaf1 =>
  25:       .ask (20 + opened.val * 4 + leaf1.val)
  26:         (fun root => .done (label0,opened,root))))))
  27:
  28: def run (u : Nat → A) := fresh shared H u honest 0
  29:
  30: /-- Off the designated label position the tapes agree. -/
  31: def SameRest (u v : Nat → A) : Prop := ∀ j, j ≠ 1 → u j = v j
  32:
  33: /-- Structural address-only condition: the complete shape, publication,
  34: shared classification and all NONLABEL answers are unchanged. The label's
  35: own logged answer necessarily changes and is excluded explicitly.
  36: No suffix, bad event, cache projection, or probability occurs here. -/
  37: def AddressOnly (p : Program Nat A Pi) : Prop :=
  38:   ∀ u v : Nat → A, SameRest u v →
  39:     let r := fresh shared H u p 0
  40:     let s := fresh shared H v p 0
  41:     r.2 = s.2 ∧ r.1.length = s.1.length ∧
  42:       r.1.map (fun x => decide (shared x.1)) =
  43:         s.1.map (fun x => decide (shared x.1)) ∧
  44:       (r.1.map Prod.snd).eraseIdx 1 = (s.1.map Prod.snd).eraseIdx 1
  45:
  46: theorem run_formula (u : Nat → A) :
  47:     run u = ([(10,u 0),(11,u 1),((u 0).val,u 2),((u 1).val,u 3),
  48:       (20 + (u 2).val * 4 + (u 3).val,u 4)],(u 0,u 2,u 4)) := by
  49:   simp [run,honest,fresh,shared]
  50:
  51: theorem honest_address_only : AddressOnly honest := by
  52:   intro u v h
  53:   have h0 := h 0 (by omega)
  54:   have h2 := h 2 (by omega)
  55:   have h3 := h 3 (by omega)
  56:   have h4 := h 4 (by omega)
  57:   simp [honest,fresh,shared,h0,h2,h3,h4]
  58:   rfl
  59:
  60: /-- A public determined coordinate: the published opening claims label0.val.
  61: This is NOT assumed to equal the final cache value. -/
  62: def det (pi : Pi) (i : Nat) : Option A := if i = pi.1.val then some pi.2.1 else none
  63:
  64: def overlay (u : Nat → A) := freshCache shared (run u).1
  65: def erasedOracle (u : Nat → A) := removed det (run u).2 (overlay u) H
  66:
  67: /-- A single suffix read at a determined address, hence never Hit. -/
  68: def suffix (pi : Pi) : Program Nat A A := .ask pi.1.val (fun a => .done a)
  69:
  70: theorem cache_opened (u : Nat → A) :
  71:     overlay u (u 0).val = some (if (u 1).val = (u 0).val then u 3 else u 2) := by
  72:   have small := (u 0).isLt
  73:   have hp : (u 0).val ≠ 20 + (u 2).val * 4 + (u 3).val := by omega
  74:   by_cases h : (u 1).val = (u 0).val
  75:   · simp [overlay,freshCache,shared,run_formula,cache,put,h,hp]
  76:   · simp [overlay,freshCache,shared,run_formula,cache,put,h,Ne.symm h,hp]
  77:
  78: theorem removed_opened (u : Nat → A) :
  79:     erasedOracle u (u 0).val = if (u 1).val = (u 0).val then u 3 else u 2 := by
  80:   simp [erasedOracle,removed,det,complete,run_formula,cache_opened]
  81:
  82: theorem suffix_no_hit (u : Nat → A) :
  83:     ¬touched (Hidden shared det (run u).2 (overlay u))
  84:       (complete (overlay u) H) (suffix (run u).2) := by
  85:   simp [suffix,touched,Hidden,det]
  86:
  87: theorem suffix_answer (u : Nat → A) :
  88:     (eval (erasedOracle u) (suffix (run u).2)).2 =
  89:       if (u 1).val = (u 0).val then u 3 else u 2 := by
  90:   simp [suffix,eval,run_formula,removed_opened]
  91:
  92: /-- Fix the rest: public label=0, opening=0, overwrite=1, root=0; vary only the label. -/
  93: def tape (label : A) (j : Nat) : A :=
  94:   if j = 1 then label else if j = 3 then 1 else 0
  95:
  96: theorem tapes_same_rest (a b : A) : SameRest (tape a) (tape b) := by
  97:   intro j hj
  98:   simp [tape,hj]
  99:
 100: /-- The opened leaf is determined, and a distinct second salted leaf stays
 101: hidden on tape 1. Thus this is not an empty-hidden-set diagnostic. -/
 102: theorem hidden_leaf_example :
 103:     det (run (tape 1)).2 0 = some 0 ∧
 104:     Hidden shared det (run (tape 1)).2 (overlay (tape 1)) 1 := by
 105:   norm_num [det,run_formula,tape,Hidden,shared,overlay,freshCache,cache,put]
 106:
 107: /-- The obstruction is a collision between two renew-labelled salted leaves,
 108: not a cache-mode operation. The distinct-label tape has no Alias. -/
 109: theorem renew_alias_witness :
 110:     Alias shared (run (tape 0)).1 ∧ ¬Alias shared (run (tape 1)).1 := by
 111:   norm_num [Alias,shared,run_formula,tape]
 112:
 113: /-- Step (2)'s deterministic erasure/factorization is false for the structural
 114: address-only condition: same erased tape and baseline, different pre-Hit view. -/
 115: theorem no_blind_factorization :
 116:     ¬∃ view : (Nat → A) → A,
 117:       (∀ u v, SameRest u v → view u = view v) ∧
 118:       (∀ u, view u = (eval (erasedOracle u) (suffix (run u).2)).2) := by
 119:   rintro ⟨view,blind,agrees⟩
 120:   have eq := blind (tape 0) (tape 1) (tapes_same_rest 0 1)
 121:   rw [agrees,agrees,suffix_answer,suffix_answer] at eq
 122:   norm_num [tape] at eq
 123:
 124: /-- Positive mass of a non-Hit answer differing from the published opening,
 125: with fixed rest. The hidden coordinate is sampled ONCE. -/
 126: theorem erased_answer_mass :
 127:     mean (fun l : A => if (eval (erasedOracle (tape l)) (suffix (run (tape l)).2)).2 ≠
 128:       (run (tape l)).2.2.1 then (1:ℚ) else 0) = 1/4 := by
 129:   simp_rw [suffix_answer]
 130:   simp [run_formula,tape,mean]
 131:
 132: /-- Address-only structure does not force Hit to have zero mass. On the same
 133: real-shaped family, the fixed guess 1 hits the hidden second leaf with mass
 134: 1/4. This is NOT a bound theorem or an attachment of all window premises. -/
 135: theorem positive_hit_mass :
 136:     mean (fun l : A => if touched
 137:       (Hidden shared det (run (tape l)).2 (overlay (tape l)))
 138:       (complete (overlay (tape l)) H)
 139:       (.ask 1 (fun a => .done a)) then (1:ℚ) else 0) = 1/4 := by
 140:   norm_num [mean,Fin.sum_univ_succ,touched,Hidden,shared,det,overlay,
 141:     run_formula,tape,cache,put,freshCache,complete]
 142:   decide
 143:
 144: /-- Joint masses on the ACTUAL causal fresh law, all five answers uniform:
 145: public label0=0, hidden label1=0, and a changed non-Hit answer: 3/64;
 146: public label0=0, hidden label1=1, and that difference: 0. -/
 147: def leakScore (l : A) (r : View Nat A Pi) : ℚ :=
 148:   if r.2.1 = 0 ∧ r.1[1]?.map Prod.snd = some l ∧
 149:       removed det r.2 (freshCache shared r.1) H r.2.1.val ≠ r.2.2.1 then 1 else 0
 150:
 151: theorem causal_joint_masses :
 152:     freshMean shared H honest (leakScore 0) = 3/64 ∧
 153:     freshMean shared H honest (leakScore 1) = 0 := by
 154:   norm_num [freshMean,honest,shared,leakScore,removed,det,complete,
 155:     freshCache,cache,put,mean,Fin.sum_univ_succ]
 156:
 157: /-- With a uniform hidden label independent of the complete view, these
 158: joint masses would agree. The causal experiment does not have that law. -/
 159: theorem unequal_joint_masses :
 160:     freshMean shared H honest (leakScore 0) ≠
 161:       freshMean shared H honest (leakScore 1) := by
 162:   rw [causal_joint_masses.1,causal_joint_masses.2]
 163:   norm_num
 164:
 165: /-- Required diagnostic: publishing a label is not address-only. -/
 166: def publishesLabel : Program Nat A Pi :=
 167:   .ask 10 (fun _ => .ask 11 (fun l =>
 168:     .ask l.val (fun _ => .done (l,l,l))))
 169:
 170: theorem publishing_violates_structure : ¬AddressOnly publishesLabel := by
 171:   intro h
 172:   have out := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).1
 173:   norm_num [publishesLabel,fresh,shared,tape] at out
 174:
 175: /-- The publication violator's ACTUAL fresh Hit mass is 1: it publishes the
 176: label and the suffix asks the leaf address containing that label. -/
 177: def publishedHitScore (r : View Nat A Pi) : ℚ :=
 178:   if touched (Hidden shared (fun (_ : Pi) (_ : Nat) => none) r.2
 179:       (freshCache shared r.1))
 180:       (complete (freshCache shared r.1) H)
 181:       (.ask r.2.1.val (fun a => .done a)) then 1 else 0
 182:
 183: theorem published_hit_mass :
 184:     freshMean shared H publishesLabel publishedHitScore = 1 ∧
 185:     (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
 186:   norm_num [freshMean,publishesLabel,publishedHitScore,shared,touched,
 187:     Hidden,freshCache,cache,put,mean,Fin.sum_univ_succ]
 188:
 189: /-- Its label-naming mass is 1, exceeding W*B/(|A|-W)=1/3 at B=W=1.
 190: An independent fixed guess instead has mass 1/4. -/
 191: theorem published_label_masses :
 192:     mean (fun v : Fin 1 → A =>
 193:       if AspisGeneric.hits (fun _ => some (v 0)) v 1 = true then (1:ℚ) else 0) = 1 ∧
 194:     mean (fun v : Fin 1 → A =>
 195:       if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
 196:     (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
 197:   have all : ∀ v : Fin 1 → A,
 198:       AspisGeneric.hits (fun _ => some (v 0)) v 1 = true := by
 199:     intro v
 200:     simp [AspisGeneric.hits]
 201:   refine ⟨?_, ?_, ?_⟩
 202:   · simp only [all,ite_true,mean_const]
 203:   · rw [AspisGeneric.mean_vector_succ]
 204:     simp [mean]
 205:   · norm_num
 206:
 207: /-- Required control-flow diagnostic: a label decides whether a read occurs. -/
 208: def branchesOnLabel : Program Nat A Pi :=
 209:   .ask 10 (fun _ => .ask 11 (fun l =>
 210:     if l = 0 then .done (0,0,0) else .ask 12 (fun _ => .done (0,0,0))))
 211:
 212: theorem branching_violates_structure : ¬AddressOnly branchesOnLabel := by
 213:   intro h
 214:   have len := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).2.1
 215:   norm_num [branchesOnLabel,fresh,shared,tape] at len
 216:
 217: #print axioms run_formula
 218: #print axioms tapes_same_rest
 219: #print axioms suffix_answer
 220: #print axioms honest_address_only
 221: #print axioms cache_opened
 222: #print axioms removed_opened
 223: #print axioms suffix_no_hit
 224: #print axioms hidden_leaf_example
 225: #print axioms renew_alias_witness
 226: #print axioms no_blind_factorization
 227: #print axioms erased_answer_mass
 228: #print axioms positive_hit_mass
 229: #print axioms causal_joint_masses
 230: #print axioms unequal_joint_masses
 231: #print axioms publishing_violates_structure
 232: #print axioms published_label_masses
 233: #print axioms published_hit_mass
 234: #print axioms branching_violates_structure
 235: end AspisRR.Round140
```
