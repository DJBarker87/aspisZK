# Round 28: exact source statements and successful compiler output

All claims below are MODEL/interpreter results. No source refinement or RR_honest endpoint is established.

## AspisRR28AdversaryBudget.lean

SHA256 `3bd8560bf47418e2d7f507c5c74cde73523d6652721c7e5bf878721a6aee7660`. Clean attempt `RR28-budget-2`. Full statements/proofs with file line numbers:

```lean
   1 import AspisRR27ClassifierResiduals
   2 
   3 /-! One structural adversary-work domain, with its runtime interpretation.
   4 HashLimit is sufficient for the actual adversary counter, but is not equivalent
   5 to a bound on a fixed experiment: unreachable reply branches still count in it.
   6 No sampler, simulator or verifier calls are counted as adversary work. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.OperationalOrigins
  10 open FS FS2 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisRR.Operational
  14 open AspisR1 OraclePortStoredExperimentC4
  15 variable {Seed : Type}
  16 attribute [local instance] Classical.propDecidable
  17 
  18 /-- HashLimit controls the actual counter for arbitrary sampling and entries,
  19 including every adaptive continuation and both relation-gate branches. -/
  20 theorem hashLimit_game_counter
  21     (sample : Nat → Seed → Program Bytes State (Public × Witness))
  22     (entry : Public → Witness → Seed → Program Bytes State Reply)
  23     (nc pc : Nat → Seed) (adv : Adversary) (N : Nat) (limit : HashLimit adv N)
  24     (H : Bytes → State) (j : Nat) (xs hs : List Public) (q : Nat) :
  25     (eval H (AspisRR.game sample entry nc pc adv j xs hs q)).2.hashCalls ≤ q + N := by
  26   induction adv generalizing N j xs hs q with
  27   | output f => simp only [AspisRR.game, eval]; omega
  28   | hash a k ih =>
  29       simp only [AspisRR.game, eval]
  30       have bound := ih (H a) (N-1) (limit.2 (H a)) j xs hs (q+1)
  31       have positive := limit.1
  32       omega
  33   | prove x w k ih =>
  34       simpa only [AspisRR.game, eval_bind] using
  35         ih (eval H (Prove entry (pc j) x w)).2 N
  36           (limit (eval H (Prove entry (pc j) x w)).2) (j+1) (x::xs) hs q
  37   | prove_h i k ih =>
  38       simpa only [AspisRR.game, eval_bind] using
  39         ih (eval H (Prove_h sample entry i (nc j) (pc j))).2.2 N
  40           (limit (eval H (Prove_h sample entry i (nc j) (pc j))).2.2)
  41           (j+1) ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::xs)
  42           ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::hs) q
  43 
  44 /-- Appending the actual oracle-valued verifier preserves the adversary-work
  45 counter exactly. No bound on the verifier's reads is needed. -/
  46 theorem experiment_counter (D : LiteralByteProtocol.Decoder) (d : Decision)
  47     (P : Program Bytes State Outcome) (H : Bytes → State) :
  48     (eval H (AspisRR.experiment D d P)).2.1.hashCalls = (eval H P).2.hashCalls := by
  49   simp only [AspisRR.experiment, eval_bind, eval]
  50 
  51 /-- A SINGLE HashLimit hypothesis supplies the per-adversary-query counter
  52 bound for the real experiment. This does not assert the converse. -/
  53 theorem hashLimit_real_counter
  54     (sample : Nat → Seed → Program Bytes State (Public × Witness))
  55     (entry : Public → Witness → Seed → Program Bytes State Reply)
  56     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat) (limit : HashLimit adv Q_H)
  57     (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
  58     (eval H (AspisRR.experiment D d (AspisRR.game sample entry nc pc adv 0 [] [] 0))).2.1.hashCalls ≤ Q_H := by
  59   rw [experiment_counter]
  60   simpa only [Nat.zero_add] using hashLimit_game_counter sample entry nc pc adv Q_H limit H 0 [] [] 0
  61 
  62 /-- The same domain also bounds the counter on the exact joint operational
  63 tree used for the paid and simulator-origin mass estimates. -/
  64 theorem hashLimit_visit_counter
  65     {Tape : Type}
  66     (sample : Nat → Seed → Program Bytes State Public)
  67     (code : Seed → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
  68     (nc pc : Nat → Seed) (adv : Adversary) (N : Nat) (limit : HashLimit adv N)
  69     (H : Bytes → State) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
  70     (eval H (AspisRR.VisitTrace.erase (AspisRR.VisitTrace.game sample code nc pc adv j xs hs q h))).2.hashCalls ≤ q + N := by
  71   rw [AspisRR.VisitTrace.erase_game]
  72   induction adv generalizing N j xs hs q h with
  73   | output f => simp only [witnessFreeGame, eval]; omega
  74   | hash a k ih =>
  75       simp only [witnessFreeGame, eval]
  76       have bound := ih (H a) (N-1) (limit.2 (H a)) j xs hs (q+1)
  77         ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  78       have positive := limit.1
  79       omega
  80   | prove x w k ih =>
  81       simp only [witnessFreeGame, eval_bind]
  82       apply ih
  83       exact limit _
  84   | prove_h i k ih =>
  85       simp only [witnessFreeGame, eval_bind]
  86       apply ih
  87       exact limit _
  88 
  89 /-- A fixed experiment need not reach every syntactic reply continuation.
  90 Thus replacing outcome Budget by HashLimit would change the adversary domain.
  91 This example makes no security or honest-sampler claim. -/
  92 theorem runtime_counter_not_hashLimit (x : Public) (w : Witness) (f : Input) :
  93     let A : Adversary := .prove_h 0 (fun reply => match reply with
  94       | none => .output f
  95       | some _ => .hash [] (fun _ => .output f))
  96     ¬ HashLimit A 0 ∧
  97       ∀ H : Bytes → State,
  98         (eval H (AspisRR.game (fun (_ : Nat) (_ : Unit) => .done (x,w))
  99           (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ()) A 0 [] [] 0)).2.hashCalls = 0 := by
 100   intro A
 101   constructor
 102   · intro limit
 103     have impossible := limit (some f)
 104     exact (Nat.lt_irrefl 0) impossible.1
 105   · intro H
 106     simp only [A, AspisRR.game, Prove_h, eval_bind, eval, Prove, ite_self]
 107 
 108 #check @hashLimit_game_counter
 109 #print axioms hashLimit_game_counter
 110 #check @experiment_counter
 111 #print axioms experiment_counter
 112 #check @hashLimit_real_counter
 113 #print axioms hashLimit_real_counter
 114 #check @hashLimit_visit_counter
 115 #print axioms hashLimit_visit_counter
 116 #check @runtime_counter_not_hashLimit
 117 #print axioms runtime_counter_not_hashLimit
 118 end AspisRR.OperationalOrigins
 119 end
```

Verbatim successful #check and #print axioms output:

```text
@hashLimit_game_counter : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness))
  (entry : Public → Witness → Seed → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (N : ℕ),
  HashLimit adv N →
    ∀ (H : Bytes → State) (j : ℕ) (xs hs : List Public) (q : ℕ),
      (eval H (AspisRR.game sample entry nc pc adv j xs hs q)).2.hashCalls ≤ q + N
'AspisRR.OperationalOrigins.hashLimit_game_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
experiment_counter : ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Program Bytes State Outcome)
  (H : Bytes → State), (eval H (AspisRR.experiment D d P)).2.1.hashCalls = (eval H P).2.hashCalls
'AspisRR.OperationalOrigins.experiment_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
@hashLimit_real_counter : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness))
  (entry : Public → Witness → Seed → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (Q_H : ℕ),
  HashLimit adv Q_H →
    ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State),
      (eval H (AspisRR.experiment D d (AspisRR.game sample entry nc pc adv 0 [] [] 0))).2.1.hashCalls ≤ Q_H
'AspisRR.OperationalOrigins.hashLimit_real_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
@hashLimit_visit_counter : ∀ {Seed Tape : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (Repaired.JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (N : ℕ),
  HashLimit adv N →
    ∀ (H : Bytes → State) (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History),
      (eval H (VisitTrace.erase (VisitTrace.game sample code nc pc adv j xs hs q h))).2.hashCalls ≤ q + N
'AspisRR.OperationalOrigins.hashLimit_visit_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
runtime_counter_not_hashLimit : ∀ (x : Public) (w : Witness) (f : Input),
  have A :=
    Adversary.prove_h 0 fun reply =>
      match reply with
      | none => Adversary.output f
      | some val => Adversary.hash [] fun x => Adversary.output f;
  ¬HashLimit A 0 ∧
    ∀ (H : Bytes → State),
      (eval H
              (AspisRR.game (fun x_1 x_2 => Program.done (x, w)) (fun x x_1 x_2 => Program.done none) (fun x => ())
                (fun x => ()) A 0 [] [] 0)).2.hashCalls =
        0
'AspisRR.OperationalOrigins.runtime_counter_not_hashLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR28MemoPaidMass.lean

SHA256 `2d69a490dbc288b65d36c7a0985d803787c1bd3a183779b1c6938a0238028f9f`. Clean attempt `RR28-memo-3`. Full statements/proofs with file line numbers:

```lean
   1 import AspisRR28AdversaryBudget
   2 
   3 /-! Paid-start mass from a budget on actual memoized executions. Unreachable
   4 reply/answer branches do not need a structural HashLimit. Cached reads use
   5 only their stored answer; the shared table is never reset. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.MarkedMass
   9 open FS FS2 R0C.V3 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
  13 open AspisV8R19.CausalFirstHitUnionBound
  14 variable {X M C I A Y O : Type} [DecidableEq I]
  15 attribute [local instance] Classical.propDecidable
  16 
  17 /-- Runtime count of precisely the predictably paid query constructors.
  18 Repeated paid queries still count as adversary work. -/
  19 def work (H : I → A) : Marked I A O → Nat
  20   | .done _ => 0
  21   | .ask paid i next => (if paid then 1 else 0) + work H (next (H i))
  22 
  23 /-- Internal induction budget: a cached address has only its actual branch. -/
  24 def MemoBudget (epsilon : ℚ) : Marked I A O → Table I A → ℚ → Prop
  25   | .done _, _, W => 0 ≤ W
  26   | .ask paid i next, t, W => match t i with
  27     | some a => MemoBudget epsilon (next a) t (W - if paid then epsilon else 0)
  28     | none => ∀ a, MemoBudget epsilon (next a) (put t i a) (W - if paid then epsilon else 0)
  29 
  30 /-- Derived from traces of completed tables, rather than a second adversary
  31 budget assumption. This invariant is not a new exported simulator guard. -/
  32 theorem memoBudget_of_work [Nonempty A] (epsilon : ℚ) (p : Marked I A O) :
  33     ∀ t W, (∀ H : I → A, (work (complete t H) p : ℚ) * epsilon ≤ W) →
  34       MemoBudget epsilon p t W := by
  35   induction p with
  36   | done o =>
  37       intro t W bound
  38       obtain ⟨a⟩ := (inferInstance : Nonempty A)
  39       simpa only [MemoBudget, work, Nat.cast_zero, zero_mul] using bound (fun _ => a)
  40   | ask paid i next ih =>
  41       intro t W bound
  42       cases ht : t i with
  43       | some a =>
  44           simp only [MemoBudget, ht]
  45           apply ih a t
  46           intro H
  47           have b := bound H
  48           simp only [work, complete_cached t H i a ht] at b
  49           cases paid <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
  50             Nat.cast_add, Nat.cast_one,
  51             zero_add, sub_zero, add_mul, one_mul] <;> linarith
  52       | none =>
  53           simp only [MemoBudget, ht]
  54           intro a
  55           apply ih a (put t i a)
  56           intro H
  57           have b := bound (Function.update H i a)
  58           simp only [work, complete_missing t (Function.update H i a) i ht,
  59             Function.update_self] at b
  60           rw [complete_resample t H i a ht] at b
  61           cases paid <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
  62             Nat.cast_add, Nat.cast_one,
  63             zero_add, sub_zero, add_mul, one_mul] <;> linarith
  64 
  65 attribute [local irreducible] Start Hit bfollow
  66 
  67 private theorem memo_start_mass [Inhabited A] [Fintype A] [Nonempty A]
  68     (dec : Dec X M C I A Y)
  69     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
  70     (nonneg : 0 ≤ epsilon)
  71     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
  72       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
  73     (i : I) (next : A → Program I A O) (t : Table I A) (fresh : t i = none) :
  74     mean (fun a => lazyMean (next a) (put t i a)
  75       (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon := by
  76   by_cases absent : dec i t = none
  77   · simpa [Start, absent, lazyMean_const, mean_const, indicator_false] using nonneg
  78   · obtain ⟨⟨own,pend,g⟩,decoded⟩ := Option.ne_none_iff_exists'.mp absent
  79     have equiv : ∀ log, Start dec bad t i log ↔
  80         ∃ out, bfollow g log own pend t = some out ∧ bad out.1 out.2.1 t out.2.2 := by
  81       intro log
  82       unfold Start
  83       constructor
  84       · rintro ⟨_,own',pend',g',P,m,c,hd,hf,hb⟩
  85         rw [decoded] at hd
  86         cases hd
  87         exact ⟨(P,m,c),hf,hb⟩
  88       · rintro ⟨⟨P,m,c⟩,hf,hb⟩
  89         exact ⟨fresh,own,pend,g,P,m,c,decoded,hf,hb⟩
  90     have bound := chainB g (fun out => bad out.1 out.2.1 t out.2.2)
  91       (.ask i next) t own pend
  92     simp only [lazyMean, fresh] at bound
  93     calc
  94       _ = mean (fun a => lazyMean (next a) (put t i a)
  95           (fun r => indicator (∃ out, bfollow g ((i,a)::r.1) own pend t = some out ∧
  96             bad out.1 out.2.1 t out.2.2))) :=
  97         mean_congr (fun a => lazyMean_congr _ _ (fun r => indicator_iff (equiv _)))
  98       _ ≤ _ := bound
  99       _ ≤ epsilon := hbad i t own pend g decoded
 100 
 101 private theorem memo_mean_add_constant [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ) :
 102     mean (fun a => f a + c) = mean f + c := by
 103   rw [mean_add, mean_const]
 104 
 105 attribute [local irreducible] erase lazyMean mean indicator
 106 
 107 private theorem memo_paid_step [Inhabited A] [Fintype A] [Nonempty A]
 108     (dec : Dec X M C I A Y)
 109     (bad : Prefix X M C → M → Table I A → C → Prop)
 110     (epsilon W : ℚ) (i : I) (next : A → Marked I A O) (t : Table I A)
 111     (head : mean (fun a => lazyMean (erase (next a)) (put t i a)
 112       (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon)
 113     (tail : ∀ a, lazyMean (erase (next a)) (put t i a)
 114       (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon) :
 115     mean (fun a => lazyMean (erase (next a)) (put t i a)
 116       (fun r => indicator (Hit dec bad (.ask true i next) t ((i,a)::r.1)))) ≤ W := by
 117   calc
 118     _ ≤ mean (fun a => lazyMean (erase (next a)) (put t i a)
 119         (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon)) := by
 120       apply mean_mono
 121       intro a
 122       calc
 123         _ ≤ lazyMean (erase (next a)) (put t i a)
 124             (fun r => indicator (Start dec bad t i ((i,a)::r.1)) +
 125               indicator (Hit dec bad (next a) (put t i a) r.1)) := by
 126           apply lazyMean_mono
 127           intro r
 128           simpa only [Hit, true_and] using indicator_or_le
 129             (Start dec bad t i ((i,a)::r.1)) (Hit dec bad (next a) (put t i a) r.1)
 130         _ = lazyMean (erase (next a)) (put t i a)
 131             (fun r => indicator (Start dec bad t i ((i,a)::r.1))) +
 132             lazyMean (erase (next a)) (put t i a)
 133               (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) :=
 134           lazyMean_add _ _ _ _
 135         _ ≤ lazyMean (erase (next a)) (put t i a)
 136             (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon) :=
 137           add_le_add (le_refl (lazyMean (erase (next a)) (put t i a)
 138             (fun r => indicator (Start dec bad t i ((i,a)::r.1))))) (tail a)
 139     _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
 140         (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) + (W-epsilon) :=
 141       memo_mean_add_constant (fun a => lazyMean (erase (next a)) (put t i a)
 142         (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) (W-epsilon)
 143     _ ≤ epsilon + (W-epsilon) := add_le_add head (le_refl (W-epsilon))
 144     _ = W := by ring
 145 
 146 
 147 theorem memo_paid_hit_mass [Inhabited A] [Fintype A] [Nonempty A]
 148     (dec : Dec X M C I A Y)
 149     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
 150     (nonneg : 0 ≤ epsilon)
 151     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
 152       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
 153     (q : Marked I A O) (t : Table I A) (W : ℚ) (budget : MemoBudget epsilon q t W) :
 154     lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ W := by
 155   induction q generalizing t W with
 156   | done o => simpa [erase, lazyMean, Hit, indicator, MemoBudget] using budget
 157   | ask paid i next ih =>
 158     cases ht : t i with
 159     | some a =>
 160       simp only [MemoBudget, ht] at budget
 161       have tail := ih a t (W - if paid then epsilon else 0) budget
 162       have bound : W - (if paid then epsilon else 0) ≤ W := by
 163         cases paid <;> simp_all
 164       apply le_trans _ (tail.trans bound)
 165       apply le_of_eq
 166       simp only [erase, lazyMean, ht]
 167       apply lazyMean_congr
 168       intro r
 169       simp only [Hit, Start, ht, reduceCtorEq, false_and, and_false, false_or,
 170         put_self t i a ht]
 171     | none =>
 172       simp only [MemoBudget, ht] at budget
 173       cases paid with
 174       | false =>
 175         simp only [erase, lazyMean, ht]
 176         calc
 177           _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
 178               (fun r => indicator (Hit dec bad (next a) (put t i a) r.1))) := by
 179             apply mean_congr
 180             intro a
 181             apply lazyMean_congr
 182             intro r
 183             simp [Hit]
 184           _ ≤ mean (fun _ : A => W) := mean_mono (fun a =>
 185             ih a (put t i a) W (by simpa using budget a))
 186           _ = W := mean_const _
 187       | true =>
 188         have head := memo_start_mass dec bad epsilon nonneg hbad i (fun a => erase (next a)) t ht
 189         have tail : ∀ a, lazyMean (erase (next a)) (put t i a)
 190             (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon :=
 191           fun a => ih a (put t i a) (W-epsilon) (by simpa using budget a)
 192         simp only [erase, lazyMean, ht]
 193         exact memo_paid_step dec bad epsilon W i next t head tail
 194 
 195 
 196 /-- A single semantic work cap suffices. There is no HashLimit premise. -/
 197 theorem paid_hit_mass_of_work [Inhabited A] [Fintype A] [Nonempty A]
 198     (dec : Dec X M C I A Y)
 199     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
 200     (nonneg : 0 ≤ epsilon)
 201     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
 202       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
 203     (q : Marked I A O) (t : Table I A) (Q_H : Nat)
 204     (hq : ∀ H : I → A, work (complete t H) q ≤ Q_H) :
 205     lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ (Q_H : ℚ)*epsilon := by
 206   apply memo_paid_hit_mass dec bad epsilon nonneg hbad
 207   apply memoBudget_of_work
 208   intro H
 209   exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq H) nonneg
 210 
 211 #check @memoBudget_of_work
 212 #print axioms memoBudget_of_work
 213 #check @memo_paid_hit_mass
 214 #print axioms memo_paid_hit_mass
 215 #check @paid_hit_mass_of_work
 216 #print axioms paid_hit_mass_of_work
 217 end AspisRR.MarkedMass
 218 end
```

Verbatim successful #check and #print axioms output:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28MemoPaidMass.lean:51:50: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28MemoPaidMass.lean:63:50: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28MemoPaidMass.lean:51:50: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28MemoPaidMass.lean:63:50: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
@memoBudget_of_work : ∀ {I A O : Type} [inst : DecidableEq I] [Nonempty A] (epsilon : ℚ) (p : Marked I A O)
  (t : Table I A) (W : ℚ), (∀ (H : I → A), ↑(work (complete t H) p) * epsilon ≤ W) → MemoBudget epsilon p t W
'AspisRR.MarkedMass.memoBudget_of_work' depends on axioms: [propext, Classical.choice, Quot.sound]
@memo_paid_hit_mass : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] [inst_2 : Fintype A]
  [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ),
  0 ≤ epsilon →
    (∀ (a : I) (T : Table I A) (own : BS I A Y) (pend : List (I × Option A)) (g : Y → List A → Prefix X M C × M × C),
        dec a T = some (own, pend, g) →
          blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon) →
      ∀ (q : Marked I A O) (t : Table I A) (W : ℚ),
        MemoBudget epsilon q t W → (lazyMean (erase q) t fun r => indicator (Hit dec bad q t r.1)) ≤ W
'AspisRR.MarkedMass.memo_paid_hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_hit_mass_of_work : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] [inst_2 : Fintype A]
  [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ),
  0 ≤ epsilon →
    (∀ (a : I) (T : Table I A) (own : BS I A Y) (pend : List (I × Option A)) (g : Y → List A → Prefix X M C × M × C),
        dec a T = some (own, pend, g) →
          blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon) →
      ∀ (q : Marked I A O) (t : Table I A) (Q_H : ℕ),
        (∀ (H : I → A), work (complete t H) q ≤ Q_H) →
          (lazyMean (erase q) t fun r => indicator (Hit dec bad q t r.1)) ≤ ↑Q_H * epsilon
'AspisRR.MarkedMass.paid_hit_mass_of_work' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR28ResidualJoin.lean

SHA256 `df3b6d08de5603ba1f0833fc54aff17137d1f73f9d3ac587503fba96ed1c5ec8`. Clean attempt `RR28-residual-1`. Full statements/proofs with file line numbers:

```lean
   1 import AspisRR28SemanticPaid
   2 
   3 /-! Round-27 residual join under ONE runtime adversary-work hypothesis.
   4 The sampler and verifier residual events remain exact and unestimated;
   5 this is not a KSFailure or RR_honest endpoint theorem. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.VisitTrace
   9 open FS FS2 R0C.V3 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.CausalFirstHitUnionBound
  13 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  14 open AspisR1 OraclePortStoredExperimentC4
  15 variable {Tape : Type}
  16 attribute [local instance] Classical.propDecidable
  17 
  18 theorem final_classifier_mass_semantic (iv : State) (Q Q_H n c : Nat)
  19     (sample : Nat → Fin n → Program Bytes State Public)
  20     (S : AspisRR.Repaired.Simulator Tape)
  21     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  22     (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
  23     (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
  24     (nc pc : Nat → Fin n) (adv : Adversary)
  25     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
  26     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  27     (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
  28     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
  29     (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
  30       DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
  31         (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
  32     lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
  33       (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
  34         (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
  35           (BinCombinedMerkleCollision.kappa Q +
  36             lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
  37   intro P hq budget decoder
  38   have split : lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
  39       lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) +
  40         (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
  41           (lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) +
  42             lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
  43     rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
  44     apply AllAddressFiatShamir.lazyMean_mono_of_eval
  45     intro H
  46     rw [eval_observe]
  47     exact final_residual_score drawn whole H P
  48   exact split.trans (add_le_add
  49     (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
  50     (add_le_add (le_refl _) (add_le_add
  51       (operational_fresh_simulator_start_mass iv Q n c sample S code provider law drawn path source
  52         nc pc adv D d whole budget decoder) (le_refl _))))
  53 
  54 #check @final_classifier_mass_semantic
  55 #print axioms final_classifier_mass_semantic
  56 end AspisRR.VisitTrace
  57 end
```

Verbatim successful #check and #print axioms output:

```text
@final_classifier_mass_semantic : ∀ {Tape : Type} (iv : State) (Q Q_H n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ConditionalTableLawFixed S n code →
      ∀ (drawn : DrawsObserver Tape) (path : PathsObserver Tape),
        SourcePathsFixed S drawn path →
          ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole),
            have P :=
              experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
            (∀ (H : Bytes → State), (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
              (∀ (H : Bytes → State), firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
                (∀ (H : Bytes → State),
                    ∀ v ∈ (run H P).2.2.2,
                      DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
                        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history
                          v.after)) →
                  (lazyMean (observe P) emptyTable fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
                    ↑Q_H * AspisPerStep.RowStarts.capMax +
                      ((lazyMean (observe P) emptyTable fun r => indicator (FinalOriginHit Origin.sampler whole r.2)) +
                        (BinCombinedMerkleCollision.kappa Q +
                          lazyMean (observe P) emptyTable fun r =>
                            indicator (FinalOriginHit Origin.verifier whole r.2)))
'AspisRR.VisitTrace.final_classifier_mass_semantic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR28SemanticPaid.lean

SHA256 `d6f3cd42407eb14714373c6661c8e931f91120331cfaa8f5abf9bdf38bf4b3f7`. Clean attempt `RR28-semantic-3`. Full statements/proofs with file line numbers:

```lean
   1 import AspisRR28MemoPaidMass
   2 
   3 /-! The paid arm of the actual four-origin experiment needs ONLY its runtime
   4 adversary counter bound. No structural HashLimit or second work cap. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.OperationalOrigins
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisR1 OraclePortStoredExperimentC4
  12 open AspisRR.Operational AspisRR.MarkedMass
  13 variable {I A O R Seed : Type} [DecidableEq I]
  14 
  15  theorem work_seq (H : I → A) (P : Marked I A O) (k : O → Marked I A R) :
  16     work H (seq P k) = work H P + work H (k (eval H (erase P)).2) := by
  17   induction P with
  18   | done o => simp only [seq, work, erase, eval, Nat.zero_add]
  19   | ask paid i next ih => simp only [seq, work, erase, eval, ih, Nat.add_assoc]
  20 
  21  theorem work_unpaid (H : I → A) (P : Program I A O) : work H (lift false P) = 0 := by
  22   induction P with
  23   | done o => rfl
  24   | ask i next ih => simp only [lift, work, Bool.false_eq_true, ite_false, Nat.zero_add, ih]
  25 
  26 /-- EXACT runtime work identity for the old paid instrumentation, with all
  27 sampler and simulator reads present in the same interpreter. -/
  28 theorem work_game_counter
  29     (sample : Nat → Seed → Program Bytes State Public)
  30     (sim : Seed → Public → History → Program Bytes State Reply)
  31     (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
  32     (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
  33     work H (game sample sim nc pc adv j xs hs q h) + q =
  34       (eval H (witnessFreeGame sample sim nc pc adv j xs hs q h)).2.hashCalls := by
  35   induction adv generalizing j xs hs q h with
  36   | output f => simp only [game, work, witnessFreeGame, eval, Nat.zero_add]
  37   | hash a k ih =>
  38       simp only [game, work, ite_true, witnessFreeGame, eval]
  39       have b := ih (H a) j xs hs (q+1)
  40         ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  41       omega
  42   | prove x w k ih =>
  43       simp only [game, work_seq, work_unpaid, Nat.zero_add, erase_lift,
  44         witnessFreeGame, eval_bind]
  45       apply ih
  46   | prove_h i k ih =>
  47       simp only [game, work_seq, work_unpaid, Nat.zero_add, erase_lift,
  48         witnessFreeGame, eval_bind]
  49       apply ih
  50 
  51 /-- Unpaid verification does not change runtime adversary work. -/
  52 theorem work_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
  53     (P : Marked Bytes State Outcome) (H : Bytes → State) :
  54     work H (experiment D d P) = work H P := by
  55   simp only [experiment, work_seq, work_unpaid, work, Nat.add_zero]
  56 
  57 #check @work_seq
  58 #print axioms work_seq
  59 #check @work_unpaid
  60 #print axioms work_unpaid
  61 #check @work_game_counter
  62 #print axioms work_game_counter
  63 #check @work_experiment
  64 #print axioms work_experiment
  65 end AspisRR.OperationalOrigins
  66 
  67 namespace AspisRR.VisitTrace
  68 open FS FS2 AspisV8PairedCommitment
  69 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  70 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  71 open AspisV8R19.CausalFirstHitUnionBound
  72 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  73 open AspisR1 OraclePortStoredExperimentC4
  74 variable {Tape Seed : Type}
  75 attribute [local instance] Classical.propDecidable
  76 
  77 /-- Identity with the counter on the SAME observed tree, not a new guard. -/
  78 theorem paid_work_counter
  79     (sample : Nat → Seed → Program Bytes State Public)
  80     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
  81     (nc pc : Nat → Seed) (adv : Adversary)
  82     (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
  83     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  84     AspisRR.MarkedMass.work H (mark (choose .adversary) P) =
  85       (eval H (erase P)).2.1.hashCalls := by
  86   intro P
  87   rw [paid_experiment, paid_game, AspisRR.OperationalOrigins.work_experiment]
  88   rw [erase_experiment, erase_game, AspisRR.OperationalOrigins.experiment_counter]
  89   simpa only [Nat.add_zero] using AspisRR.OperationalOrigins.work_game_counter sample
  90     (fun s x h => bind (code s x h) (fun r => .done r.reply)) nc pc adv H
  91     0 [] [] 0 ⟨emptyTable,[],[]⟩
  92 
  93 /-- Runtime hq is the ONE adversary work hypothesis. It counts all adversary
  94 queries, including cached/repeated ones, but no honest/simulator/verifier work. -/
  95 theorem operational_paid_mass_semantic
  96     (sample : Nat → Seed → Program Bytes State Public)
  97     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
  98     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
  99     (D : LiteralByteProtocol.Decoder) (d : Decision) :
 100     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 101     (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
 102     lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) ≤
 103       (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
 104   intro P hq
 105   have equality : lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) =
 106       lazyMean (AspisRR.MarkedMass.erase (mark (choose .adversary) P)) emptyTable
 107         (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
 108           (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable r.1)) := by
 109     apply OracleProgramLawExt.lazyMean_eq_of_eval
 110     intro H
 111     rw [eval_observe]
 112     apply indicator_iff
 113     simp only [PaidHit, snapshot]
 114     rw [loggedHit_eq]
 115     simp only [OriginHit, List.append_nil, erase_mark]
 116   rw [equality]
 117   apply AspisRR.MarkedMass.paid_hit_mass_of_work _ _ _ AspisPerStep.RowStarts.capMax_nonneg
 118   · intro a T own pend g decoded
 119     exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g decoded).trans
 120       (AspisRowStarts40.charge40_le_capMax a T)
 121   · intro H
 122     have ce : complete emptyTable H = H := by funext a; rfl
 123     rw [ce]
 124     rw [paid_work_counter]
 125     exact hq H
 126 
 127 #check @paid_work_counter
 128 #print axioms paid_work_counter
 129 #check @operational_paid_mass_semantic
 130 #print axioms operational_paid_mass_semantic
 131 end AspisRR.VisitTrace
 132 end
```

Verbatim successful #check and #print axioms output:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28SemanticPaid.lean:15:1: warning: automatically included section variable(s) unused in theorem `AspisRR.OperationalOrigins.work_seq`:
  [DecidableEq I]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq I] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28SemanticPaid.lean:21:1: warning: automatically included section variable(s) unused in theorem `AspisRR.OperationalOrigins.work_unpaid`:
  [DecidableEq I]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq I] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
@work_seq : ∀ {I A O R : Type} [DecidableEq I] (H : I → A) (P : Marked I A O) (k : O → Marked I A R),
  work H (seq P k) = work H P + work H (k (eval H (erase P)).2)
'AspisRR.OperationalOrigins.work_seq' depends on axioms: [propext]
@work_unpaid : ∀ {I A O : Type} [DecidableEq I] (H : I → A) (P : Program I A O), work H (lift false P) = 0
'AspisRR.OperationalOrigins.work_unpaid' depends on axioms: [propext]
@work_game_counter : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (H : Bytes → State)
  (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History),
  work H (game sample sim nc pc adv j xs hs q h) + q =
    (eval H (witnessFreeGame sample sim nc pc adv j xs hs q h)).2.hashCalls
'AspisRR.OperationalOrigins.work_game_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
work_experiment : ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Marked Bytes State Outcome)
  (H : Bytes → State), work H (experiment D d P) = work H P
'AspisRR.OperationalOrigins.work_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_work_counter : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State),
  have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  MarkedMass.work H (mark (choose Origin.adversary) P) = (eval H (erase P)).2.1.hashCalls
'AspisRR.VisitTrace.paid_work_counter' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_paid_mass_semantic : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary) (Q_H : ℕ)
  (D : LiteralByteProtocol.Decoder) (d : Decision),
  have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
  (∀ (H : Bytes → State), (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
    (lazyMean (observe P) emptyTable fun r => indicator (PaidHit r.2)) ≤ ↑Q_H * AspisPerStep.RowStarts.capMax
'AspisRR.VisitTrace.operational_paid_mass_semantic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR28VerifierPrefixMass.lean

SHA256 `77646f17e6d7d825aac46dc2e0110e94744744c1bc6111cbf3a520dcc526924b`. Clean attempt `RR28-verifier-3`. Full statements/proofs with file line numbers:

```lean
   1 import AspisRR28ResidualJoin
   2 import AspisR33RowStarts40
   3 
   4 /-! Conditional mass of starts IN the charged R33 verifier prefix, under an
   5 arbitrary prior table and an arbitrary adaptive prior program. Later reads
   6 are retained and may depend on the rows. This does not localize the larger
   7 Round-27 full-log verifier-origin event to this prefix. -/
   8 set_option autoImplicit false
   9 noncomputable section
  10 namespace AspisRR.VerifierPrefix
  11 open FS FS2 R0C.V3 AspisV8PairedCommitment
  12 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  14 open AspisV8R19.CausalFirstHitUnionBound
  15 open AspisPerStep.WeightedFirstRead
  16 open AspisR1 OraclePortStoredExperimentC4
  17 open AspisRR.Operational AspisRR.LazyContext
  18 variable {O : Type}
  19 attribute [local instance] Classical.propDecidable
  20 
  21 /-- Pure-terminal charged row prefix; all forty causal rows are retained. -/
  22 def rows (D : LiteralByteProtocol.Decoder) (input : Input) : Program Bytes State (Unit × Bool) :=
  23   bind (AspisR33.Starts.verifier D input.stored (fun _ _ => true) input.statement input.proof)
  24     (fun ok => .done ((),ok))
  25 
  26 theorem rows_mass (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
  27     lazyMean (rows D input) T (fun r => indicator
  28       (hitsChain3 AspisRows40.FinalStarts.decFinal
  29         (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) ≤
  30       AspisRowStarts40.verifierCharge40 := by
  31   apply weighted_decoded_first_read_bound _ _ AspisCharge40.charge40
  32   · exact AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS
  33   · apply weightedReadsBound_of_traces
  34     intro H
  35     simpa only [rows, eval_bind, eval, List.append_nil] using
  36       AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true)
  37         (complete T H) input.statement input.proof T
  38 
  39 /-- Log the charged prefix separately; retain all later reads on the same
  40 oracle. The output is data, not a hit certificate or coverage premise. -/
  41 def suffix (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State)
  42     (after : (Unit × Bool) → Program Bytes State O) :
  43     Program Bytes State (Table Bytes State × List (Bytes × State)) :=
  44   bind (track (rows D input) ⟨T,[],[]⟩) fun rh =>
  45     bind (after rh.1) fun _ => .done (T,rh.2.log)
  46 
  47 def score (r : Table Bytes State × List (Bytes × State)) : ℚ :=
  48   indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
  49     (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.1 r.2)
  50 
  51 /-- Exact law of analysis-only tracking under ANY incoming lazy table. -/
  52 theorem track_output_law {R : Type} (P : Program Bytes State R) (h : History)
  53     (T : Table Bytes State) (f : R × History → ℚ) :
  54     lazyMean (track P h) T (fun r => f r.2) =
  55       lazyMean P T (fun r => f (r.2,⟨finalTable h.table r.1,h.log ++ r.1,h.replies⟩)) := by
  56   induction P generalizing h T with
  57   | done o => simp only [track, lazyMean, finalTable, List.foldl_nil, List.append_nil]
  58   | ask i next ih =>
  59       simp only [track, lazyMean]
  60       cases ht : T i with
  61       | some a =>
  62           simp only [ht]
  63           rw [ih]
  64           simp only [finalTable, List.foldl_cons, List.append_assoc, List.singleton_append]
  65       | none =>
  66           simp only [ht]
  67           apply AspisV8R19.OracleResampling.mean_congr
  68           intro a
  69           rw [ih]
  70           simp only [finalTable, List.foldl_cons, List.append_assoc, List.singleton_append]
  71 
  72 /-- The row-prefix event has the same probability even with an arbitrary
  73 oracle-valued continuation. It uses the table BEFORE the rows. -/
  74 theorem suffix_mass (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State)
  75     (after : (Unit × Bool) → Program Bytes State O) :
  76     lazyMean (suffix D input T after) T (fun r => score r.2) ≤
  77       AspisRowStarts40.verifierCharge40 := by
  78   have same : lazyMean (suffix D input T after) T (fun r => score r.2) =
  79       lazyMean (rows D input) T (fun r => indicator
  80         (hitsChain3 AspisRows40.FinalStarts.decFinal
  81           (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) := by
  82     unfold suffix
  83     rw [bind_law]
  84     simp only [bind_law, lazyMean, lazyMean_const]
  85     rw [track_output_law (rows D input) ⟨T,[],[]⟩ T (fun rh => score (T,rh.2.log))]
  86     rfl
  87   rw [same]
  88   exact rows_mass D input T
  89 
  90 /-- Actual adaptive prior reads determine both input and table. -/
  91 def campaign (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input)
  92     (after : Input → (Unit × Bool) → Program Bytes State O) :
  93     Program Bytes State (Table Bytes State × List (Bytes × State)) :=
  94   bind (track P ⟨emptyTable,[],[]⟩) fun ih => suffix D ih.1 ih.2.table (after ih.1)
  95 
  96 /-- ONE verifierCharge40 under arbitrary adaptive prior work. There is no
  97 query bound on the prior program or the later continuation. -/
  98 theorem campaign_mass (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input)
  99     (after : Input → (Unit × Bool) → Program Bytes State O) :
 100     lazyMean (campaign D P after) emptyTable (fun r => score r.2) ≤
 101       AspisRowStarts40.verifierCharge40 := by
 102   unfold campaign
 103   rw [bind_law]
 104   have bound : lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable
 105       (fun r => lazyMean (suffix D r.2.1 r.2.2.table (after r.2.1))
 106         (finalTable emptyTable r.1) (fun s => score s.2)) ≤
 107       lazyMean (track P ⟨emptyTable,[],[]⟩) emptyTable
 108         (fun _ => AspisRowStarts40.verifierCharge40) := by
 109     apply AllAddressFiatShamir.lazyMean_mono_of_eval
 110     intro H
 111     rw [track_eval]
 112     exact suffix_mass D (eval H P).2 (finalTable emptyTable (eval H P).1) (after (eval H P).2)
 113   simpa only [lazyMean_const] using bound
 114 
 115 #check @track_output_law
 116 #print axioms track_output_law
 117 #check @rows_mass
 118 #print axioms rows_mass
 119 #check @suffix_mass
 120 #print axioms suffix_mass
 121 #check @campaign_mass
 122 #print axioms campaign_mass
 123 end AspisRR.VerifierPrefix
 124 end
```

Verbatim successful #check and #print axioms output:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28VerifierPrefixMass.lean:62:21: warning: This simp argument is unused:
  ht

Hint: Omit it from the simp argument list.
  [apply] simp only

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR28VerifierPrefixMass.lean:66:21: warning: This simp argument is unused:
  ht

Hint: Omit it from the simp argument list.
  [apply] simp only

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@track_output_law : ∀ {R : Type} (P : Program Bytes State R) (h : History) (T : Table Bytes State)
  (f : R × History → ℚ),
  (lazyMean (track P h) T fun r => f r.2) =
    lazyMean P T fun r => f (r.2, { table := finalTable h.table r.1, log := h.log ++ r.1, replies := h.replies })
'AspisRR.VerifierPrefix.track_output_law' depends on axioms: [propext, Classical.choice, Quot.sound]
rows_mass : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
  (lazyMean (rows D input) T fun r =>
      indicator
        (hitsChain3 AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) ≤
    AspisRowStarts40.verifierCharge40
'AspisRR.VerifierPrefix.rows_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@suffix_mass : ∀ {O : Type} (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State)
  (after : Unit × Bool → Program Bytes State O),
  (lazyMean (suffix D input T after) T fun r => score r.2) ≤ AspisRowStarts40.verifierCharge40
'AspisRR.VerifierPrefix.suffix_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@campaign_mass : ∀ {O : Type} (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Input)
  (after : Input → Unit × Bool → Program Bytes State O),
  (lazyMean (campaign D P after) emptyTable fun r => score r.2) ≤ AspisRowStarts40.verifierCharge40
'AspisRR.VerifierPrefix.campaign_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```
