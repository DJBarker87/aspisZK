# Round 25 full source and statement packet

Model/interpreter results only. Status: target not yet established.

## AspisRR25OperationalOrigins.lean

SHA256 `7a9b510f1ecbe145c958c3ec3fc72c79b6e65872e91e1ffac57de4cea34dbef3`. Every new declaration below is a model or generic interpreter theorem; no source refinement is claimed. Line numbers are source line numbers.

```lean
  1 import AspisRR24MarkedMass
  2 import AspisRRWitnessFree
  3 
  4 /-! Causal marks on the actual witness-free game. Sampler, simulator and
  5 verifier queries remain present and unpaid. Erasure is Program equality;
  6 this is not yet a failure-event or unpaid-site localization theorem. -/
  7 set_option autoImplicit false
  8 noncomputable section
  9 namespace AspisRR.OperationalOrigins
 10 open FS FS2 AspisV8PairedCommitment
 11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 13 open AspisR1 OraclePortStoredExperimentC4
 14 open AspisRR.Operational AspisRR.MarkedMass
 15 variable {I A O R Seed : Type}
 16 
 17 /-- The mark is fixed before the answer, at the original query constructor. -/
 18 def lift (paid : Bool) : Program I A O → Marked I A O
 19   | .done o => .done o
 20   | .ask i next => .ask paid i (fun a => lift paid (next a))
 21 
 22 def seq : Marked I A O → (O → Marked I A R) → Marked I A R
 23   | .done o, k => k o
 24   | .ask paid i next, k => .ask paid i (fun a => seq (next a) k)
 25 
 26 theorem erase_lift (paid : Bool) (P : Program I A O) : erase (lift paid P) = P := by
 27   induction P with
 28   | done o => rfl
 29   | ask i next ih => simp only [lift, erase]; congr 1; funext a; exact ih a
 30 
 31 theorem erase_seq (P : Marked I A O) (k : O → Marked I A R) :
 32     erase (seq P k) = bind (erase P) (fun o => erase (k o)) := by
 33   induction P with
 34   | done o => rfl
 35   | ask paid i next ih => simp only [seq, erase, AspisV8R19.OracleProgramOps.bind]; congr 1; funext a; exact ih a
 36 
 37 /-- Uncharged subprograms may make arbitrary many ordinary queries. -/
 38 theorem unpaid_seq_count (P : Program I A O) (k : O → Marked I A R)
 39     (n : Nat) (tail : ∀ o, CountBound (k o) n) :
 40     CountBound (seq (lift false P) k) n := by
 41   induction P with
 42   | done o => exact tail o
 43   | ask i next ih => intro a; exact ih a
 44 
 45 /-- Structural adversary digest budget, independent of sampler and S work. -/
 46 def HashLimit : Adversary → Nat → Prop
 47   | .output _, _ => True
 48   | .hash _ k, n => 0 < n ∧ ∀ a, HashLimit (k a) (n-1)
 49   | .prove _ _ k, n => ∀ r, HashLimit (k r) n
 50   | .prove_h _ k, n => ∀ r, HashLimit (k r) n
 51 
 52 /-- Instrument the existing game without changing any history, relation gate,
 53 query, reply, or adaptive continuation. Only adversary .hash nodes are paid. -/
 54 def game
 55     (sample : Nat → Seed → Program Bytes State Public)
 56     (sim : Seed → Public → History → Program Bytes State Reply)
 57     (nc pc : Nat → Seed) :
 58     Adversary → Nat → List Public → List Public → Nat → History →
 59       Marked Bytes State Outcome
 60   | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
 61   | .hash a k, j, xs, hs, q, h => .ask true a fun v =>
 62       game sample sim nc pc (k v) j xs hs (q+1)
 63         ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩
 64   | .prove x w k, j, xs, hs, q, h =>
 65       seq (lift false (track (Prove (fun x _ s => sim s x h) (pc j) x w) h)) fun rh =>
 66         game sample sim nc pc (k rh.1) (j+1) (x::xs) hs q
 67           ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩
 68   | .prove_h i k, j, xs, hs, q, h =>
 69       seq (lift false (track (sample i (nc j)) h)) fun xh =>
 70         seq (lift false (track (sim (pc j) xh.1 xh.2) xh.2)) fun rh =>
 71           game sample sim nc pc (k rh.1) (j+1) (xh.1::xs) (xh.1::hs) q
 72             ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩
 73 
 74 theorem erase_game
 75     (sample : Nat → Seed → Program Bytes State Public)
 76     (sim : Seed → Public → History → Program Bytes State Reply)
 77     (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
 78     (xs hs : List Public) (q : Nat) (h : History) :
 79     erase (game sample sim nc pc adv j xs hs q h) =
 80       witnessFreeGame sample sim nc pc adv j xs hs q h := by
 81   induction adv generalizing j xs hs q h with
 82   | output f => rfl
 83   | hash a k ih =>
 84     simp only [game, erase, witnessFreeGame]
 85     congr 1; funext v; exact ih v _ _ _ _ _
 86   | prove x w k ih =>
 87     simp only [game, erase_seq, erase_lift, witnessFreeGame]
 88     congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 89   | prove_h i k ih =>
 90     simp only [game, erase_seq, erase_lift, witnessFreeGame]
 91     congr 1; funext xh
 92     congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 93 
 94 theorem game_count
 95     (sample : Nat → Seed → Program Bytes State Public)
 96     (sim : Seed → Public → History → Program Bytes State Reply)
 97     (nc pc : Nat → Seed) (adv : Adversary) (n : Nat) (limit : HashLimit adv n)
 98     (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
 99     CountBound (game sample sim nc pc adv j xs hs q h) n := by
100   induction adv generalizing n j xs hs q h with
101   | output f => trivial
102   | hash a k ih =>
103     exact ⟨limit.1,fun v => ih v (n-1) (limit.2 v) _ _ _ _ _⟩
104   | prove x w k ih =>
105     apply unpaid_seq_count
106     intro rh
107     exact ih rh.1 n (limit rh.1) _ _ _ _ _
108   | prove_h i k ih =>
109     apply unpaid_seq_count
110     intro xh
111     apply unpaid_seq_count
112     intro rh
113     exact ih rh.1 n (limit rh.1) _ _ _ _ _
114 
115 /-- Verification is appended on the same table; it is not adversary work. -/
116 def experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
117     (P : Marked Bytes State Outcome) : Marked Bytes State (Outcome × Bool) :=
118   seq P (fun o => seq (lift false (AspisR33.HitMass.verifier D d o.forgery))
119     (fun ok => .done (o,ok)))
120 
121 theorem erase_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
122     (P : Marked Bytes State Outcome) :
123     erase (experiment D d P) = AspisRR.experiment D d (erase P) := by
124   simp only [experiment, erase_seq, erase_lift, erase, AspisRR.experiment]
125 
126 /-- Appending an unpaid suffix preserves the structural paid count. -/
127 theorem seq_count (P : Marked I A O) (k : O → Marked I A R) (n : Nat)
128     (head : CountBound P n) (tail : ∀ o m, CountBound (k o) m) :
129     CountBound (seq P k) n := by
130   induction P generalizing n with
131   | done o => exact tail o n
132   | ask paid i next ih =>
133     cases paid with
134     | false => intro a; exact ih a n (head a)
135     | true => exact ⟨head.1,fun a => ih a (n-1) (head.2 a)⟩
136 
137 theorem experiment_count (D : LiteralByteProtocol.Decoder) (d : Decision)
138     (P : Marked Bytes State Outcome) (n : Nat) (bound : CountBound P n) :
139     CountBound (experiment D d P) n := by
140   apply seq_count P _ n bound
141   intro o m
142   apply unpaid_seq_count
143   intro ok
144   trivial
145 
146 /-- Exact all-simulated operational endpoint on valid honest samples.
147 No public marginal, trace truncation or new oracle is substituted. -/
148 theorem operational_endpoint
149     (sample : Nat → Seed → Program Bytes State (Public × Witness))
150     (valid : ∀ i s, ValidSample (sample i s))
151     (sim : Seed → Public → History → Program Bytes State Reply)
152     (nc pc : Nat → Seed) (adv : Adversary)
153     (D : LiteralByteProtocol.Decoder) (d : Decision) :
154     erase (experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
155       adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)) =
156     AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
157       ⟨emptyTable,[],[]⟩) := by
158   rw [erase_experiment, erase_game, allSim_witness_free sample valid]
159 
160 #check @erase_lift
161 #print axioms erase_lift
162 #check @erase_seq
163 #print axioms erase_seq
164 #check @unpaid_seq_count
165 #print axioms unpaid_seq_count
166 #check @seq_count
167 #print axioms seq_count
168 #check @erase_game
169 #print axioms erase_game
170 #check @game_count
171 #print axioms game_count
172 #check @erase_experiment
173 #print axioms erase_experiment
174 #check @experiment_count
175 #print axioms experiment_count
176 #check @operational_endpoint
177 #print axioms operational_endpoint
178 end AspisRR.OperationalOrigins
179 end
```

Complete final #check / #print axioms output:

```text
@erase_lift : ∀ {I A O : Type} (paid : Bool) (P : Program I A O), erase (lift paid P) = P
'AspisRR.OperationalOrigins.erase_lift' depends on axioms: [Quot.sound]
@erase_seq : ∀ {I A O R : Type} (P : Marked I A O) (k : O → Marked I A R),
  erase (seq P k) = AspisV8R19.OracleProgramOps.bind (erase P) fun o => erase (k o)
'AspisRR.OperationalOrigins.erase_seq' depends on axioms: [Quot.sound]
@unpaid_seq_count : ∀ {I A O R : Type} (P : Program I A O) (k : O → Marked I A R) (n : ℕ),
  (∀ (o : O), CountBound (k o) n) → CountBound (seq (lift false P) k) n
'AspisRR.OperationalOrigins.unpaid_seq_count' does not depend on any axioms
@seq_count : ∀ {I A O R : Type} (P : Marked I A O) (k : O → Marked I A R) (n : ℕ),
  CountBound P n → (∀ (o : O) (m : ℕ), CountBound (k o) m) → CountBound (seq P k) n
'AspisRR.OperationalOrigins.seq_count' does not depend on any axioms
@erase_game : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (j : ℕ)
  (xs hs : List Public) (q : ℕ) (h : History),
  erase (game sample sim nc pc adv j xs hs q h) = witnessFreeGame sample sim nc pc adv j xs hs q h
'AspisRR.OperationalOrigins.erase_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@game_count : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (n : ℕ),
  HashLimit adv n →
    ∀ (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History), CountBound (game sample sim nc pc adv j xs hs q h) n
'AspisRR.OperationalOrigins.game_count' depends on axioms: [propext, Classical.choice, Quot.sound]
erase_experiment : ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Marked Bytes State Outcome),
  erase (experiment D d P) = AspisRR.experiment D d (erase P)
'AspisRR.OperationalOrigins.erase_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
experiment_count : ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Marked Bytes State Outcome) (n : ℕ),
  CountBound P n → CountBound (experiment D d P) n
'AspisRR.OperationalOrigins.experiment_count' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_endpoint : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness)),
  (∀ (i : ℕ) (s : Seed), ValidSample (sample i s)) →
    ∀ (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary)
      (D : LiteralByteProtocol.Decoder) (d : Decision),
      erase
          (experiment D d
            (game (fun i s => publicOnly (sample i s)) sim nc pc adv 0 [] [] 0
              { table := emptyTable, log := [], replies := [] })) =
        AspisRR.experiment D d
          (allSimGame sample sim nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] })
'AspisRR.OperationalOrigins.operational_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## AspisRR25OperationalPaidMass.lean

SHA256 `47624255ff77629409e811f30a399cc3d735d547d433d44fcee65e3950bca07c`. Every new declaration below is a model or generic interpreter theorem; no source refinement is claimed. Line numbers are source line numbers.

```lean
  1 import AspisRR25OperationalOrigins
  2 
  3 /-! Paid first-hit mass for the operational endpoint, with the actual Aspis
  4 classifier and cap. This does not identify extraction failure with a hit,
  5 nor assert that every unpaid hit belongs to S. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.OperationalOrigins
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.CausalFirstHitUnionBound
 13 open AspisR1 OraclePortStoredExperimentC4
 14 open AspisRR.Operational AspisRR.MarkedMass
 15 open AspisCharge40 AspisPerStep.RowStarts AspisRowStarts40
 16 variable {Seed X M C Y : Type}
 17 attribute [local instance] Classical.propDecidable
 18 
 19 /-- Canonical first hits on adversary queries cost Q_H*capMax, with no
 20 Q_P*c scan loss. The structural HashLimit domain is explicit; no equivalence
 21 to the old outcome-only Budget predicate is claimed. -/
 22 theorem operational_paid_hit_mass
 23     (sample : Nat → Seed → Program Bytes State (Public × Witness))
 24     (valid : ∀ i s, ValidSample (sample i s))
 25     (sim : Seed → Public → History → Program Bytes State Reply)
 26     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat) (limit : HashLimit adv Q_H)
 27     (D : LiteralByteProtocol.Decoder) (d : Decision) :
 28     let marked := experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
 29       adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 30     lazyMean (AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
 31       ⟨emptyTable,[],[]⟩)) emptyTable
 32       (fun r => indicator (Hit AspisRows40.FinalStarts.decFinal
 33         (classifier40 AspisOneTx.decodePairS) marked emptyTable r.1)) ≤
 34       (Q_H : ℚ)*capMax := by
 35   dsimp only
 36   rw [← operational_endpoint sample valid sim nc pc adv D d]
 37   apply paid_hit_count_mass _ _ capMax capMax_nonneg
 38   · intro a T own pend g hd
 39     exact (decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g hd).trans
 40       (charge40_le_capMax a T)
 41   · exact experiment_count D d _ Q_H
 42       (game_count _ sim nc pc adv Q_H limit 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 43 
 44 /-- The exact KS scan partition now applies to the actual operational log.
 45 The complementary branch still includes sampler and verifier starts. -/
 46 theorem operational_scan_partition
 47     (sample : Nat → Seed → Program Bytes State (Public × Witness))
 48     (valid : ∀ i s, ValidSample (sample i s))
 49     (sim : Seed → Public → History → Program Bytes State Reply)
 50     (nc pc : Nat → Seed) (adv : Adversary)
 51     (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
 52     let marked := experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
 53       adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 54     let log := (eval H (AspisRR.experiment D d (allSimGame sample sim nc pc adv
 55       0 [] [] 0 ⟨emptyTable,[],[]⟩))).1
 56     (∃ s ∈ AspisRR.KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
 57       AspisRR.KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal
 58         (classifier40 AspisOneTx.decodePairS) s) ↔
 59       Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS)
 60         marked emptyTable log ∨
 61       Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS)
 62         (flip marked) emptyTable log := by
 63   dsimp only
 64   rw [← operational_endpoint sample valid sim nc pc adv D d]
 65   exact scan_partition _ _ _ _ H
 66 
 67 /-- A sampler read is unpaid and is not a simulator read. This exact trace
 68 identity prevents treating the complementary branch as S-only. It makes no
 69 acceptance, extraction-failure or valid-sample claim. -/
 70 theorem sampler_read_retained
 71     (a : Bytes) (x : Public) (f : Input) (H : Bytes → State) :
 72     let marked := game (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
 73       (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ())
 74       (.prove_h 0 (fun _ => .output f)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
 75     (eval H (erase marked)).1 = [(a,H a)] ∧ CountBound marked 0 ∧
 76       (eval H (erase marked)).2.hashCalls = 0 := by
 77   exact ⟨rfl,fun _ => trivial,rfl⟩
 78 
 79 /-- If that sampler read completes a canonical bad chain in the retained
 80 suffix, it is an unpaid hit despite the simulator making no queries. The
 81 Start premise is a conditional interface diagnostic, not a KSFail witness. -/
 82 theorem sampler_start_is_unpaid
 83     (dec : Dec X M C Bytes State Y)
 84     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 85     (a : Bytes) (x : Public) (f : Input) (H : Bytes → State)
 86     (start : Start dec bad emptyTable a [(a,H a)]) :
 87     let marked := game (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
 88       (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ())
 89       (.prove_h 0 (fun _ => .output f)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
 90     Hit dec bad (flip marked) emptyTable (eval H (erase marked)).1 := by
 91   exact Or.inl ⟨rfl,start⟩
 92 
 93 #check @operational_paid_hit_mass
 94 #print axioms operational_paid_hit_mass
 95 #check @operational_scan_partition
 96 #print axioms operational_scan_partition
 97 #check @sampler_read_retained
 98 #print axioms sampler_read_retained
 99 #check @sampler_start_is_unpaid
100 #print axioms sampler_start_is_unpaid
101 end AspisRR.OperationalOrigins
102 end
```

Complete final #check / #print axioms output:

```text
@operational_paid_hit_mass : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness)),
  (∀ (i : ℕ) (s : Seed), ValidSample (sample i s)) →
    ∀ (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary) (Q_H : ℕ),
      HashLimit adv Q_H →
        ∀ (D : LiteralByteProtocol.Decoder) (d : Decision),
          have marked :=
            experiment D d
              (game (fun i s => publicOnly (sample i s)) sim nc pc adv 0 [] [] 0
                { table := emptyTable, log := [], replies := [] });
          (lazyMean
              (AspisRR.experiment D d
                (allSimGame sample sim nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] }))
              emptyTable fun r =>
              indicator
                (Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) marked emptyTable r.1)) ≤
            ↑Q_H * capMax
'AspisRR.OperationalOrigins.operational_paid_hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_scan_partition : ∀ {Seed : Type} (sample : ℕ → Seed → Program Bytes State (Public × Witness)),
  (∀ (i : ℕ) (s : Seed), ValidSample (sample i s)) →
    ∀ (sim : Seed → Public → History → Program Bytes State Reply) (nc pc : ℕ → Seed) (adv : Adversary)
      (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State),
      have marked :=
        experiment D d
          (game (fun i s => publicOnly (sample i s)) sim nc pc adv 0 [] [] 0
            { table := emptyTable, log := [], replies := [] });
      have log :=
        (eval H
            (AspisRR.experiment D d
              (allSimGame sample sim nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] }))).1;
      (∃ s ∈ KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
          KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) s) ↔
        Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) marked emptyTable log ∨
          Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) (MarkedMass.flip marked) emptyTable
            log
'AspisRR.OperationalOrigins.operational_scan_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
sampler_read_retained : ∀ (a : Bytes) (x : Public) (f : Input) (H : Bytes → State),
  have marked :=
    game (fun x_1 x_2 => Program.ask a fun x_3 => Program.done x) (fun x x_1 x_2 => Program.done none) (fun x => ())
      (fun x => ()) (Adversary.prove_h 0 fun x => Adversary.output f) 0 [] [] 0
      { table := emptyTable, log := [], replies := [] };
  (eval H (erase marked)).1 = [(a, H a)] ∧ CountBound marked 0 ∧ (eval H (erase marked)).2.hashCalls = 0
'AspisRR.OperationalOrigins.sampler_read_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
@sampler_start_is_unpaid : ∀ {X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (a : Bytes) (x : Public) (f : Input) (H : Bytes → State),
  Start dec bad emptyTable a [(a, H a)] →
    have marked :=
      game (fun x_1 x_2 => Program.ask a fun x_3 => Program.done x) (fun x x_1 x_2 => Program.done none) (fun x => ())
        (fun x => ()) (Adversary.prove_h 0 fun x => Adversary.output f) 0 [] [] 0
        { table := emptyTable, log := [], replies := [] };
    Hit dec bad (MarkedMass.flip marked) emptyTable (eval H (erase marked)).1
'AspisRR.OperationalOrigins.sampler_start_is_unpaid' depends on axioms: [propext, Classical.choice, Quot.sound]

```
