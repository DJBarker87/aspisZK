Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FIXTURE SCOPE: one fixed EMPTY public input, a transcript fixture, not a spend.

All successful declarations below are in `AspisRR.Round338`. These are model statements. The corrected event is not yet given a proved actual-law upper bound. No new additive term is admitted.

`lean/refine/AspisRR338Routing.lean:14`

```lean
theorem retained_collision_children_order (H : Bytes → State) (iv left right : State)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (a b : Bytes) (childA : Read log a) (childB : Read log b)
    (parent : Read log (nodeC 0xFF left right))
    (answerA : H a = left) (answerB : H b = right) :
    Before log a (nodeC 0xFF left right) ∧ Before log b (nodeC 0xFF left right)
```

Definition, `lean/refine/AspisRR338Prestart.lean:22`

```lean
def PrestartLeafRead (node : NodeAddress) (N : Nat) (bs : List KBlk) : Prop :=
  ∃ (a : Nat) (before after : List KBlk) (S CL : List (Bytes × State))
    (v : Invocation SRun) (position : Fin N) (event : Nat) (t : Tree) (l : Leaf)
    (i : Nat) (answer : State),
    bs = before ++ .call S CL v :: after ∧ a = (before.flatMap KBlk.vis).length ∧
    Round336.OwningLeafRead node (bs.flatMap KBlk.log) v event t l ∧
    l.position = position.val ∧ i < plenK before ∧
    (bs.flatMap KBlk.log)[i]? = some (l.address,answer)
```

Definition, `lean/refine/AspisRR338Prestart.lean:31`

```lean
def campaignPrestartLeafRead {Seed : Type} {n k : Nat} (node : NodeAddress) (N : Nat)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) : Prop :=
  PrestartLeafRead node N (blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial)
```

`lean/refine/AspisRR338Prestart.lean:40`

```lean
theorem sampler_interval_origin (before after : List KBlk)
    (S CL : List (Bytes × State)) (v : Invocation SRun) (i : Nat)
    (lower : plenK before ≤ i) (upper : i < plenK before + S.length) :
    ((before ++ .call S CL v :: after).flatMap KBlk.orig)[i]? = some .sampler
```

`lean/refine/AspisRR338Prestart.lean:58`

```lean
theorem verifier_before_sampler {Seed : Type} {n k : Nat}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (before after : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      before ++ .call S CL v :: after)
    (i : Nat) (prestart : i < v.history.log.length)
    (verifier : ((before ++ .call S CL v :: after).flatMap KBlk.orig)[i]? = some .verifier) :
    i < plenK before
```

Definition, `lean/refine/AspisRR338Prestart.lean:81`

```lean
def samplerStartTable (before : List (Bytes × State)) : Table Bytes State :=
  before.foldl (fun tab av => put tab av.1 av.2) emptyTable
```

`lean/refine/AspisRR338Prestart.lean:87`

```lean
theorem derivation_fresh_or_read (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (before : List (Bytes × State))
    (consistent : ∀ av ∈ before, av.2 = H av.1) (p : Fin 262144) :
    samplerStartTable before (Round196.deriveN tape a p.val) = none ∨
      ∃ answer, (Round196.deriveN tape a p.val,answer) ∈ before
```

`lean/refine/AspisRR338Prestart.lean:105`

```lean
theorem owning_derivations_injective (tape : Nat → State) (a : Nat) :
    Function.Injective (fun p : Fin 262144 => Round196.deriveN tape a p.val)
```

`lean/refine/AspisRR338Prestart.lean:113`

```lean
theorem owning_salt_log_law {O : Type} (tape : Nat → State) (a : Nat)
    (before : List (Bytes × State)) (P : Program Bytes State O)
    (fresh : ∀ p : Fin 262144,
      samplerStartTable before (Round196.deriveN tape a p.val) = none)
    (score : View Bytes State O → ℚ) :
    lazyMean P (samplerStartTable before) score =
      mean (fun salts : Fin 262144 → State =>
        lazyMean P (Round102.install (fun p : Fin 262144 => Round196.deriveN tape a p.val)
          salts (samplerStartTable before)) score)
```

Definition, `lean/refine/AspisRR338Blocks.lean:18`

```lean
def blockProgram {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    {n k : Nat} → CampNK n k → Nat → History → Program Bytes State (List KBlk)
  | _, _, .stop, _, _ => .done []
  | _, _, .ask a f, j, h => .ask a fun value =>
      bind (blockProgram sample code nc pc D d (f value) j
        ⟨put h.table a value,h.log ++ [(a,value)],h.replies⟩)
        fun bs => .done (.adv [(a,value)] :: bs)
  | _, _, .call f, j, h =>
      bind (Round87.capture (sample j (nc j))) fun P =>
        let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ P.1,h.replies⟩
        bind (Round87.capture (code (pc j) P.2 hx)) fun c =>
          let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table,hx.log ++ c.1,
            hx.replies ++ [c.2.reply]⟩
          bind (blockProgram sample code nc pc D d (f c.2.reply) (j+1) h')
            fun bs => .done (.call P.1 c.1 ⟨P.2,hx,c.2,bs.flatMap KBlk.log⟩ :: bs)
  | _, _, .submit P f, j, h =>
      bind (Round87.capture P) fun p =>
        let h1 : History := ⟨p.1.foldl (fun tab av => put tab av.1 av.2) h.table,h.log ++ p.1,h.replies⟩
        bind (Round87.capture (AspisR33.HitMass.verifier D d p.2)) fun v =>
          let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table,
            h1.log ++ v.1,h1.replies⟩
          bind (blockProgram sample code nc pc D d (f v.2) j h2)
            fun bs => .done (.sub p.1 p.2 v.2 v.1 :: bs)
```

`lean/refine/AspisRR338Blocks.lean:47`

```lean
theorem blockProgram_eval {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    let bs := blocksAt sample code nc pc D d H C j h
    eval H (blockProgram sample code nc pc D d C j h) = (bs.flatMap KBlk.log,bs)
```

`lean/refine/AspisRR338Blocks.lean:66`

```lean
theorem blockProgram_campaign_log {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State) :
    (eval H (blockProgram sample code nc pc D d C 0 Round168.Fixed.initial)).1 =
      (run H (gameNKAt sample code nc pc D d C 0 [] [] 0 Round168.Fixed.initial [])).1
```

Definition, `lean/refine/AspisRR338Blocks.lean:78`

```lean
def prestartMass {Seed : Type} {n k : Nat} (node : NodeAddress) (N : Nat)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (C : CampNK n k) : ℚ :=
  lazyMean (blockProgram sample code nc pc D d C 0 Round168.Fixed.initial) emptyTable
    (fun r => if PrestartLeafRead node N r.2 then 1 else 0)
```

Definition, `lean/refine/AspisRR338Blocks.lean:86`

```lean
def item29PrestartMass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) : ℚ :=
  prestartMass item29Node 262144 (Round196.sampleN tape) (callCodeN item29Node tape)
    Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode) C
```

Definition, `lean/refine/AspisRR338Prediction.lean:20`

```lean
def prefixPrediction {N : Nat} (qs : List Bytes) (s : State) (salts : Fin N → State) : Prop :=
  (∃ q ∈ qs, bytes s = Round196.seedSlice q) ∨
    ∃ position q, q ∈ qs ∧ bytes (salts position) = Round123.seedSuffix q
```

`lean/refine/AspisRR338Prediction.lean:26`

```lean
theorem prefix_prediction_bound (N Q : Nat) (qs : List Bytes) (budget : qs.length ≤ Q) :
    mean (fun c : State × (Fin N → State) =>
      if prefixPrediction qs c.1 c.2 then (1:ℚ) else 0) ≤
      ((N+1:Nat):ℚ)*Q/(2:ℚ)^256
```

`lean/refine/AspisRR338Prediction.lean:69`

```lean
theorem prefix_program_prediction_bound {O : Type} (N Q : Nat)
    (P : Program Bytes State O) (table : Table Bytes State)
    (budget : ∀ H, (eval H P).1.length ≤ Q) :
    mean (fun c : State × (Fin N → State) => lazyMean P table (fun r =>
      if prefixPrediction (r.1.map Prod.fst) c.1 c.2 then (1:ℚ) else 0)) ≤
      ((N+1:Nat):ℚ)*Q/(2:ℚ)^256
```

Definition, `lean/refine/AspisRR338Prediction.lean:82`

```lean
def candidatePrestartCharge (Q_H k n : Nat) : ℚ :=
  (n:ℚ) * 262145 * Round320.totalReadBound Q_H k n / (2:ℚ)^256 + Round321.seedCollision n
```

Definition, `lean/refine/AspisRR338Prediction.lean:85`

```lean
def candidatePrestartUnits (Q_H k n : Nat) : ℚ :=
  candidatePrestartCharge Q_H k n * (2:ℚ)^100
```

`lean/refine/AspisRR338Prediction.lean:88`

```lean
theorem candidate_units_formula (Q_H k n : Nat) :
    candidatePrestartUnits Q_H k n =
      ((n:ℚ)*262145*Round320.totalReadBound Q_H k n + (n.choose 2:ℚ))/(2:ℚ)^156
```

`lean/refine/AspisRR338Prediction.lean:95`

```lean
theorem candidate_size_table :
    candidatePrestartUnits 0 1 0 = 0 ∧
    candidatePrestartUnits 0 1 1 = 206761363705/(2:ℚ)^156 ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) = 529248906530110321459200/(2:ℚ)^156
```

`lean/refine/AspisRR338Prediction.lean:102`

```lean
theorem candidate_size_gate :
    candidatePrestartUnits 0 1 0 < (0+1+0:Nat) ∧
    candidatePrestartUnits 0 1 1 < 1/(2:ℚ)^100 ∧
    candidatePrestartUnits 0 1 1 < (0+1+1:Nat) ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) < 1/(2:ℚ)^70 ∧
    candidatePrestartUnits (2^40) (2^20) (2^20) < ((2^40+2^20+2^20:Nat):ℚ)
```

`lean/refine/AspisRR338Law.lean:20`

```lean
theorem seed_salt_lazy_law {O : Type} (n : Nat)
    (P : (Fin n → State) → Program Bytes State O)
    (score : (Fin n → State) → View Bytes State O → ℚ) :
    mean (fun t : Fin n → State => if Function.Injective t then
      lazyMean (P t) emptyTable (score t) else 0) =
    mean (fun tau : Fin n → Round196.Coord =>
      lazyMean (P (fun j => (tau j).1)) (Round196.tabOf tau)
        (fun r => if Function.Injective (fun j => (tau j).1) then
          score (fun j => (tau j).1) r else 0))
```

`lean/refine/AspisRR338Law.lean:55`

```lean
theorem item29_prestart_presampling {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) :
    mean (fun t : Fin n → State => if Function.Injective t then
      item29PrestartMass (Round196.extTape t) C D else 0) =
    mean (fun tau : Fin n → Round196.Coord =>
      lazyMean (blockProgram (Round196.sampleN (Round196.tapeOf tau))
        (callCodeN item29Node (Round196.tapeOf tau)) Round155.tape Round155.tape D
          (RoundKS14.decision RoundKS14.separatedNode) C 0 Round168.Fixed.initial)
        (Round196.tabOf tau)
        (fun r => if Function.Injective (fun j => (tau j).1) then
          (if PrestartLeafRead item29Node 262144 r.2 then (1:ℚ) else 0) else 0))
```

`lean/refine/AspisRR338Law.lean:74`

```lean
theorem average_with_seed_collisions {n : Nat} (f : (Fin n → State) → ℚ)
    (cap : ∀ t, f t ≤ 1) :
    mean f ≤ mean (fun t => if Function.Injective t then f t else 0) +
      Round321.seedCollision n
```

`lean/refine/AspisRR338Law.lean:88`

```lean
theorem item29_prestart_mass_cap {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) : item29PrestartMass tape C D ≤ 1
```

Unproved K2 target, historical `lean/refine/AspisRR338Mass.lean:17` at `cfbe0dda27f`. This module was removed after the failed attempt.

```lean
theorem item29_prestart_bound {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => item29PrestartMass (Round196.extTape t) C D) ≤
      candidatePrestartCharge Q_H k n
```

The remaining obligation after exact pre-sampling and the lazy-family kernel is the following full background-oracle statement. It is not established:

```lean
∀ H : Bytes → State,
  mean (fun tau : Fin n → Round196.Coord =>
    if Function.Injective (fun j => (tau j).1) then
      (if PrestartLeafRead item29Node 262144
        (Round324.blocksAt (Round196.sampleN (Round196.tapeOf tau))
          (callCodeN item29Node (Round196.tapeOf tau)) Round155.tape Round155.tape D
          (RoundKS14.decision RoundKS14.separatedNode)
          (complete (Round196.tabOf tau) H) C 0 Round168.Fixed.initial)
        then (1:ℚ) else 0) else 0) ≤
    (n:ℚ) * 262145 * Round320.totalReadBound Q_H k n / (2:ℚ)^256
```

No budget or source-independence fact is assumed in place of this obligation. K3's chronological closure and K4's integration/scalar theorem are not asserted.
