# Exact declaration dossier

Published source 1d87fcb3d6b; source selection is authoritative. The report supplies the ordinary mathematical expansion. These excerpts retain the intervening model, observation, law, hypothesis and call definitions; namespaced context is given by module and source location. Theorem proof bodies are excluded, not their premises.

## PrivacyGame.mass

Source: `lean/PrivacyGame.lean:18`

```lean
def mass {X : Type*} [Fintype X] (w : X → ℚ) (e : X → Prop) : ℚ :=
  ∑ x, if e x then w x else 0
```

## PrivacyGame.uniform

Source: `lean/PrivacyGame.lean:21`

```lean
def uniform {X : Type*} [Fintype X] (_x : X) : ℚ := 1 / Fintype.card X
```

## PrivacyGame.SameLaw

Source: `lean/PrivacyGame.lean:43`

```lean
def SameLaw {X Y Z : Type*} [Fintype X] [Fintype Y]
    (w : X → ℚ) (f : X → Z) (v : Y → ℚ) (g : Y → Z) : Prop :=
  ∀ z, mass w (fun x => f x = z) = mass v (fun y => g y = z)
```

## PrivacyGame.programmed

Source: `lean/PrivacyGame.lean:207`

```lean
def programmed {A B Pi : Type*} (det : Pi → A → Option B)
    (pi : Pi) (h : A → B) (a : A) : B := (det pi a).getD (h a)
```

## PrivacyGame5.Tree

Source: `lean/PrivacyGame5.lean:20`

```lean
inductive Tree (A B Z : Type*) : ℕ → Type _
  | done (z : Z) : Tree A B Z 0
  | skip {n} (t : Tree A B Z n) : Tree A B Z (n+1)
  | ask {n} (mode : Mode) (a : A) (k : B → Tree A B Z n) : Tree A B Z (n+1)
```

## PrivacyGame5.real

Source: `lean/PrivacyGame5.lean:42`

```lean
def real : {n : ℕ} → Tree A B Z n → (A → B) → Z
  | _, .done z, _ => z
  | _, .skip t, h => real t h
  | _, .ask _ a k, h => real (k (h a)) h
```

## PrivacyGame5.TwoPhase

Source: `lean/PrivacyGame5.lean:374`

```lean
structure TwoPhase (A B Pi R : Type*) (Q1 Q2 : ℕ) where
  before : Tree A B R Q1
  after : Pi → R → Tree A B Bool Q2
```

## PrivacyGame5.Tape

Source: `lean/PrivacyGame5.lean:380`

```lean
abbrev Tape (B C : Type*) (N : ℕ) := C × (Fin N → B)
```

## PrivacyGame5.Space

Source: `lean/PrivacyGame5.lean:381`

```lean
abbrev Space (A B C : Type*) (N : ℕ) := (A → B) × Tape B C N
```

## PrivacyGame5.G0

Source: `lean/PrivacyGame5.lean:392`

```lean
def G0 {C : Type*} {N Q1 Q2} (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  real (d.after (real (p x.2.1) x.1) (real d.before x.1)) x.1
```

## PrivacyGame5.G4

Source: `lean/PrivacyGame5.lean:423`

```lean
def G4 {Q1 Q2} (det : Pi → A → Option B)
    (d : TwoPhase A B Pi R Q1 Q2) (x : (A → B) × Pi) : Bool :=
  real (d.after x.2 (real d.before x.1)) (programmed det x.2 x.1)
```

## PrivacyGame5.T1

Source: `lean/PrivacyGame5.lean:568`

```lean
def T1 {C W : Type*} [Fintype C] {N} (S : Finset A)
    (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) : Prop :=
  ∀ w, valid w → ∀ sigma,
    SameLaw (uniform (X := Tape B C N))
      (fun z => (fresh S (family w z.1) (fun _ => none) z.2 sigma).output) (pub sigma) id
```

## PrivacyGame5.idealW

Source: `lean/PrivacyGame5.lean:420`

```lean
def idealW (S : Finset A) (pub : (↥S → B) → Pi → ℚ) (x : (A → B) × Pi) : ℚ :=
  uniform x.1 * pub (sharedContext S x.1) x.2
```

## PrivacyGame5.Hidden

Source: `lean/PrivacyGame5.lean:435`

```lean
def Hidden (S : Finset A) (det : Pi → A → Option B) (pi : Pi)
    (c : Cache A B) (a : A) : Prop := a ∉ S ∧ c a ≠ none ∧ det pi a = none
```

## PrivacyGame5.B1

Source: `lean/PrivacyGame5.lean:287`

```lean
structure B1 {n} (S : Finset A) (p : Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) : Prop where
  coverage : ∀ sigma u a b,
    det (fresh S p (fun _ => none) u sigma).output a = some b ↔
      mark (fresh S p (fun _ => none) u sigma).output a ∧
      (fresh S p (fun _ => none) u sigma).cache a = some b
  marked_read : ∀ sigma u a,
    mark (fresh S p (fun _ => none) u sigma).output a →
      a ∈ (fresh S p (fun _ => none) u sigma).reads
  shared_disjoint : ∀ pi a, a ∈ S → det pi a = none
```

## AspisPrivacyCertificate50P.CoinField50

Source: `lean/AspisPrivacyCertificate50P.lean:38`

```lean
inductive CoinField50 where
  | nonce
  | root (i : Fin 16)
  | saltSeed (i : Fin 16)
  deriving DecidableEq
```

## AspisPrivacyCertificate50P.CoinCoord50

Source: `lean/AspisPrivacyCertificate50P.lean:67`

```lean
abbrev CoinCoord50 := Fin 8 × CoinField50
```

## AspisPrivacyCertificate50P.PC50

Source: `lean/AspisPrivacyCertificate50P.lean:70`

```lean
abbrev PC50 := CoinCoord50 → State
```

## AspisPrivacyCertificate50P.coinsOf50

Source: `lean/AspisPrivacyCertificate50P.lean:76`

```lean
def coinsOf50 (pc : PC50) (a : Fin 8) : Coins :=
  (pc (a, .nonce), fun i => (pc (a, .root i), pc (a, .saltSeed i)))
```

## AspisPrivacyCertificate50P.withCoins50

Source: `lean/AspisPrivacyCertificate50P.lean:100`

```lean
def withCoins50 {C D : Type} (s : CallInputs21 C D) (pc : PC50) : CallInputs21 C D :=
  { s with data := fun k => if h : k < 8 then { s.data k with coins := coinsOf50 pc ⟨k, h⟩ } else s.data k }
```

## AspisPrivacyCertificate51P.weightK51

Source: `lean/AspisPrivacyCertificate51P.lean:206`

```lean
def weightK51 {N : Nat} (mu : C → ℚ) : Space A B C N → ℚ :=
  productWeight (uniform : (A → B) → ℚ) (productWeight mu (uniform : (Fin N → B) → ℚ))
```

## AspisPrivacyCertificate55fP.KeysProduct55

Source: `lean/AspisPrivacyCertificate55fP.lean:32`

```lean
structure KeysProduct55 (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (nu : Cn → B → ℚ) : Prop where
  nonneg : ∀ cn b, 0 ≤ nu cn b
  total : ∀ cn, ∑ b, nu cn b = 1
  prod : ∀ c, mu c = ∏ cn, nu cn (ec c cn)
  coinUniform : ∀ cn, ¬ isKey cn → ∀ b, nu cn b ≤ 1 / Fintype.card B
  keyBound : ∀ cn, isKey cn → ∀ b, nu cn b ≤ 1 / (2 ^ h : ℚ)
```

## AspisPrivacyCertificate63i1.nonceKey63

Source: `lean/AspisPrivacyCertificate63i1.lean:19`

```lean
def nonceKey63 (cn : CoinCoord50) : Prop := cn.2 = .nonce
```

## AspisPrivacyCertificate57cP.ADrest57

Source: `lean/AspisPrivacyCertificate57cP.lean:102`

```lean
def ADrest57 : Finset Bytes :=
  Finset.univ.biUnion fun pc : PC50 => ComposeP.addresses 28427056 (honestCallGuarded21 (withCoins50 s0 pc) store)
```

## AspisPrivacyCertificate57cP.AD57

Source: `lean/AspisPrivacyCertificate57cP.lean:105`

```lean
def AD57 : Finset Bytes := insert s0.publicInput.pubBytes (ADrest57 s0 store)

attribute [irreducible] AD57 ADrest57
```

## AspisPrivacyCertificate57cP.anchor57

Source: `lean/AspisPrivacyCertificate57cP.lean:113`

```lean
def anchor57 : ↥(AD57 s0 store) := ⟨s0.publicInput.pubBytes, pub_mem57 s0 store⟩
```

## AspisPrivacyCertificate57cP.S57

Source: `lean/AspisPrivacyCertificate57cP.lean:115`

```lean
def S57 : Finset ↥(AD57 s0 store) := {anchor57 s0 store}
```

## AspisPrivacyCertificate57cP.enc57

Source: `lean/AspisPrivacyCertificate57cP.lean:117`

```lean
def enc57 : Bytes → ↥(AD57 s0 store) := ComposeP.recode (AD57 s0 store) (anchor57 s0 store)
```

## AspisPrivacyCertificate62t0.treeSupport62

Source: `lean/AspisPrivacyCertificate62t0.lean:20`

```lean
@[irreducible] def treeSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.image (fun z : PC50 × (Cache ↥(AD57 s0 store) State) ×
      (↥(S57 s0 store) → State) × (Fin 28427056 → State) =>
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 z.1) z.2.1 z.2.2.2 z.2.2.1).output)
```

## AspisPrivacyCertificate62t0.modelSupport62

Source: `lean/AspisPrivacyCertificate62t0.lean:26`

```lean
@[irreducible] def modelSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.image (fun z : ((↥(AD57 s0 store) → State) × PC50) × Y58 s0 store =>
    gm62 s0 store publish0 z.1 z.2)
```

## AspisPrivacyCertificate62t0.observationSupport62

Source: `lean/AspisPrivacyCertificate62t0.lean:32`

```lean
@[irreducible] def observationSupport62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  insert (.inr none) (treeSupport62 s0 store publish0 ∪ modelSupport62 s0 store publish0)
```

## AspisPrivacyCertificate62t0.Obs62

Source: `lean/AspisPrivacyCertificate62t0.lean:36`

```lean
abbrev Obs62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) :=
  ↥(observationSupport62 s0 store publish0)
```

## AspisPrivacyCertificate62t0.encodeObs62

Source: `lean/AspisPrivacyCertificate62t0.lean:39`

```lean
def encodeObs62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Observation31 (Pi × List (Bytes × State))) : Obs62 s0 store publish0 :=
  if mem : o ∈ observationSupport62 s0 store publish0 then ⟨o,mem⟩ else
    ⟨.inr none,by unfold observationSupport62; exact Finset.mem_insert_self _ _⟩
```

## AspisPrivacyCertificate62t1.detFinite62

Source: `lean/AspisPrivacyCertificate62t1.lean:26`

```lean
def detFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Obs62 s0 store publish0) (a : ↥(AD57 s0 store)) : Option State := detGame62 s0 store o.val a
```

## AspisPrivacyCertificate63g21.nativeG063

Source: `lean/AspisPrivacyCertificate63g21.lean:45`

```lean
def nativeG063 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28427056) : Bool :=
  let s := withCoins50 s0 x.2.1
  let H : Hash := fun b => x.1 (enc57 s0 store b)
  real (d.after (encodeObs62 s0 store publish0
    (nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store))))
    (real d.before x.1)) x.1
```

## AspisPrivacyCertificate62w20.baselineInput62

Source: `lean/AspisPrivacyCertificate62w20.lean:61`

```lean
def baselineInput62 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10))
    (pc : (↥(AD57 s store) → State) × PC50)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop) : ℚ :=
    let v := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52e ext queryPoint foldPoint ((withCoins50 s pc.2)) store) id (joint42 pivot g base words L52e tower ((withCoins50 s pc.2)) store)
        (finitePublishX g R52e ext ((withCoins50 s pc.2)) store publish0 (dig38 (withCoins50 s pc.2) store (fun _ => pc.1 (anchor57 s store))) j) (env42 ((withCoins50 s pc.2)) store (fun _ => pc.1 (anchor57 s store)) j) (gates42 ((withCoins50 s pc.2)) store) ()
    let baseline := mass (callLaw31 v retry31 8 0) (fun z => observe (mapObservationX Subtype.val (modelOutput31 z)))
    baseline
```

## ComposeInstance42P.TCs42

Source: `lean/ComposeInstance42P.lean:50`

```lean
abbrev TCs42 := TCIndex33 (guarded33 s store) → State
```

## ComposeInstance42P.env42

Source: `lean/ComposeInstance42P.lean:61`

```lean
def env42 (k : Nat) : Environment32 Unit :=
  ⟨fun _ => environment31 (s.data k).coins (s.data k).available (stAt38 s store (dig38 s store sigma) k),
    fun _ => true, fun _ => true⟩
```

## ComposeInstance42P.issued42

Source: `lean/ComposeInstance42P.lean:126`

```lean
def issued42 (tc : TCs42 s store) : Public F E (SemanticChallenges22 F) 10 64 22 :=
  issued40 (challengeOf22 g rep ext queryPoint foldPoint) (decodeTC40 (guarded33 s store) tc)
```

## ComposeInstance42P.W42

Source: `lean/ComposeInstance42P.lean:130`

```lean
def W42 (tc : TCs42 s store) : Columns F 10 :=
  instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint
    (unpack_public27 (decodeTC40 (guarded33 s store) tc).1)
```

## ComposeInstance42P.joint42

Source: `lean/ComposeInstance42P.lean:139`

```lean
def joint42 (x : JIndex33 (guarded33 s store) → State) :
    Option (ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :=
  jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower 0 0 42750 8192 (jTape42 s store x)
```

## ComposeInstance42P.gates42

Source: `lean/ComposeInstance42P.lean:144`

```lean
def gates42 : Gates32 (TCs42 s store) where
  extraMask9 tc := (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) tc)
  distinctCircles tc := (sourceGates32 s).distinctCircles (decodeTC40 (guarded33 s store) tc)
  queryAccepted tc := (sourceGates32 s).queryAccepted (decodeTC40 (guarded33 s store) tc)
  traceGuard tc := (sourceGates32 s).traceGuard (decodeTC40 (guarded33 s store) tc)
  guard4 tc := (sourceGates32 s).guard4 (decodeTC40 (guarded33 s store) tc)
```

## ComposeStaged32P.Environment32

Source: `lean/ComposeStaged32P.lean:34`

```lean
structure Environment32 (PC : Type) where
  prelude : PC → Option Terminal21
  weights : PC → Bool
  evaluation : PC → Bool
```

## ComposeStaged32P.Gates32

Source: `lean/ComposeStaged32P.lean:43`

```lean
structure Gates32 (C : Type) where
  extraMask9 : C → Bool
  distinctCircles : C → Bool
  queryAccepted : C → Bool
  traceGuard : C → Bool
  guard4 : C → Bool
```

## ComposeStaged32P.lateControl32

Source: `lean/ComposeStaged32P.lean:54`

```lean
def lateControl32 {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) : Option (Outcome31 Pi) :=
  if !g.extraMask9 c then some (.inr none) else
  if !g.distinctCircles c then some (.inr none) else
  if !e.weights pc then some (.inl .weightsAllocation) else
  if !e.evaluation pc then some (.inl .evaluationAllocation) else
  if !g.queryAccepted c then some (.inr none) else
  if !g.traceGuard c then some (.inr none) else
  if !g.guard4 c then some (.inr none) else none
```

## ComposeStaged32P.render32

Source: `lean/ComposeStaged32P.lean:66`

```lean
def render32 {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) : Outcome31 Pi :=
  (e.prelude pc).elim
    (sampled.elim (.inr none) (fun y =>
      (lateControl32 e g pc c).getD (y.elim (.inr none) (fun v => .inr (some (publish v r))))))
    Sum.inl
```

## ComposeStaged32P.ArithmeticCut32

Source: `lean/ComposeStaged32P.lean:74`

```lean
inductive ArithmeticCut32 where
  | helperPole
  | checked (tag : Terminal21)
```

## ComposeStaged32P.ArithmeticSite32

Source: `lean/ComposeStaged32P.lean:84`

```lean
inductive ArithmeticSite32 where
  | semantic | boundaries | terminal | weights | evaluation
```

## ComposeStaged32P.afterSample32

Source: `lean/ComposeStaged32P.lean:93`

```lean
def afterSample32 {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) (a : ArithmeticSite32 → Option ArithmeticCut32)
    (final : Outcome31 Pi) : Outcome31 Pi :=
  atCut32 a .semantic (atCut32 a .boundaries (
    if !g.extraMask9 c then .inr none else atCut32 a .terminal (
    if !g.distinctCircles c then .inr none else
    if !e.weights pc then .inl .weightsAllocation else atCut32 a .weights (
    if !e.evaluation pc then .inl .evaluationAllocation else atCut32 a .evaluation (
    if !g.queryAccepted c then .inr none else
    if !g.traceGuard c then .inr none else
    if !g.guard4 c then .inr none else final)))))
```

## ComposeStaged32P.attemptLaw32

Source: `lean/ComposeStaged32P.lean:169`

```lean
def attemptLaw32 (e : Environment32 PC) (g : Gates32 C) (pc : PC)
    (o : Outcome31 Pi) : ℚ :=
  average (fun tc : TC => average (fun r : TR =>
    push uniform joint none * indicator (render32 e g publish pc (cOf tc) r none = o) +
    (1-push uniform joint none) * expect
      (publicLawT pivot base aSource bSource terminal bTyped issued
        (fun d => if d = cOf tc then 1 else 0))
      (fun y => indicator (render32 e g publish pc (cOf tc) r (some y) = o))))
```

## ComposeStaged32P.sourceGates32

Source: `lean/ComposeStaged32P.lean:592`

```lean
def sourceGates32 {C D : Type} (s : CallInputs21 C D) : Gates32 ControlChallenges32 where
  extraMask9 c := s.arith4.extraMaskOk (unpack_public27 c.1).alpha
  distinctCircles c := decide (c.1.z0 ≠ c.1.z1)
  queryAccepted c := c.2
  traceGuard c := s.traceGuard (unpack_public27 c.1)
  guard4 c := s.guard4 (unpack_public27 c.1)
```

## ComposeTerminal31P.Outcome31

Source: `lean/ComposeTerminal31P.lean:32`

```lean
abbrev Outcome31 (Pi : Type) := Terminal21 ⊕ Option Pi
```

## ComposeTerminal31P.retry31

Source: `lean/ComposeTerminal31P.lean:34`

```lean
def retry31 {Pi : Type} : Outcome31 Pi → Prop
  | .inr none => True
  | _ => False
```

## ComposeTerminal31P.environment31

Source: `lean/ComposeTerminal31P.lean:38`

```lean
def environment31 (coins : Coins) (available : Fin 16 → Bool)
    (store : Store) : Option Terminal21 :=
  match getSecrets coins available with
  | .error os => some (if os then .entropyOS else .entropyZero)
  | .ok s => if ∃ old ∈ store, old.2 = s.nonce then some .reservation else none
```

## ComposeTerminal31P.call31

Source: `lean/ComposeTerminal31P.lean:178`

```lean
def call31 {X O : Type} (f : Nat → X → O) (retry : O → Prop) :
    (fuel k : Nat) → (Fin fuel → X) → CallLawPivot.Publication O fuel
  | 0,_,_ => none
  | n+1,k,t => if retry (f k (t 0)) then
      (call31 f retry n (k+1) (Fin.tail t)).map (fun z => (z.1.succ,z.2))
    else some (0,f k (t 0))
```

## ComposeTerminal31P.callLaw31

Source: `lean/ComposeTerminal31P.lean:187`

```lean
def callLaw31 {O : Type} [Fintype O] (w : Nat → O → ℚ) (retry : O → Prop) :
    (fuel k : Nat) → CallLawPivot.Publication O fuel → ℚ
  | 0,_,none => 1
  | 0,_,some z => Fin.elim0 z.1
  | n+1,k,none => rho (w k) retry * callLaw31 w retry n (k+1) none
  | n+1,k,some (i,o) => Fin.cases (if retry o then 0 else w k o)
      (fun j => rho (w k) retry * callLaw31 w retry n (k+1) (some (j,o))) i
```

## ComposeTerminal31P.Observation31

Source: `lean/ComposeTerminal31P.lean:432`

```lean
abbrev Observation31 (Pi : Type) := Terminal21 ⊕ CallLawPivot.Publication Pi K
```

## ComposeTerminal31P.modelOutput31

Source: `lean/ComposeTerminal31P.lean:434`

```lean
def modelOutput31 {Pi : Type} : CallLawPivot.Publication (Outcome31 Pi) K → Observation31 Pi
  | none => .inr none
  | some (_, .inl tag) => .inl tag
  | some (_, .inr none) => .inr none
  | some (i, .inr (some p)) => .inr (some (i,p))
```

## CallLawPivot.Publication

Source: `lean/CallLawPivot.lean:16`

```lean
abbrev Publication (O : Type*) (K : ℕ) := Option (Fin K × O)
```

## CallLawPivot.K

Source: `lean/CallLawPivot.lean:17`

```lean
def K : ℕ := 8
```

## CausalPublication8.PublishedRecord8

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:15`

```lean
structure PublishedRecord8 where
  row : Nat
  payload : Bytes
```

## CausalPublication8.OpenedLeaf8

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:19`

```lean
structure OpenedLeaf8 where
  tag : Fin 256
  payload : Bytes
  salt : State
  digest : State
```

## CausalPublication8.TreeOpening8

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:25`

```lean
structure TreeOpening8 where
  tree : Tree
  position : Nat
  leaf : OpenedLeaf8
  siblings : List State
```

## CausalPublication8.QueryOpening8

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:31`

```lean
structure QueryOpening8 where
  query : Nat
  c1 : TreeOpening8
  c2 : TreeOpening8
  folded : TreeOpening8
```

## CausalPublication8.Publication

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:37`

```lean
structure Publication where
  roots : State × State × State
  records : List PublishedRecord8
  queries : List Nat
  openings : List QueryOpening8
```

## CausalPublication8.Serializer8

Source: `evidence/pv-pmodel-20261118/causal/CausalPublication8.lean:44`

```lean
abbrev Serializer8 := Publication → Bytes
```

## ComposeReplayXd.publishX

Source: `lean/ComposeReplayXd.lean:43`

```lean
def publishX {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (pv nonce : State)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : Pi × List (Bytes × State) :=
  let tc := tcReader40 (guarded33 s store) cu.1
  let tree := trAt50 s store tr
  let p := pubOf50 g rep ext (decodePublic40 tc).queries tree (injectU cu.2.1 + cu.2.2.2)
  (publish0 p, replayLogX s.publicInput p s.variant pv nonce tc tree)
```

## ComposeReplayXc.parentReadsX

Source: `lean/ComposeReplayXc.lean:17`

```lean
def parentReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) : Nat → Nat → State → List State → List (Bytes × State)
  | _, _, _, [] => []
  | level, pos, current, sibling :: rest =>
    let answer := tr block (base + PModel.offset treeHeightX (level+1) + pos/2)
    (frameAddress x (if pos % 2 = 0 then .node current sibling else .node sibling current), answer) ::
      parentReadsX x tr block base (level+1) (pos/2) answer rest
```

## ComposeReplayXc.pathReadsX

Source: `lean/ComposeReplayXc.lean:25`

```lean
def pathReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (p : TreeOpening8) : List (Bytes × State) :=
  (frameAddress x (.leaf p.leaf.tag p.leaf.payload p.leaf.salt), p.leaf.digest) ::
    parentReadsX x tr block base 0 p.position p.leaf.digest p.siblings
```

## ComposeReplayXc.queryPathsX

Source: `lean/ComposeReplayXc.lean:30`

```lean
def queryPathsX (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (q : QueryOpening8) : List (Bytes × State) :=
  pathReadsX x tr .prefixTranscript 0 q.c1 ++
  pathReadsX x tr .prefixTranscript (2*2^18+6) q.c2 ++
  pathReadsX x tr .opening (10+2*2^18) q.folded
```

## ComposeReplayXc.forestReadsX

Source: `lean/ComposeReplayXc.lean:36`

```lean
def forestReadsX (x : AspisRR.Public) (tr : Block33 → Nat → State) (p : Publication) : List (Bytes × State) :=
  p.openings.flatMap (queryPathsX x tr)
```

## ComposeReplayXc.headReadsX

Source: `lean/ComposeReplayXc.lean:39`

```lean
def headReadsX (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tr : Block33 → Nat → State) : List (Bytes × State) :=
  let pre := tr .precommit 0
  [((ExtraFrame.precommit x.pubBytes variant pv nonce).address, pre),
   ((ExtraFrame.attemptBinding pre pv nonce).address, tr .sourceBinding 1)]
```

## ComposeReplayXc.replayLogX

Source: `lean/ComposeReplayXc.lean:47`

```lean
def replayLogX (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tc : Reader40) (tr : Block33 → Nat → State) : List (Bytes × State) :=
  transcriptLogX x p tc ++ leafReads10 x ⟨p, transcriptAnswersX tc⟩ ++ forestReadsX x tr p ++
    headReadsX x variant pv nonce tr
```

## ComposeReadback50cP.pubOf50

Source: `lean/ComposeReadback50cP.lean:47`

```lean
def pubOf50 (qs : List Nat) (tr : Block33 → Nat → State) (Dd : Full F E 10 64 22) : PVSim.Causal.Publication :=
  ⟨(tr .prefixTranscript (PModel.offset 18 18 + 0),
    tr .prefixTranscript (2*2^18+6+(PModel.offset 18 18 + 0)),
    tr .opening (10+2*2^18+(PModel.offset 18 18 + 0))),
   recordsOf50 g rep ext Dd (tr .opening (10+2*2^18+(PModel.offset 18 18 + 0))),
   qs, openingsOf50 rep ext qs tr Dd⟩
```

## ComposeReadback50cP.publish50

Source: `lean/ComposeReadback50cP.lean:56`

```lean
def publish50 {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : Pi :=
  publish0 (pubOf50 g rep ext (decodePublic40 (tcReader40 (guarded33 s store) cu.1)).queries
    (trAt50 s store tr) (injectU cu.2.1 + cu.2.2.2))
```

## AspisPrivacyCertificate62u3.nativeEmitX62

Source: `lean/AspisPrivacyCertificate62u3.lean:19`

```lean
def nativeEmitX62 {C D Pi : Type} (s : CallInputs21 C D) (publish0 : Publication → Pi)
    (H : Hash) (r : Trace62 × CallResult21) : Observation31 (Pi × List (Bytes × State)) :=
  match r.2.outcome with
  | .terminal tag => .inl tag
  | .published k p => if hk : k < CallLawPivot.K then
      .inr (some (⟨k,hk⟩,(publish0 p,
        replayLogX s.publicInput p s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
          (nativeReader62 r.1 k) (nativeReader62 r.1 k)))) else .inr none
  | _ => .inr none
```

## SpecAttempt.Public

Source: `lean/SpecAttempt.lean:15`

```lean
structure Public (F E Ch : Type*) [Field F] [Field E] (n m nq : ℕ) where
  order : Fin (4*(4*m)) ≃ (Fin n → Bool)
  first : Fin 56 → Fin (4*(4*m))
  inactive : Finset (Fin n → Bool)
  alpha : Fin n → F
  shift : Fin 2 → List F → List F
  zx : Fin 2 → F
  zy : Fin 2 → F
  embedding : F →+* E
  gamma : E
  kappa : E
  alpha0 : E
  alpha1 : E
  node : ℕ → E
  queries : Fin nq → ℕ
  cx : Fin nq → F
  cy : Fin nq → F
  lx : Fin nq → E
  ly : Fin nq → E
  nodes : Fin 28 → F
  w : Fin 29 → List F → F
  challenge : Ch
  eta : F
```

## SpecAttemptPivot.geo

Source: `lean/SpecAttemptPivot.lean:42`

```lean
def geo : Prop :=
  pivot ∉ c.inactive ∧
  (∀ i s, c.node (4*(c.queries i/4)+s.val) =
    (![c.lx i,-c.lx i,-c.ly i,c.ly i] : Vec E 4) s) ∧
  (∀ i, cheb (c.embedding (c.cx i)) = c.node (c.queries i)) ∧
  (∀ i, c.lx i*c.lx i+c.ly i*c.ly i=1) ∧
  (∀ i, c.embedding (c.cx i) ≠ 0) ∧ (∀ i, c.embedding (c.cy i) ≠ 0) ∧
  (∀ i, c.lx i ≠ 0) ∧ (∀ i, c.ly i ≠ 0) ∧
  (∀ i, cheb (c.lx i) ≠ 0) ∧ (2:E) ≠ 0 ∧ (4:E) ≠ 0 ∧
  Function.Injective c.nodes
```

## SpecAttemptPivot.boundaryValid

Source: `lean/SpecAttemptPivot.lean:71`

```lean
def boundaryValid (T : Columns F n) : Prop :=
  ∀ (a : A) (b : B), cube n (fun x => terminal
    ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
      (sourceColumns pivot c.inactive aSource bSource T a b))).1) x c.challenge) = 0
```

## SpecAttemptPivot.terminalDegree

Source: `lean/SpecAttemptPivot.lean:82`

```lean
def terminalDegree : Prop := ∀ (C : Columns F n),
  Degree27 n c.alpha (oracle c.w (extraCoefficients c.order c.first) c.shift
    terminal c.challenge c.eta C)
```

## TypedSpecPivot.typedColumns

Source: `lean/TypedSpecPivot.lean:19`

```lean
def typedColumns (base : Subfield F) : AddSubgroup (Columns F n) where
  carrier := {C | ∀ l : Fin 29, l.val < 26 → ∀ x, C l x ∈ base}
  zero_mem' := by intro l hl x; exact base.zero_mem
  add_mem' := by intro C D hC hD l hl x; exact base.add_mem (hC l hl x) (hD l hl x)
  neg_mem' := by intro C hC l hl x; exact base.neg_mem (hC l hl x)
```

## TypedSpecPivot.geoBase

Source: `lean/TypedSpecPivot.lean:36`

```lean
def geoBase : Prop := ∀ i s j, openingWeight c i s j ∈ base
```

## TypedSpecPivot.UT

Source: `lean/TypedSpecPivot.lean:88`

```lean
def UT : AddSubgroup (URecord F nq) := (typedColumns base).map (sU pivot c)
```

## TypedSpecPivot.sMT

Source: `lean/TypedSpecPivot.lean:92`

```lean
def sMT : B →+ UT pivot base c where
  toFun b := ⟨sU pivot c (bSource b), ⟨bSource b, bTyped b, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change sU pivot c (bSource 0) = 0
    rw [map_zero, map_zero]
  map_add' b d := by
    apply Subtype.ext
    change sU pivot c (bSource (b+d)) = sU pivot c (bSource b) + sU pivot c (bSource d)
    rw [map_add, map_add]
```

## TypedSpecPivot.VPT

Source: `lean/TypedSpecPivot.lean:125`

```lean
def VPT := (sVP pivot c).prod ((typingA (E:=E) (n:=n) (m:=m) (nq:=nq) base).comp
  (AddMonoidHom.snd (Chart F n) (Full F E n m nq)))
```

## TypedSpecPivot.rhsT

Source: `lean/TypedSpecPivot.lean:128`

```lean
def rhsT (u : UT pivot base c) := (sRhs pivot terminal c (rangeIn pivot base c u),
  (0 : Fin nq → Fin 4 → Fin 10 → F ⧸ base.toAddSubgroup))
```

## TypedSpecPivot.specPassT

Source: `lean/TypedSpecPivot.lean:131`

```lean
def specPassT : Prop := Function.Surjective (sE pivot aSource c) ∧
  Function.Surjective (sMT pivot base bSource c bTyped) ∧
  endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) ∧ geo pivot c ∧ geoBase base c
```

## TypedSpecPivot.supportT

Source: `lean/TypedSpecPivot.lean:218`

```lean
def supportT := (Finset.univ : Finset (UT pivot base c × V F E n m nq)).filter
  (fun y => VPT pivot base c y.2 = rhsT pivot base terminal c y.1)
```

## TypedSpecPivot.publishT

Source: `lean/TypedSpecPivot.lean:264`

```lean
def publishT (i : C) (y : UT pivot base (issued i) × V F E n m nq) :
    Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) :=
  some (i, (y.1.val,y.2))
```

## TypedAssemblyPivot.publicLawT

Source: `lean/TypedAssemblyPivot.lean:29`

```lean
def publicLawT (wc : C → ℚ)
    (o : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i : C, wc i * if specPassT pivot base aSource bSource (issued i) bTyped then
    (∑ y ∈ supportT pivot base terminal (issued i), if publishT pivot base issued i y = o then (1:ℚ) else 0) /
      (supportT pivot base terminal (issued i)).card
    else if none = o then 1 else 0
```

## EndRecord.endGuard

Source: `lean/EndRecord.lean:318`

```lean
def endGuard {A H X Q : Type*} [AddCommGroup A] [AddCommGroup H]
    [AddCommGroup X] [AddCommGroup Q] (E : A →+ H) (Lz : A →+ X)
    (Vpub : (H × X) →+ Q) : Prop :=
  E.ker.map Lz = Vpub.ker.comap (laterIn (H := H))
```

## EarlyRows.Columns

Source: `lean/EarlyRows.lean:17`

```lean
abbrev Columns (F : Type*) (n : ℕ) := Fin 29 → Column F n
```

## EarlyRows.cube

Source: `lean/EarlyRows.lean:76`

```lean
def cube : ℕ → (List F → F) → F
  | 0, f => f []
  | n+1, f => cube n (fun s => f (0::s)) + cube n (fun s => f (1::s))
```

## EarlyRows.Degree27

Source: `lean/EarlyRows.lean:574`

```lean
def Degree27 : (n : ℕ) → (Fin n → F) → (List F → F) → Prop
  | 0, _, _ => True
  | n+1, alpha, O =>
    (∃ p : Polynomial F, p.natDegree < 28 ∧
      ∀ X, p.eval X = cube n (fun s => O (X::s))) ∧
    Degree27 n (fun i => alpha i.succ) (fun s => O (alpha 0::s))
```

## ComposeFinalWa.validCov

Source: `lean/ComposeFinalWa.lean:36`

```lean
def validCov (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, cov → helperClear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)
```

## ComposeStopV.CovPrefix37

Source: `lean/ComposeStopV.lean:42`

```lean
def CovPrefix37 : Prop :=
  (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
  (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)
```

## ComposeStop45P.fibre45

Source: `lean/ComposeStop45P.lean:116`

```lean
def fibre45 : ℕ := (256^32 - 1) / 2147483647^4 + 1
```

## ComposeStop45P.poleTC45

Source: `lean/ComposeStop45P.lean:335`

```lean
def poleTC45 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) : Prop :=
  ¬ helperClear23 pre index variant (rep (lambda40 (tcReader40 (guarded33 s store) x)))
    (rep (chi40 (tcReader40 (guarded33 s store) x)))
```

## ComposeArithmetic23P.helperClear23

Source: `lean/ComposeArithmetic23P.lean:569`

```lean
def helperClear23 (lambda chi : F) : Prop :=
  ∀ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) →
    let row := TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val,by omega⟩ r)
      (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant
    (∀ k, row.producerWeights k ≠ 0 → chi ≠ row.producerValues k) ∧
    (∀ k, row.consumerWeights k ≠ 0 → chi ≠ row.consumerValues k)
```

## ComposeArithmetic23P.helper23

Source: `lean/ComposeArithmetic23P.lean:576`

```lean
def helper23 : Semantic.Helper := fun lambda chi =>
  if helperClear23 pre index variant (rep lambda) (rep chi) then
    .ok (List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))))
  else .error .activePole
```

## ComposeArithmetic23P.padding23

Source: `lean/ComposeArithmetic23P.lean:582`

```lean
def padding23 : Padding21 := fun r =>
  { active := fun k => decide (layout.phys k ∉ allInactive pivot g)
    values := fun k => rep.symm (balanceColumnsAt pivot g.inactive
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (readyPair23 pivot g base layout words tower r).2) 26 (layout.phys k)) }
```

## ComposeFinal52bP.GeoPoint52

Source: `lean/ComposeFinal52bP.lean:142`

```lean
def GeoPoint52 (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (queryPoint : Nat → F × F) : Prop :=
  ∀ n : Nat, n < 2^18 → ∀ (s : Fin 4) (j : Fin (4*(4*64))),
    fibreL (queryPoint n).1 (queryPoint n).2 (coefficient g.order (Pi.single (g.order j) 1)) s ∈ base
```

## ComposeFinal52bP.ChartPoint52

Source: `lean/ComposeFinal52bP.lean:148`

```lean
def ChartPoint52 (domain queryPoint : Nat → F × F) : Prop :=
  ∀ n : Nat, n < 2^18 → ∀ k : Fin 4, domain (4*n+k.val) = fibrePoint24 (queryPoint n).1 (queryPoint n).2 k
```

## ComposeFinal53.FamilyInactiveFacts

Source: `lean/ComposeFinal53.lean:32`

```lean
structure FamilyInactiveFacts (pv : Fin 10 → Bool) (Iss Code : Finset (Fin 10 → Bool)) : Prop where
  pv_notin : pv ∉ Iss
  insert_pv : insert pv Iss = Code
```

## TraceModelP.PublicShape

Source: `lean/TraceModelP.lean:84`

```lean
structure PublicShape : Prop where
  lastInactive : lastRow ∈ allInactive pivot c
```

## TraceReadsP.SelectedShape

Source: `lean/TraceReadsP.lean:211`

```lean
structure SelectedShape : Prop extends TraceModelP.PublicShape pivot c where
  shiftedPoint : ∀ b p, claimPoints c.shift (MaskValidity2.point (physicalRow b)) p =
    (MaskValidity2.point (physicalRow (shifted b p)) : List F)
```

## TraceReadsP.TerminalShape

Source: `lean/TraceReadsP.lean:393`

```lean
structure TerminalShape : Prop extends SelectedShape pivot c where
  inactiveCopy : ∀ b, physicalRow b∈allInactive pivot c → ¬ R0P.CopyActiveRow b
```

## ComposeArithmetic18P.CanonicalWords18

Source: `lean/ComposeArithmetic18P.lean:107`

```lean
structure CanonicalWords18 where
  decode : SerialSampler.FieldValue ≃ₑ base
  value : ∀ w, (decode w : F) = (w.val : F)
```

## LinkModel.TowerBasis

Source: `lean/LinkModel.lean:16`

```lean
structure TowerBasis {F : Type*} [Field F] (base : Subfield F) where
  coords : F ≃+ (Fin 4 → base)
  base_linear : ∀ (a : base) x i, coords ((a : F) * x) i = a * coords x i
  basis : Fin 4 → F
  reconstruct : ∀ x, x = ∑ i, (coords x i : F) * basis i
  embedded : ∀ (a : base) i, coords (a : F) i = if i = 0 then a else 0
  basis_zero : basis 0 = 1

/- A cheap product model for the tower laws. It is a ring, not a field,
so is deliberately not an instance of TowerBasis over a Subfield. -/
```

## SatWallet.walletNu

Source: `evidence/satisfier-20261127/lean/SatWallet.lean:16`

```lean
def walletNu (_ : CoinCoord50) (b : State) : ℚ := uniform b
```

## SatWallet.walletMu

Source: `evidence/satisfier-20261127/lean/SatWallet.lean:18`

```lean
def walletMu (pc : PC50) : ℚ := ∏ cn, walletNu cn (pc cn)
```

## SatCall.earlyResult

Source: `evidence/satisfier-20261127/lean/SatCall.lean:38`

```lean
def earlyResult (alpha : List Q4) : Aeneas.Std.Result Bool := do
  let b ← prover.extra_mask_full_rank (nativeQ (alpha.getD 8 PVSim.Semantic.zero))
    (nativeQ (alpha.getD 9 PVSim.Semantic.zero))
  if !b then Aeneas.Std.Result.ok false else
    let t ← prover.trace_guard_early16 (nativeAlpha alpha)
    if !t then Aeneas.Std.Result.ok false else prover.guard3.round_guard3 (nativeAlpha alpha)
```

## SatCall.earlyGuard

Source: `evidence/satisfier-20261127/lean/SatCall.lean:45`

```lean
def earlyGuard (alpha : List Q4) : Bool :=
  decide (alpha.length = 10 ∧ earlyResult alpha = Aeneas.Std.Result.ok true)
```

## SatCall.traceResult

Source: `evidence/satisfier-20261127/lean/SatCall.lean:48`

```lean
def traceResult (c : PublicChallenges7) : Aeneas.Std.Result Bool := do
  let r ← weights.Weights.new .S2 (nativeAlpha c.alpha) (nativePoints c)
  match r with
  | .Ok w =>
    let r ← prover.trace_guard w (nativeAlpha c.alpha) (nativeQueries c.queries)
    match r with
    | .Ok _ => Aeneas.Std.Result.ok true
    | .Err _ => Aeneas.Std.Result.ok false
  | .Err _ => Aeneas.Std.Result.ok false
```

## SatCall.traceGuard

Source: `evidence/satisfier-20261127/lean/SatCall.lean:58`

```lean
def traceGuard (c : PublicChallenges7) : Bool :=
  decide (c.alpha.length = 10 ∧ c.queries.length = 22 ∧
    (∀ q ∈ c.queries, q < 2^18) ∧ traceResult c = Aeneas.Std.Result.ok true)
```

## SatCall.guard4Result

Source: `evidence/satisfier-20261127/lean/SatCall.lean:63`

```lean
def guard4Result (c : PublicChallenges7) : Aeneas.Std.Result Bool := do
  let r ← weights.Weights.new .S2 (nativeAlpha c.alpha) (nativePoints c)
  match r with
  | .Ok w =>
    let wr ← weights.Weights.materialize w (nativeE c.kappa)
    match wr with
    | .Ok ws =>
      prover.guard4.check w (nativeAlpha c.alpha) (alloc.vec.Vec.deref ws) (nativeE c.gamma)
        (nativeE c.alpha0) (nativeE c.alpha1) (nativeQueries c.queries)
    | .Err _ => Aeneas.Std.Result.ok false
  | .Err _ => Aeneas.Std.Result.ok false
```

## SatCall.guard4

Source: `evidence/satisfier-20261127/lean/SatCall.lean:75`

```lean
def guard4 (c : PublicChallenges7) : Bool :=
  decide (c.alpha.length = 10 ∧ c.queries.length = 22 ∧
    (∀ q ∈ c.queries, q < 2^18) ∧ guard4Result c = Aeneas.Std.Result.ok true)
```

## SatCall.data

Source: `evidence/satisfier-20261127/lean/SatCall.lean:89`

```lean
def data (_ : Nat) : AttemptData where
  variant := 2
  witness := witnessBytes
  coins := (fun _ => 1, fun _ => (fun _ => 1, fun _ => 1))
  encoder := encoderC123 Native.pivot Native.g base paymentLayout words tower rep
    pre 0 .privateTransfer Native.domain
  available := fun _ => true
  store := initialStore
```

## SatCall.call

Source: `evidence/satisfier-20261127/lean/SatCall.lean:98`

```lean
def call : CallInputs21 (ArithmeticColumns23 F) (PTOP.EarlyRows.Columns F 10) :=
  I52 Native.pivot Native.g base paymentLayout words tower ext pre 0 .privateTransfer
    terminal data publicInput initialHistory Native.domain Native.queryPoint Native.foldPoint
    earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
```

## SatClosePayment.BankCells

Source: `evidence/satisfier-20261127/lean/SatClosePayment.lean:22`

```lean
def BankCells (cc : I1.Compilation) : Prop :=
  ∀ i r, i < 16 → r < 1024 →
    (I2.bankWord9 cc i r).val = (PTOP.Satisfier.Payment.columns.getD i []).getD r 0
```

## SatClosePayment.PaymentBank

Source: `evidence/satisfier-20261127/lean/SatClosePayment.lean:26`

```lean
structure PaymentBank (cc : I1.Compilation) : Prop where
  cells : BankCells cc
  facts : BankFacts cc PTOP.Satisfier.Payment.semanticPublic
```

## SatPayment.publicBytes

Source: `evidence/satisfier-20261127/lean/SatPayment.lean:71`

```lean
def publicBytes : Bytes := publicNats.map (fun n : Nat => (⟨n % 256, Nat.mod_lt _ (by decide)⟩ : AspisV8R19.DuplexFrames.Byte))

attribute [local irreducible] publicBytes
```

## SatPayment.publicInput

Source: `evidence/satisfier-20261127/lean/SatPayment.lean:84`

```lean
def publicInput : AspisRR.Public :=
  ⟨publicBytes, by
    rw [publicBytes_length]
    change 75 + 1520 ≤ 131072
    omega, 2⟩
```

## SatPayment.rowIndex

Source: `evidence/satisfier-20261127/lean/SatPayment.lean:107`

```lean
def rowIndex (r : Fin 10 → Bool) : Nat :=
  ∑ i : Fin 10, if r i then 2^(9-i.val) else 0
```

## SatPayment.pre

Source: `evidence/satisfier-20261127/lean/SatPayment.lean:111`

```lean
def pre : Columns PTOP.Satisfier.F 10 := fun l r =>
  if l.val < 16 then ((columns.getD l.val []).getD (rowIndex r) 0 : PTOP.Satisfier.F) else 0
```

## SatFields.F

Source: `evidence/satisfier-20261127/lean/SatFields.lean:9`

```lean
abbrev F := QM31Exact
```

## SatFields.E

Source: `evidence/satisfier-20261127/lean/SatFields.lean:10`

```lean
abbrev E := FieldInstance54.WideE
```

## SatFields.base

Source: `evidence/satisfier-20261127/lean/SatFields.lean:12`

```lean
def base : Subfield F := FieldInstanceVb.baseF
```

## SatFields.words

Source: `evidence/satisfier-20261127/lean/SatFields.lean:13`

```lean
def words : ComposeArithmetic18P.CanonicalWords18 base := FieldInstanceVb.words54
```

## SatFields.tower

Source: `evidence/satisfier-20261127/lean/SatFields.lean:14`

```lean
def tower : LinkModel.TowerBasis base := FieldInstanceVb.tower54
```

## SatFields.ext

Source: `evidence/satisfier-20261127/lean/SatFields.lean:15`

```lean
def ext : _root_.Equiv PVSim.Causal.E5 E := FieldInstanceVb.ext54
```

## SatBoundHundred.real_payment_privacy_100

Source: `evidence/satisfier-20261127/lean/SatBoundHundred.lean:18`

```lean
def real_payment_privacy_100 (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 call initialStore (fun _ => ())) R Q1 Q2) :=
  le_trans (real_payment_privacy platform std trailing d)
    (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 Q1 Q2 0 (by norm_num))
```

## SatBoundReal.real_payment_privacy

Source: `evidence/satisfier-20261127/lean/SatBoundReal.lean:22`

```lean
def real_payment_privacy (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : PTOP.PrivacyGame.Chain.TwoPhase
      ↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.Obs62 call initialStore (fun _ => ())) R Q1 Q2) :=
  PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps PTOP.Satisfier.Native.pivot
    PTOP.Satisfier.Native.g PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.ext PTOP.Satisfier.tower
    pre 0 .privateTransfer terminal PTOP.Satisfier.allocateWeights PTOP.Satisfier.allocateEvaluation
    data publicInput initialHistory PTOP.Satisfier.Native.domain PTOP.Satisfier.Native.queryPoint
    PTOP.Satisfier.Native.foldPoint earlyGuard traceGuard guard4
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.1 PTOP.Satisfier.Native.code (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.1 initialStore call
    (privacy_one_spend_inhabited platform std trailing).1.1.1.2 (fun _ => ()) (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.2.1 (privacy_one_spend_inhabited platform std trailing).2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.2 (privacy_one_spend_inhabited platform std trailing).1.1.2.2 (privacy_one_spend_inhabited platform std trailing).2.2
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1 (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    d PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 0 le_rfl
```

## SatEpsFinal.privacy_one_spend_final_eps

Source: `evidence/satisfier-20261127/lean/SatEpsFinal.lean:66`

```lean
theorem privacy_one_spend_final_eps {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10))
    (instance_added : s = T52e)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c))
    (valid : ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store)
      (CovPrefix37 (withCoins50 s pc.2) store) (fun tc => ¬ poleTC45 (withCoins50 s pc.2) store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store))
    (nodes_distinct_added : Function.Injective g.nodes)
    (helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat))))
    (material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (canonicalRep22 base words tower z.2.lambda)
      (canonicalRep22 base words tower z.2.chi) →
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z))
    (padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i) = 0)
    (padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i)) = 0)
    (weights_total : ∀ m k, allocateWeights m k = true)
    (evaluation_total : ∀ q, allocateEvaluation q = true)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- ADDED pole charge, any nonnegative rational; the checked-cut mass is proved zero below
    (epsPole : ℚ) (hEps : 0 ≤ epsPole)
 :
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28427056) mu)
      (fun v => nativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190
```

## SatCloseFinal.privacy_one_spend_inhabited

Source: `evidence/satisfier-20261127/lean/SatCloseFinal.lean:28`

```lean
theorem privacy_one_spend_inhabited (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov) :
  (((
  (
    PTOP.TraceReadsP.TerminalShape Native.pivot Native.g ∧
    PTOP.ComposeFinal53.FamilyInactiveFacts Native.pivot Native.g.inactive Native.code ∧
    Native.code.card = 810 ∧
    PVSim.Causal.sourcePublicCheck Payment.publicInput = true ∧
    (∀ x, Native.g.w 26 x = 0) ∧
    Payment.pre ∈ PTOP.TypedSpecPivot.typedColumns base ∧
    PTOP.ComposeFinal52P.GeoPoint52 Native.g base Native.queryPoint ∧
    PTOP.ComposeFinal52P.ChartPoint52 Native.domain Native.queryPoint ∧
    Function.Injective Native.g.nodes ∧
    (∀ (ready : PVSim.Causal.Ready21) i,
      (padding23 Native.pivot Native.g base paymentLayout words tower
        (canonicalRep22 base words tower) ready).active i = true →
      canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i) = 0) ∧
    (∀ ready : PVSim.Causal.Ready21,
      (∑ i, canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i)) = 0) ∧
    (∀ m k, allocateWeights m k = true) ∧
    (∀ q, allocateEvaluation q = true) ∧
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 walletMu 190 walletNu) ∧
  Payment.call = I52 Native.pivot Native.g base paymentLayout words tower ext Payment.pre 0 .privateTransfer
    Payment.terminal Payment.data Payment.publicInput Payment.initialHistory
    Native.domain Native.queryPoint Native.foldPoint Payment.earlyGuard Payment.traceGuard Payment.guard4
    allocateWeights allocateEvaluation) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50, ∀ c,
    PTOP.TypedSpecPivot.specPassT Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c)
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g)) →
    terminalDegree terminal (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
      (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore c)) ∧
  ( ∀ (mat : Material4) (alpha : Fin 10 → F),
    Degree27 10 alpha (oracle23 Native.g rep terminal
      (arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
        pre 0 .privateTransfer (restrictMaterial21 mat))))) ∧
  (∀ lambda chi, helperClear23 pre 0 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 0 .privateTransfer lambda chi r = 0)) ∧
  ( ∀ pc : (↥(PTOP.AspisPrivacyCertificate57cP.AD57 call initialStore) →
      AspisV8R19.SourceDuplexStep.State) × PTOP.AspisPrivacyCertificate50P.PC50,
    PTOP.ComposeFinalW.validCov Native.pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      terminal
      (PTOP.ConcreteSources2Pivot.bTyped Native.pivot Native.g base
        (PTOP.TraceModelP.elig Native.pivot Native.g) (PTOP.TraceModelP.depR Native.pivot Native.g))
      (issued42 Native.g rep ext Native.queryPoint Native.foldPoint
        (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore)
      (PTOP.ComposeStopV.CovPrefix37 (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2) initialStore)
      (fun tc => ¬ PTOP.ComposeStop45P.poleTC45 (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2)
        initialStore rep pre 0 .privateTransfer tc)
      (PTOP.ComposeInstance42P.W42 Native.pivot Native.g rep ext pre 0 .privateTransfer
        Native.queryPoint Native.foldPoint (PTOP.AspisPrivacyCertificate50P.withCoins50 call pc.2)
        initialStore)) ∧
  ( ∀ mat : Material4,
    let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
      pre 0 .privateTransfer (restrictMaterial21 mat)
    helperClear23 pre 0 .privateTransfer (rep z.2.lambda) (rep z.2.chi) →
    row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 =
      cube 10 (oracle23 Native.g rep terminal z))
```
