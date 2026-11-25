import ComposeStaged32P
/- Pass 36 pivot port of lean/ComposeFactor33.lean (sha256 25ee07bf01e755f7): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Source occurrence labels. Labels are allocated before the corresponding
answer. Cache hits do not allocate a first-touch label. The block coordinate
below retains source provenance; `site33` records a kind/index projection from
that provenance. In particular exposure is never part of a label. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFactor33P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain CallLawPivot
open ComposeArithmetic22P ComposeArithmetic27P ComposeObligations26P ComposeSplit28P ComposeMemo29P
open ComposeCollision30P ComposeTerminal31P ComposeStaged32P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Source order, not the chronological start position of an attempt. -/
inductive Block33 where
  | statement | precommit | maskSeed | maskStream | sourceBinding | dSeed
  | dStream | c1Salts | c2Salts | prefixTranscript | arithmetic | opening
  deriving DecidableEq

abbrev Occurrence33 := Nat × Block33 × Nat
abbrev Code33 (O : Type) := Program (Occurrence33 × Bytes) State O

/-- The semantic table's kind/index information. Internal nodes use the
level-order ordinal; leaves precede the internal-node ordinal in each builder.
All Nat indices are symbolic: no concrete tree or stream is evaluated here. -/
inductive Site33 where
  | statement | precommit | maskSeed | maskBlock (i : Nat)
  | sourceSeed | poolBinding | dSeed | dBlock (i : Nat)
  | salt (tree i : Nat) | leaf (tree i : Nat) | internal (tree i : Nat)
  | semanticStart | semantic (row phase : Nat)
  | openingStart | opening (row phase : Nat)
  | queryAbsorb | queryPair (block phase : Nat)
  deriving DecidableEq

def treeSite33 (tree i : Nat) : Site33 :=
  if i < 2^18 then .leaf tree i else .internal tree (i-2^18)

def saltSite33 (tree i : Nat) : Site33 :=
  if i % 2 = 0 then .poolBinding else .salt tree (i/2)

def prefixSite33 (i : Nat) : Site33 :=
  if i < 2*2^18-1 then treeSite33 0 i else
  if i = 2*2^18-1 then .semanticStart else
  if i < 2*2^18+6 then .semantic ((i-2*2^18)/3) ((i-2*2^18)%3) else
  if i < 4*2^18+5 then treeSite33 1 (i-(2*2^18+6)) else
    .semantic (2+(i-(4*2^18+5))/3) ((i-(4*2^18+5))%3)

def openingSite33 (i : Nat) : Site33 :=
  if i = 0 then .openingStart else
  if i < 10 then .opening (27+(i-1)/3) ((i-1)%3) else
  if i < 10+2*2^18 then saltSite33 2 (i-10) else
  if i < 9+4*2^18 then treeSite33 2 (i-(10+2*2^18)) else
  if i < 12+4*2^18 then .opening 30 (i-(9+4*2^18)) else
  if i = 12+4*2^18 then .queryAbsorb else
  if i < 29+4*2^18 then .queryPair ((i-(13+4*2^18))/2) ((i-(13+4*2^18))%2) else
    .opening 32 (i-(29+4*2^18))

def site33 (b : Block33) (i : Nat) : Site33 :=
  match b with
  | .statement => .statement
  | .precommit => .precommit
  | .maskSeed => .maskSeed
  | .maskStream => .maskBlock i
  | .sourceBinding => if i = 0 then .sourceSeed else .poolBinding
  | .dSeed => .dSeed
  | .dStream => .dBlock i
  | .c1Salts => saltSite33 0 i
  | .c2Salts => saltSite33 1 i
  | .prefixTranscript => prefixSite33 i
  | .arithmetic => .semantic (15+i/3) (i%3)
  | .opening => openingSite33 i

def erase33 {O : Type} : Code33 O → Program Bytes State O
  | .done o => .done o
  | .ask ra k => .ask ra.2 (fun v => erase33 (k v))

def mark33 {O : Type} (attempt : Nat) (block : Block33) :
    Program Bytes State O → Nat → Code33 O
  | .done o,_ => .done o
  | .ask a k,j => .ask ((attempt,block,j),a) (fun v => mark33 attempt block (k v) (j+1))

def record33 {O : Type} : Code33 O → Code33 (List (Bytes × State) × O)
  | .done o => .done ([],o)
  | .ask ra k => .ask ra fun v => bind (record33 (k v)) fun r =>
      .done ((ra.2,v)::r.1,r.2)

theorem erase_bind33 {O Z : Type} (p : Code33 O) (f : O → Code33 Z) :
    erase33 (bind p f) = bind (erase33 p) (fun o => erase33 (f o)) := by
  induction p with
  | done o => rfl
  | ask ra k ih => simp only [AspisV8R19.OracleProgramOps.bind,erase33,ih]

theorem erase_mark33 {O : Type} (a : Nat) (b : Block33)
    (p : Program Bytes State O) (j : Nat) : erase33 (mark33 a b p j) = p := by
  induction p generalizing j with
  | done o => rfl
  | ask addr k ih => simp only [mark33,erase33,ih]

theorem erase_record33 {O : Type} (p : Code33 O) :
    erase33 (record33 p) = record (erase33 p) := by
  induction p with
  | done o => rfl
  | ask ra k ih => simp only [record33,erase33,erase_bind33,ih,record]

theorem askAll_bind33 {O Z : Type} (addrs : List Bytes)
    (g : List State → Program Bytes State O) (f : O → Program Bytes State Z) :
    bind (askAll addrs g) f = askAll addrs (fun vs => bind (g vs) f) := by
  induction addrs generalizing g with
  | nil => rfl
  | cons a addrs ih =>
    simp only [askAll,AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih (fun vs => g (v::vs))

theorem askAll_pure_bind33 {O : Type} (addrs : List Bytes)
    (f : List State → Program Bytes State O) :
    bind (askAll addrs .done) f = askAll addrs f := by
  rw [askAll_bind33]
  rfl

def material33 (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) : Code33 Prelude.Result :=
  let mf := maskFrame c s.root
  bind (mark33 a .maskSeed (askAll [mf.address] .done) 0) fun mv =>
  bind (mark33 a .maskStream (streamCode false (answerAt mv 0) 21375 initial) 0) fun m =>
    match m.value with
    | none => .done ⟨.Rejected .maskExhausted,store,mf :: m.trace⟩
    | some ms =>
      let sf := Prelude.sourceFrame c s.root
      let af := bindingFrame c
      bind (mark33 a .sourceBinding (askAll [sf.address,af.address] .done) 0) fun sv =>
      let df := ExtraFrame.dSeed (answerAt sv 1) (answerAt sv 0)
      bind (mark33 a .dSeed (askAll [df.address] .done) 0) fun dv =>
      bind (mark33 a .dStream (streamCode true (answerAt dv 0) 4096 initial) 0) fun d =>
      let before := mf :: m.trace ++ [sf,af,df] ++ d.trace
      match d.value with
      | none => .done ⟨.Rejected .dExhausted,store,before⟩
      | some ds =>
        bind (mark33 a .c1Salts (saltsCode c s.saltSeed 0x71 (List.range (2^18))) 0) fun c1 =>
        bind (mark33 a .c2Salts (saltsCode c s.saltSeed 0xf1 (List.range (2^18))) 0) fun c2 =>
        .done ⟨.Accepted ⟨eraseEncoder enc w ⟨ms⟩ ds,answerAt c1.1,answerAt c2.1,ms,ds⟩,
          store,before ++ c1.2 ++ c2.2⟩

theorem erase_material33 (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    erase33 (material33 a enc w c s store) = materialCode enc w c s store := by
  unfold material33 materialCode
  simp only [erase_bind33,erase_mark33,askAll_pure_bind33]
  apply congrArg (askAll [(maskFrame c s.root).address])
  funext mv
  apply congrArg (AspisV8R19.OracleProgramOps.bind (streamCode false (answerAt mv 0) 21375 initial))
  funext m
  cases m.value with
  | none => rfl
  | some ms =>
    simp only [erase_bind33,erase_mark33,askAll_pure_bind33]
    apply congrArg (askAll [(sourceFrame c s.root).address,(bindingFrame c).address])
    funext sv
    apply congrArg (askAll [(ExtraFrame.dSeed (answerAt sv 1) (answerAt sv 0)).address])
    funext dv
    apply congrArg (AspisV8R19.OracleProgramOps.bind (streamCode true (answerAt dv 0) 4096 initial))
    funext d
    cases d.value <;> simp only [erase_bind33,erase_mark33,erase33]


def prelude33 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) : Code33 Prelude.Result :=
  match getSecrets coins available with
  | .error os => .done ⟨.Rejected (if os then .entropyOS else .entropyZero),store,[]⟩
  | .ok s =>
    let pf := ExtraFrame.statement st.pub.pubBytes
    bind (mark33 a .statement (askAll [pf.address] .done) 0) fun pv =>
    let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (answerAt pv 0) s.nonce
    bind (mark33 a .precommit (askAll [bf.address] .done) 0) fun bv =>
    let ctx : Context := ⟨answerAt pv 0,answerAt bv 0,s.nonce⟩
    match reserve (answerAt pv 0) s.nonce store with
    | none => .done ⟨.Rejected .reservation,store,[pf,bf]⟩
    | some ns => bind (material33 a enc w ctx s ns) fun r =>
        .done {r with trace := [pf,bf] ++ r.trace}

theorem erase_prelude33 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    erase33 (prelude33 a st w coins enc available store) =
      preludeCode st w coins enc available store := by
  unfold prelude33 preludeCode
  cases getSecrets coins available with
  | error os => rfl
  | ok s =>
    simp only [erase_bind33,erase_mark33,askAll_pure_bind33]
    apply congrArg (askAll [(ExtraFrame.statement st.pub.pubBytes).address])
    funext pv
    apply congrArg (askAll [(ExtraFrame.precommit st.pub.pubBytes st.variant (answerAt pv 0) s.nonce).address])
    funext bv
    cases hr : reserve (answerAt pv 0) s.nonce store <;>
      simp only [hr,erase_bind33,erase_material33,erase33]


def afterPrelude33 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) : Code33 Result6 :=
  bind (record33 (mark33 a .prefixTranscript
    (afterPrelude314m d x h helper padding enc mask r) 0)) fun q3 =>
  let p3 := (r.1 ++ q3.1,q3.2)
  bind (record33 (mark33 a .arithmetic
    (afterPrefix4 a4 d x helper padding enc mask p3) 0)) fun q4 =>
  let p4 := (p3.1 ++ q4.1,q4.2)
  mark33 a .opening (afterPrefix6 a5 d x helper padding enc mask p4) 0

theorem erase_afterPrelude33 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) :
    erase33 (afterPrelude33 a d x h helper padding enc mask a4 a5 r) =
      afterPrelude614m d x h helper padding enc mask a4 a5 r := by
  simp only [afterPrelude33,afterPrelude614m,erase_bind33,erase_record33,erase_mark33]

def attempt33 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) : Code33 AttemptResult21 :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  bind (record33 (prelude33 k ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)) fun r =>
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  bind (record33 (afterPrelude33 k d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)) fun q =>
  .done (finishAttempt21 s d pad (r.1 ++ q.1) q.2)

theorem erase_attempt33 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    erase33 (attempt33 s k store) = attemptCode21 s k store := by
  simp only [attempt33,attemptCode21,preludeProgram14m,erase_bind33,erase_record33,
    erase_prelude33,erase_afterPrelude33,erase33]

def call33 {C D : Type} (s : CallInputs21 C D) : Nat → Nat → Store → Code33 CallResult21
  | 0,_,store => .done ⟨store,.exhausted,[]⟩
  | n+1,k,store => bind (record33 (attempt33 s k store)) fun r =>
      match r.2.outcome with
      | .refused _ => bind (call33 s n (k+1) r.2.store) fun tail =>
          .done (prependAttempt21 k r.1 r.2 tail)
      | _ => .done (terminalCall21 k r.1 r.2)

theorem erase_call33 {C D : Type} (s : CallInputs21 C D) (n k : Nat) (store : Store) :
    erase33 (call33 s n k store) = callCode21 s n k store := by
  induction n generalizing k store with
  | zero => rfl
  | succ n ih =>
    simp only [call33,callCode21,erase_bind33,erase_record33,erase_attempt33]
    congr 1
    funext r
    cases r.2.outcome <;> simp only [erase_bind33,erase33,ih]

def guarded33 {C D : Type} (s : CallInputs21 C D) (store : Store) : Code33 CallResult21 :=
  if publicPrecheck21 s then call33 s 8 0 store else .done ⟨store,precheckFailure21 s,[]⟩

theorem erase_guarded33 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    erase33 (guarded33 s store) =
      guardedSourceCall32 s (fun _ => true) (fun _ => true) store := by
  rw [guarded_fallback32]
  unfold guarded33 honestCallGuarded21 honestCall21
  split <;> simp only [erase_call33,erase33]

/-- The residual code and its next occurrence label depend on the received
prefix only. The current answer is not an argument. This applies to the
entire labelled native call, not only to a successful trace. -/
def residual33 {O : Type} : Code33 O → List State → Code33 O
  | p,[] => p
  | .done o,_::_ => .done o
  | .ask _ k,v::vs => residual33 (k v) vs

def nextRole33 {O : Type} (p : Code33 O) (history : List State) : Option Occurrence33 :=
  match residual33 p history with
  | .done _ => none
  | .ask ra _ => some ra.1

theorem preanswer33 {O : Type} (p : Code33 O) (history : List State)
    (ra : Occurrence33 × Bytes) (k : State → Code33 O)
    (reached : residual33 p history = .ask ra k) (u v : State) :
    nextRole33 p history = some ra.1 ∧
      residual33 p (history ++ [u]) = k u ∧
      residual33 p (history ++ [v]) = k v := by
  have append (p : Code33 O) (xs ys : List State) :
      residual33 p (xs ++ ys) = residual33 (residual33 p xs) ys := by
    induction xs generalizing p with
    | nil => cases p <;> rfl
    | cons x xs ih =>
      cases p with
      | done o => cases ys <;> rfl
      | ask ra k => simp only [List.cons_append,residual33,ih]
  simp [nextRole33,reached,append,residual33]

def AllRoles33 {O : Type} (P : Occurrence33 → Prop) : Code33 O → Prop
  | .done _ => True
  | .ask ra k => P ra.1 ∧ ∀ v, AllRoles33 P (k v)

/-- No later occurrence on any answer branch reuses the current occurrence
coordinate. This is stronger than first-touch injectivity. It does not assert
that different occurrences have different byte addresses. -/
def Linear33 {O : Type} : Code33 O → Prop
  | .done _ => True
  | .ask ra k => ∀ v, AllRoles33 (fun r => r ≠ ra.1) (k v) ∧ Linear33 (k v)

theorem all_mono33 {O : Type} {P Q : Occurrence33 → Prop} (p : Code33 O)
    (h : AllRoles33 P p) (pq : ∀ r, P r → Q r) : AllRoles33 Q p := by
  induction p with
  | done _ => trivial
  | ask ra k ih => exact ⟨pq _ h.1,fun v => ih v (h.2 v)⟩

theorem all_bind33 {O Z : Type} (P : Occurrence33 → Prop) (p : Code33 O)
    (f : O → Code33 Z) (hp : AllRoles33 P p) (hf : ∀ o, AllRoles33 P (f o)) :
    AllRoles33 P (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask ra k ih => exact ⟨hp.1,fun v => ih v (hp.2 v)⟩

theorem linear_bind33 {O Z : Type} {P Q : Occurrence33 → Prop}
    (p : Code33 O) (f : O → Code33 Z)
    (hp : Linear33 p) (ap : AllRoles33 P p)
    (hf : ∀ o, Linear33 (f o)) (af : ∀ o, AllRoles33 Q (f o))
    (disjoint : ∀ r s, P r → Q s → s ≠ r) : Linear33 (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask ra k ih =>
    intro v
    exact ⟨all_bind33 _ _ _ (hp v).1 (fun o =>
      all_mono33 _ (af o) (fun s hs => disjoint _ _ ap.1 hs)),
      ih v (hp v).2 (ap.2 v)⟩

theorem all_record33 {O : Type} (P : Occurrence33 → Prop) (p : Code33 O)
    (h : AllRoles33 P p) : AllRoles33 P (record33 p) := by
  induction p with
  | done _ => trivial
  | ask ra k ih =>
    exact ⟨h.1,fun v => all_bind33 _ _ _ (ih v (h.2 v)) (fun _ => trivial)⟩

theorem linear_record33 {O : Type} (p : Code33 O) (h : Linear33 p) : Linear33 (record33 p) := by
  induction p with
  | done _ => trivial
  | ask ra k ih =>
    intro v
    constructor
    · exact all_bind33 _ _ _ (all_record33 _ _ (h v).1) (fun _ => trivial)
    · exact linear_bind33 _ _ (ih v (h v).2)
        (all_record33 _ _ (h v).1) (fun _ => trivial) (fun _ => trivial)
        (fun _ _ _ hs => False.elim hs)

def blockRank33 : Block33 → Nat
  | .statement => 0 | .precommit => 1 | .maskSeed => 2 | .maskStream => 3
  | .sourceBinding => 4 | .dSeed => 5 | .dStream => 6 | .c1Salts => 7
  | .c2Salts => 8 | .prefixTranscript => 9 | .arithmetic => 10 | .opening => 11

def Bounds33 {O : Type} (a lo hi : Nat) (p : Code33 O) : Prop :=
  AllRoles33 (fun r => r.1 = a ∧ lo ≤ blockRank33 r.2.1 ∧ blockRank33 r.2.1 ≤ hi) p ∧
    Linear33 p

theorem mark_all33 {O : Type} (a : Nat) (b : Block33) (p : Program Bytes State O) (j : Nat) :
    AllRoles33 (fun r => r.1 = a ∧ r.2.1 = b ∧ j ≤ r.2.2) (mark33 a b p j) := by
  induction p generalizing j with
  | done _ => trivial
  | ask addr k ih =>
    exact ⟨⟨rfl,rfl,le_rfl⟩,fun v => all_mono33 _ (ih v (j+1))
      (fun r h => ⟨h.1,h.2.1,by omega⟩)⟩

theorem mark_linear33 {O : Type} (a : Nat) (b : Block33)
    (p : Program Bytes State O) (j : Nat) : Linear33 (mark33 a b p j) := by
  induction p generalizing j with
  | done _ => trivial
  | ask addr k ih =>
    intro v
    exact ⟨all_mono33 _ (mark_all33 a b (k v) (j+1)) (by
      intro r h eq
      have e := congrArg (fun t : Occurrence33 => t.2.2) eq
      dsimp only at e
      omega),ih v (j+1)⟩

theorem mark_bounds33 {O : Type} (a : Nat) (b : Block33) (p : Program Bytes State O) :
    Bounds33 a (blockRank33 b) (blockRank33 b) (mark33 a b p 0) := by
  exact ⟨all_mono33 _ (mark_all33 a b p 0)
    (fun r h => ⟨h.1,by rw [h.2.1],by rw [h.2.1]⟩),mark_linear33 a b p 0⟩

theorem done_bounds33 {O : Type} (a lo hi : Nat) (o : O) : Bounds33 a lo hi (.done o) :=
  ⟨trivial,trivial⟩

theorem record_bounds33 {O : Type} {a lo hi : Nat} (p : Code33 O) (h : Bounds33 a lo hi p) :
    Bounds33 a lo hi (record33 p) := ⟨all_record33 _ _ h.1,linear_record33 _ h.2⟩

theorem bind_bounds33 {O Z : Type} {a lo mid next hi : Nat}
    (p : Code33 O) (f : O → Code33 Z) (hp : Bounds33 a lo mid p)
    (hf : ∀ o, Bounds33 a next hi (f o))
    (sep : mid < next) (low : lo ≤ next) (high : mid ≤ hi) :
    Bounds33 a lo hi (bind p f) := by
  constructor
  · exact all_bind33 _ _ _ (all_mono33 _ hp.1 (fun r h => ⟨h.1,h.2.1,h.2.2.trans high⟩))
      (fun o => all_mono33 _ (hf o).1 (fun r h => ⟨h.1,low.trans h.2.1,h.2.2⟩))
  · exact linear_bind33 _ _ hp.2 hp.1 (fun o => (hf o).2) (fun o => (hf o).1) (by
      intro r s hr hs eq
      subst s
      omega)

theorem material_bounds33 (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) : Bounds33 a 2 8 (material33 a enc w c s store) := by
  unfold material33
  apply bind_bounds33 (mid:=2) (next:=3) _ _ (mark_bounds33 a .maskSeed _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro mv
  apply bind_bounds33 (mid:=3) (next:=4) _ _ (mark_bounds33 a .maskStream _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro m
  cases m.value with
  | none => exact done_bounds33 _ _ _ _
  | some ms =>
    apply bind_bounds33 (mid:=4) (next:=5) _ _ (mark_bounds33 a .sourceBinding _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro sv
    apply bind_bounds33 (mid:=5) (next:=6) _ _ (mark_bounds33 a .dSeed _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro dv
    apply bind_bounds33 (mid:=6) (next:=7) _ _ (mark_bounds33 a .dStream _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro d
    cases d.value with
    | none => exact done_bounds33 _ _ _ _
    | some ds =>
      apply bind_bounds33 (mid:=7) (next:=8) _ _ (mark_bounds33 a .c1Salts _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro c1
      apply bind_bounds33 (mid:=8) (next:=9) _ _ (mark_bounds33 a .c2Salts _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro c2
      exact done_bounds33 _ _ _ _

theorem prelude_bounds33 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    Bounds33 a 0 8 (prelude33 a st w coins enc available store) := by
  unfold prelude33
  cases getSecrets coins available with
  | error os => exact done_bounds33 _ _ _ _
  | ok sec =>
    apply bind_bounds33 (mid:=0) (next:=1) _ _ (mark_bounds33 a .statement _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro pv
    apply bind_bounds33 (mid:=1) (next:=2) _ _ (mark_bounds33 a .precommit _) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
    intro bv
    split
    · exact done_bounds33 _ _ _ _
    · apply bind_bounds33 (mid:=8) (next:=9) _ _ (material_bounds33 _ _ _ _ _ _) _
        (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
      intro r
      exact done_bounds33 _ _ _ _

theorem afterPrelude_bounds33 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) :
    Bounds33 a 9 11 (afterPrelude33 a d x h helper padding enc mask a4 a5 r) := by
  unfold afterPrelude33
  apply bind_bounds33 (mid:=9) (next:=10) _ _
    (record_bounds33 _ (mark_bounds33 a .prefixTranscript _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q3
  apply bind_bounds33 (mid:=10) (next:=11) _ _
    (record_bounds33 _ (mark_bounds33 a .arithmetic _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q4
  exact mark_bounds33 a .opening _

theorem attempt_bounds33 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    Bounds33 k 0 11 (attempt33 s k store) := by
  unfold attempt33
  apply bind_bounds33 (mid:=8) (next:=9) _ _
    (record_bounds33 _ (prelude_bounds33 _ _ _ _ _ _ _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro r
  apply bind_bounds33 (mid:=11) (next:=12) _ _
    (record_bounds33 _ (afterPrelude_bounds33 _ _ _ _ _ _ _ _ _ _ _)) _ (by simp [blockRank33]) (by simp [blockRank33]) (by simp [blockRank33])
  intro q
  exact done_bounds33 _ _ _ _

def AttemptRange33 {O : Type} (lo hi : Nat) (p : Code33 O) : Prop :=
  AllRoles33 (fun r => lo ≤ r.1 ∧ r.1 < hi) p ∧ Linear33 p

theorem done_range33 {O : Type} (lo hi : Nat) (o : O) : AttemptRange33 lo hi (.done o) :=
  ⟨trivial,trivial⟩

theorem record_range33 {O : Type} {lo hi : Nat} (p : Code33 O) (h : AttemptRange33 lo hi p) :
    AttemptRange33 lo hi (record33 p) := ⟨all_record33 _ _ h.1,linear_record33 _ h.2⟩

theorem range_map33 {O Z : Type} {lo hi : Nat} (p : Code33 O) (f : O → Z)
    (h : AttemptRange33 lo hi p) : AttemptRange33 lo hi (bind p (fun o => .done (f o))) := by
  exact ⟨all_bind33 _ _ _ h.1 (fun _ => trivial),
    linear_bind33 _ _ h.2 h.1 (fun _ => trivial) (fun _ => trivial)
      (fun _ _ _ (hs : False) => False.elim hs)⟩

theorem bind_range33 {O Z : Type} {lo mid hi : Nat} (p : Code33 O) (f : O → Code33 Z)
    (hp : AttemptRange33 lo mid p) (hf : ∀ o, AttemptRange33 mid hi (f o))
    (low : lo ≤ mid) (high : mid ≤ hi) : AttemptRange33 lo hi (bind p f) := by
  constructor
  · exact all_bind33 _ _ _ (all_mono33 _ hp.1 (fun r h => ⟨h.1,h.2.trans_le high⟩))
      (fun o => all_mono33 _ (hf o).1 (fun r h => ⟨low.trans h.1,h.2⟩))
  · exact linear_bind33 _ _ hp.2 hp.1 (fun o => (hf o).2) (fun o => (hf o).1) (by
      intro r s hr hs eq
      subst s
      omega)

theorem attempt_range33 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    AttemptRange33 k (k+1) (attempt33 s k store) := by
  have h := attempt_bounds33 s k store
  exact ⟨all_mono33 _ h.1 (fun r hr => by rw [hr.1]; exact ⟨le_rfl,Nat.lt_succ_self _⟩),h.2⟩

/-- The retry counter is the attempt coordinate, including refused attempts.
No chronological start-offset or successful-run premise is used. -/
theorem call_range33 {C D : Type} (s : CallInputs21 C D) (fuel k : Nat) (store : Store) :
    AttemptRange33 k (k+fuel) (call33 s fuel k store) := by
  induction fuel generalizing k store with
  | zero => exact done_range33 _ _ _
  | succ fuel ih =>
    unfold call33
    apply bind_range33 (mid:=k+1) _ _ (record_range33 _ (attempt_range33 _ _ _)) _
      (by omega) (by omega)
    intro r
    cases r.2.outcome with
    | refused why =>
      exact range_map33 _ _ (by simpa only [Nat.add_assoc,Nat.add_comm 1 fuel] using ih (k+1) r.2.store)
    | terminal why => exact done_range33 _ _ _
    | published pub => exact done_range33 _ _ _

theorem guarded_range33 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    AttemptRange33 0 8 (guarded33 s store) := by
  unfold guarded33
  split
  · exact call_range33 s 8 0 store
  · exact done_range33 _ _ _

theorem eval_all33 {O : Type} (P : Occurrence33 → Prop) (p : Code33 O)
    (L : (Occurrence33 × Bytes) → State) (h : AllRoles33 P p) :
    ∀ q ∈ (eval L p).1, P q.1.1 := by
  induction p with
  | done o => simp [eval]
  | ask ra k ih =>
    intro q hq
    simp only [eval,List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1
    · exact ih _ (h.2 _) q hq

theorem eval_roles_nodup33 {O : Type} (p : Code33 O)
    (L : (Occurrence33 × Bytes) → State) (h : Linear33 p) :
    ((eval L p).1.map (fun q => q.1.1)).Nodup := by
  induction p with
  | done o => simp [eval]
  | ask ra k ih =>
    simp only [eval,List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp hm
      exact eval_all33 _ _ L (h (L ra)).1 q hq eq
    · exact ih _ (h (L ra)).2

/-- Every occurrence coordinate is unique; a fortiori this holds for the
subsequence of non-shared first touches, on and off AnswerCollision30. -/
theorem whole_occurrence_injective33 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (L : (Occurrence33 × Bytes) → State) (i j : Nat) (r : Occurrence33)
    (hi : ((eval L (guarded33 s store)).1.map (fun q => q.1.1))[i]? = some r)
    (hj : ((eval L (guarded33 s store)).1.map (fun q => q.1.1))[j]? = some r) : i = j := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hi
  exact (List.Nodup.getElem?_inj bound
    (eval_roles_nodup33 _ L (guarded_range33 s store).2)).mp (hi.trans hj.symm)

/-- A symbolic reachability set; finite branching gives a finite cover.
The cover uses choice, so no concrete State enumeration is reduced. -/
def roleSet33 {O : Type} : Code33 O → Set Occurrence33
  | .done _ => ∅
  | .ask ra k => {ra.1} ∪ ⋃ v : State, roleSet33 (k v)

theorem roles_finite33 {O : Type} (p : Code33 O) : (roleSet33 p).Finite := by
  induction p with
  | done o => exact Set.finite_empty
  | ask ra k ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

@[irreducible] def roles33 {O : Type} (p : Code33 O) : Finset Occurrence33 :=
  (roles_finite33 p).toFinset

theorem mem_roles33 {O : Type} (p : Code33 O) (r : Occurrence33) :
    r ∈ roles33 p ↔ r ∈ roleSet33 p := by
  rw [roles33,Set.Finite.mem_toFinset]

theorem roles_child33 {O : Type} (ra : Occurrence33 × Bytes) (k : State → Code33 O) (v : State) :
    roles33 (k v) ⊆ roles33 (.ask ra k) := by
  intro r hr
  rw [mem_roles33] at hr ⊢
  exact Or.inr (Set.mem_iUnion.mpr ⟨v,hr⟩)

theorem roles_all33 {O : Type} (p : Code33 O) : AllRoles33 (fun r => r ∈ roles33 p) p := by
  induction p with
  | done o => trivial
  | ask ra k ih =>
    exact ⟨(mem_roles33 _ _).mpr (Or.inl rfl),
      fun v => all_mono33 _ (ih v) (fun _ hr => roles_child33 ra k v hr)⟩

theorem roles_property33 {O : Type} (p : Code33 O) (P : Occurrence33 → Prop)
    (h : AllRoles33 P p) : ∀ r ∈ roles33 p, P r := by
  induction p with
  | done o => intro r hr; exact False.elim ((mem_roles33 _ _).mp hr)
  | ask ra k ih =>
    intro r hr
    have hm := (mem_roles33 _ _).mp hr
    rcases hm with he | hm
    · exact he ▸ h.1
    · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hm
      exact ih v (h.2 v) r ((mem_roles33 _ _).mpr hv)

theorem all_and33 {O : Type} {P Q : Occurrence33 → Prop} (p : Code33 O)
    (hp : AllRoles33 P p) (hq : AllRoles33 Q p) : AllRoles33 (fun r => P r ∧ Q r) p := by
  induction p with
  | done o => trivial
  | ask ra k ih => exact ⟨⟨hp.1,hq.1⟩,fun v => ih v (hp.2 v) (hq.2 v)⟩

def read33 {Addr : Type} [Fintype Addr] (S : Finset Addr) (c : Cache Addr State)
    (sigma : ↥S → State) (a : Addr) (b : State) : State :=
  if ha : a ∈ S then sigma ⟨a,ha⟩ else (c a).getD b

/-- Shared addresses always use sigma. Cache hits ignore their occurrence
coordinates. In particular a second occurrence of an old expansion address
does not draw from the second stream coordinate. -/
def roleEval33 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O) :
    Nat → Code33 O → Cache Addr State → (R → State) → (↥S → State) → O
  | 0,.done o,_,_,_ => o
  | 0,.ask _ _,_,_,_ => cut
  | n+1,.done o,_,_,_ => o
  | n+1,.ask ra k,c,rho,sigma =>
    let a := encode ra.2
    let b := read33 S c sigma a (rho (enc ra.1))
    roleEval33 S encode enc cut n (k b) (Function.update c a (some b)) rho sigma

def positionEval33 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (cut : O) :
    (n : Nat) → Code33 O → Cache Addr State → (Fin n → State) → (↥S → State) → O
  | 0,.done o,_,_,_ => o
  | 0,.ask _ _,_,_,_ => cut
  | n+1,.done o,_,_,_ => o
  | n+1,.ask ra k,c,u,sigma =>
    let a := encode ra.2
    let b := read33 S c sigma a (u 0)
    positionEval33 S encode cut n (k b) (Function.update c a (some b)) (Fin.tail u) sigma

theorem position_done33 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (cut : O) (n : Nat) (o : O)
    (c : Cache Addr State) (u : Fin n → State) (sigma : ↥S → State) :
    positionEval33 S encode cut n (.done o) c u sigma = o := by
  cases n <;> rfl

theorem position_native33 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (cut : O) (n : Nat)
    (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (sigma : ↥S → State) :
    positionEval33 S encode cut n p c u sigma =
      (tapeEval29 S encode id cut n (erase33 p) c u sigma).output := by
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done o =>
      change o = (tapeEval29 S encode id cut n (.done o) c (Fin.tail u) sigma).output
      simpa only [position_done33,erase33] using ih (.done o) c (Fin.tail u)
    | ask ra k =>
      simp only [positionEval33,tapeEval29,erase33,ComposeP.tapeEval,mode29,
        show Mode.cache ≠ .renew from (by intro h; cases h),ite_false]
      exact ih _ _ (Fin.tail u)

theorem role_update_unused33 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (rho : R → State)
    (sigma : ↥S → State) (r : R) (v : State)
    (unused : AllRoles33 (fun s => enc s ≠ r) p) :
    roleEval33 S encode enc cut n p c (Function.update rho r v) sigma =
      roleEval33 S encode enc cut n p c rho sigma := by
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done o => rfl
    | ask ra k =>
      simp only [roleEval33,Function.update_of_ne unused.1]
      exact ih _ _ (unused.2 _)

/-- Lazy sampling over named source occurrences. The injectivity hypothesis
here concerns only the finite symbolic cover, not arbitrary byte addresses.
Address collisions and cache hits are retained exactly. -/
theorem occurrence_expect33 {Addr R O : Type} [Fintype Addr] [Fintype R]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (sigma : ↥S → State)
    (linear : Linear33 p)
    (separates : ∀ r ∈ roles33 p, ∀ s ∈ roles33 p, enc r = enc s → r = s)
    (test : O → ℚ) :
    average (fun u : Fin n → State => test (positionEval33 S encode cut n p c u sigma)) =
      average (fun rho : R → State => test (roleEval33 S encode enc cut n p c rho sigma)) := by
  induction n generalizing p c with
  | zero => cases p <;> simp only [positionEval33,roleEval33,average_const]
  | succ n ih =>
    cases p with
    | done o => simp only [positionEval33,roleEval33,average_const]
    | ask ra k =>
      have sep (b : State) : ∀ r ∈ roles33 (k b), ∀ s ∈ roles33 (k b), enc r = enc s → r = s :=
        fun r hr s hs he => separates r (roles_child33 ra k b hr) s (roles_child33 ra k b hs) he
      have unused (b : State) : AllRoles33 (fun r => enc r ≠ enc ra.1) (k b) := by
        apply all_mono33 _ (all_and33 _ ((roles_all33 (.ask ra k)).2 b) (linear b).1)
        intro r hr he
        exact hr.2 (separates r hr.1 ra.1 (roles_all33 (.ask ra k)).1 he)
      rw [average_tape_succ]
      simp only [positionEval33,Fin.cons_zero,Fin.tail_cons,roleEval33]
      by_cases hs : encode ra.2 ∈ S
      · simp only [read33,hs,↓reduceDIte,average_const]
        exact ih _ _ (linear _).2 (sep _)
      · cases hc : c (encode ra.2) with
        | some b =>
          simp only [read33,hs,↓reduceDIte,hc,Option.getD_some,average_const]
          exact ih _ _ (linear b).2 (sep b)
        | none =>
          simp only [read33,hs,↓reduceDIte,hc,Option.getD_none]
          have hr := average_read (enc ra.1)
            (fun b rho => test (roleEval33 S encode enc cut n (k b)
              (Function.update c (encode ra.2) (some b)) rho sigma)) (by
                intro b rho v
                exact congrArg test (role_update_unused33 S encode enc cut n (k b)
                  (Function.update c (encode ra.2) (some b)) rho sigma (enc ra.1) v (unused b)))
          calc
            _ = average (fun b : State => average (fun rho : R → State =>
                test (roleEval33 S encode enc cut n (k b)
                  (Function.update c (encode ra.2) (some b)) rho sigma))) := by
              apply congrArg average
              funext b
              exact ih _ _ (linear b).2 (sep b)
            _ = _ := hr.symm

/-- A common local index cover for all eight attempt slices. Including the
anchor only adds an unused coordinate when that occurrence is not reached. -/
@[irreducible] def indexCover33 {O : Type} (p : Code33 O) : Finset (Block33 × Nat) :=
  insert (.statement,0) ((roles33 p).image Prod.snd)

abbrev Index33 {O : Type} (p : Code33 O) := ↥(indexCover33 p)
abbrev FullRole33 {O : Type} (p : Code33 O) := Fin 8 × Index33 p

def indexAnchor33 {O : Type} (p : Code33 O) : Index33 p :=
  ⟨(.statement,0),by rw [indexCover33]; exact Finset.mem_insert_self _ _⟩

def indexEncode33 {O : Type} (p : Code33 O) (r : Block33 × Nat) : Index33 p :=
  if hr : r ∈ indexCover33 p then ⟨r,hr⟩ else indexAnchor33 p

def fullEncode33 {O : Type} (p : Code33 O) (r : Occurrence33) : FullRole33 p :=
  (⟨r.1 % 8,Nat.mod_lt _ (by omega)⟩,indexEncode33 p r.2)

theorem index_mem33 {O : Type} (p : Code33 O) (r : Occurrence33) (h : r ∈ roles33 p) :
    r.2 ∈ indexCover33 p := by
  rw [indexCover33]
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd h)

theorem full_separates33 {O : Type} (p : Code33 O)
    (bound : AllRoles33 (fun r => r.1 < 8) p) :
    ∀ r ∈ roles33 p, ∀ s ∈ roles33 p, fullEncode33 p r = fullEncode33 p s → r = s := by
  intro r hr s hs eq
  have rb := roles_property33 p _ bound r hr
  have sb := roles_property33 p _ bound s hs
  apply Prod.ext
  · have h := congrArg (fun q : FullRole33 p => q.1.val) eq
    simpa only [fullEncode33,Nat.mod_eq_of_lt rb,Nat.mod_eq_of_lt sb] using h
  · have h := congrArg (fun q : FullRole33 p => q.2.val) eq
    simpa only [fullEncode33,indexEncode33,dite_eq_left (index_mem33 p r hr),
      dite_eq_left (index_mem33 p s hs)] using h

def tcIndex33 (r : Block33 × Nat) : Prop :=
  match site33 r.1 r.2 with
  | .semanticStart | .semantic _ _ | .openingStart | .opening _ _
    | .queryAbsorb | .queryPair _ _ => True
  | _ => False

def jIndex33 (r : Block33 × Nat) : Prop :=
  match site33 r.1 r.2 with
  | .maskBlock _ | .dBlock _ => True
  | _ => False

abbrev TCIndex33 {O : Type} (p : Code33 O) := {r : Index33 p // tcIndex33 r.val}
abbrev JIndex33 {O : Type} (p : Code33 O) := {r : Index33 p // ¬tcIndex33 r.val ∧ jIndex33 r.val}
abbrev TRIndex33 {O : Type} (p : Code33 O) := {r : Index33 p // ¬tcIndex33 r.val ∧ ¬jIndex33 r.val}

def indexPartition33 {O : Type} (p : Code33 O) :
    _root_.Equiv (Index33 p) (TCIndex33 p ⊕ (JIndex33 p ⊕ TRIndex33 p)) where
  toFun r := if ht : tcIndex33 r.val then .inl ⟨r,ht⟩ else
    if hj : jIndex33 r.val then .inr (.inl ⟨r,ht,hj⟩) else .inr (.inr ⟨r,ht,hj⟩)
  invFun r := match r with
    | .inl t => t.val
    | .inr (.inl j) => j.val
    | .inr (.inr t) => t.val
  left_inv r := by
    by_cases ht : tcIndex33 r.val <;> by_cases hj : jIndex33 r.val <;> simp [ht,hj]
  right_inv r := by
    rcases r with t | j | t
    · simp [t.property]
    · simp [j.property.1,j.property.2]
    · simp [t.property.1,t.property.2]

def reindexFull33 {O : Type} (p : Code33 O) :
    _root_.Equiv (FullRole33 p → State)
      (Role28 (TCIndex33 p) (JIndex33 p) (TRIndex33 p) → State) :=
  let e := _root_.Equiv.prodCongr (_root_.Equiv.refl (Fin 8)) (indexPartition33 p)
  { toFun := fun u q => u (e.symm q)
    invFun := fun v q => v (e q)
    left_inv := fun u => by funext q; simp only [e.symm_apply_apply]
    right_inv := fun v => by funext q; simp only [e.apply_symm_apply] }

/-- The product really has eight independent slices and three disjoint source
role classes. PC is not in any of these index types. Decoding the raw J class
to ReceivedTape18 is a further source attachment. -/
def role_split33 {O : Type} (p : Code33 O) :
    _root_.Equiv (FullRole33 p → State)
      (Fin 8 → AttemptTape26 (TCIndex33 p → State) (JIndex33 p → State) (TRIndex33 p → State)) :=
  (reindexFull33 p).trans role_split29

attribute [local irreducible] average role_split33 guarded33

theorem occurrence_split_expect33 {Addr R X O : Type} [Fintype Addr] [Fintype R] [Fintype X]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (e : _root_.Equiv (R → State) X)
    (cut : O) (n : Nat) (p : Code33 O) (c : Cache Addr State) (sigma : ↥S → State)
    (linear : Linear33 p)
    (separates : ∀ r ∈ roles33 p, ∀ s ∈ roles33 p, enc r = enc s → r = s)
    (test : O → ℚ) :
    average (fun u : Fin n → State => test (positionEval33 S encode cut n p c u sigma)) =
      average (fun t : X => test (roleEval33 S encode enc cut n p c (e.symm t) sigma)) := by
  calc
    _ = average (fun rho : R → State => test (roleEval33 S encode enc cut n p c rho sigma)) :=
      occurrence_expect33 S encode enc cut n p c sigma linear separates test
    _ = average (fun rho : R → State => test (roleEval33 S encode enc cut n p c (e.symm (e rho)) sigma)) := by
      apply congrArg average
      funext rho
      rw [e.symm_apply_apply]
    _ = _ := average_equiv e (fun t => test (roleEval33 S encode enc cut n p c (e.symm t) sigma))

theorem whole_role_law33 {Addr C D : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C D) (store : Store)
    (n : Nat) (sigma : ↥S → State) :
    let p := guarded33 s store
    let cut : CallResult21 := ⟨store,.exhausted,[]⟩
    SameLaw (uniform : (Fin n → State) → ℚ)
      (fun u => (fresh S (observationTree29 encode id cut n
        (guardedSourceCall32 s (fun _ => true) (fun _ => true) store))
        (fun _ => none) u sigma).output)
      (uniform : (Fin 8 → AttemptTape26 (TCIndex33 p → State)
        (JIndex33 p → State) (TRIndex33 p → State)) → ℚ)
      (fun t => roleEval33 S encode (fullEncode33 p) cut n p (fun _ => none)
        ((role_split33 p).symm t) sigma) := by
  dsimp only
  intro o
  rw [mass_uniform_average,mass_uniform_average]
  have h := occurrence_split_expect33 S encode (fullEncode33 (guarded33 s store))
    (role_split33 (guarded33 s store)) (CallResult21.mk store .exhausted []) n
    (guarded33 s store) (fun _ => none) sigma (guarded_range33 s store).2
    (full_separates33 _ (all_mono33 _ (guarded_range33 s store).1 (fun r hr => hr.2)))
    (fun q => if q = o then (1:ℚ) else 0)
  simp_rw [position_native33,erase_guarded33,← toTree_fresh29] at h
  exact h


theorem all_bind_left33 {O Z : Type} (P : Occurrence33 → Prop) (p : Code33 O)
    (f : O → Code33 Z) (h : AllRoles33 P (bind p f)) : AllRoles33 P p := by
  induction p with
  | done o => trivial
  | ask ra k ih => exact ⟨h.1,fun v => ih v (h.2 v)⟩

theorem all_bind_constant33 {O Z : Type} (P : Occurrence33 → Prop) (p : Code33 O)
    (q : Code33 Z) (h : AllRoles33 P (bind p (fun _ => q))) : AllRoles33 P q := by
  induction p with
  | done o => exact h
  | ask ra k ih => exact ih zero (h.2 zero)

theorem roles_bind_left33 {O Z : Type} (p : Code33 O) (f : O → Code33 Z) :
    roles33 p ⊆ roles33 (bind p f) :=
  roles_property33 p _ (all_bind_left33 _ p f (roles_all33 (bind p f)))

theorem roles_bind_constant33 {O Z : Type} (p : Code33 O) (q : Code33 Z) :
    roles33 q ⊆ roles33 (bind p (fun _ => q)) :=
  roles_property33 q _ (all_bind_constant33 _ p q (roles_all33 (bind p (fun _ => q))))

def coverList33 {O : Type} : List (Code33 O) → Code33 Unit
  | [] => .done ()
  | p::ps => bind p (fun _ => coverList33 ps)

theorem coverList_mem33 {O : Type} (ps : List (Code33 O)) (p : Code33 O) (h : p ∈ ps) :
    roles33 p ⊆ roles33 (coverList33 ps) := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact roles_bind_left33 _ _
    · exact (ih h).trans (roles_bind_constant33 _ _)

theorem coverList_all33 {O : Type} (P : Occurrence33 → Prop) (ps : List (Code33 O))
    (h : ∀ p ∈ ps, AllRoles33 P p) : AllRoles33 P (coverList33 ps) := by
  induction ps with
  | nil => trivial
  | cons q qs ih =>
    exact all_bind33 _ _ _ (h q (by simp)) (fun _ => ih (fun p hp => h p (by simp [hp])))

@[irreducible] def coverFamily33 {U O : Type} [Fintype U] (codes : U → Code33 O) : Code33 Unit :=
  coverList33 (Finset.univ.toList.map codes)

theorem coverFamily_mem33 {U O : Type} [Fintype U] (codes : U → Code33 O) (u : U) :
    roles33 (codes u) ⊆ roles33 (coverFamily33 codes) := by
  rw [coverFamily33]
  exact coverList_mem33 _ _ (List.mem_map.mpr ⟨u,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)

theorem coverFamily_all33 {U O : Type} [Fintype U] (codes : U → Code33 O)
    (P : Occurrence33 → Prop) (h : ∀ u, AllRoles33 P (codes u)) :
    AllRoles33 P (coverFamily33 codes) := by
  rw [coverFamily33]
  apply coverList_all33
  intro p hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  exact h u

/-- A single finite role carrier for an entire finite family. It can be
chosen once with U = witness × PC. Its dimensions then do not depend on the
selected witness or selected PC atom. The cover is never executed. -/
theorem whole_family_role_law33 {Addr U C D : Type} [Fintype Addr] [Fintype U]
    (S : Finset Addr) (encode : Bytes → Addr) (inputs : U → CallInputs21 C D) (store : Store)
    (n : Nat) (sigma : ↥S → State) :
    let context := coverFamily33 (fun u => guarded33 (inputs u) store)
    ∀ u,
    let cut : CallResult21 := ⟨store,.exhausted,[]⟩
    SameLaw (uniform : (Fin n → State) → ℚ)
      (fun tape => (fresh S (observationTree29 encode id cut n
        (guardedSourceCall32 (inputs u) (fun _ => true) (fun _ => true) store))
        (fun _ => none) tape sigma).output)
      (uniform : (Fin 8 → AttemptTape26 (TCIndex33 context → State)
        (JIndex33 context → State) (TRIndex33 context → State)) → ℚ)
      (fun t => roleEval33 S encode (fullEncode33 context) cut n (guarded33 (inputs u) store)
        (fun _ => none) ((role_split33 context).symm t) sigma) := by
  dsimp only
  intro u o
  rw [mass_uniform_average,mass_uniform_average]
  let context := coverFamily33 (fun v => guarded33 (inputs v) store)
  have all : AllRoles33 (fun r => r.1 < 8) context :=
    coverFamily_all33 _ _ (fun v => all_mono33 _ (guarded_range33 (inputs v) store).1 (fun r hr => hr.2))
  have cover : roles33 (guarded33 (inputs u) store) ⊆ roles33 context := coverFamily_mem33 (fun v => guarded33 (inputs v) store) u
  have sep : ∀ r ∈ roles33 (guarded33 (inputs u) store),
      ∀ t ∈ roles33 (guarded33 (inputs u) store), fullEncode33 context r = fullEncode33 context t → r = t :=
    fun r hr t ht he => full_separates33 context all r (cover hr) t (cover ht) he
  have h := occurrence_split_expect33 S encode (fullEncode33 context) (role_split33 context)
    (CallResult21.mk store .exhausted []) n (guarded33 (inputs u) store) (fun _ => none) sigma
    (guarded_range33 (inputs u) store).2 sep (fun q => if q = o then (1:ℚ) else 0)
  simp_rw [position_native33,erase_guarded33,← toTree_fresh29] at h
  exact h

/-- A causal position tape for a fixed role tape. Its head is assigned before
the head answer is used to select the continuation. Unused head values at a
shared address or cache hit are harmless. -/
def positionsOfRoles33 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) :
    (n : Nat) → Code33 O → Cache Addr State → (R → State) → (↥S → State) → (Fin n → State)
  | 0,_,_,_,_ => Fin.elim0
  | n+1,.done _,_,_,_ => fun _ => zero
  | n+1,.ask ra k,c,rho,sigma =>
    let a := encode ra.2
    let b := read33 S c sigma a (rho (enc ra.1))
    Fin.cons (rho (enc ra.1))
      (positionsOfRoles33 S encode enc n (k b) (Function.update c a (some b)) rho sigma)

theorem positions_match33 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (rho : R → State) (sigma : ↥S → State) :
    positionEval33 S encode cut n p c (positionsOfRoles33 S encode enc n p c rho sigma) sigma =
      roleEval33 S encode enc cut n p c rho sigma := by
  induction n generalizing p c with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | done o => rfl
    | ask ra k =>
      simp only [positionsOfRoles33,positionEval33,roleEval33,Fin.cons_zero,Fin.tail_cons]
      exact ih _ _

/-- Every role atom is an actual consistent native-call atom, with the entire
CallResult21 and its receipts retained. This does not assert that every role
coordinate was received: intentional and accidental byte-address hits still
use the first answer. Native record theorems can be applied to this Hash. -/
theorem role_native33 {Addr R C D : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R)
    (s : CallInputs21 C D) (store : Store) (n : Nat) (capacity : N_call ≤ n)
    (rho : R → State) (sigma : ↥S → State) :
    ∃ H : Hash, (eval H (honestCallGuarded21 s store)).2 =
      roleEval33 S encode enc (CallResult21.mk store .exhausted []) n
        (guarded33 s store) (fun _ => none) rho sigma := by
  let u := positionsOfRoles33 S encode enc n (guarded33 s store) (fun _ => none) rho sigma
  obtain ⟨H,hH⟩ := fresh_call29 S encode s store n capacity u sigma
  have hm := positions_match33 S encode enc (CallResult21.mk store .exhausted [])
    n (guarded33 s store) (fun _ => none) rho sigma
  rw [position_native33,erase_guarded33,guarded_fallback32] at hm
  exact ⟨H,hH.trans hm⟩

/-- The first-touch role function itself. Both tests are performed before
the answer at this occurrence is drawn. -/
def firstTouchRole33 {Addr : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (c : Cache Addr State) (ra : Occurrence33 × Bytes) : Option Occurrence33 :=
  if encode ra.2 ∉ S ∧ c (encode ra.2) = none then some ra.1 else none

def labels33 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (encode : Bytes → Addr) :
    (n : Nat) → Code33 O → Cache Addr State → (Fin n → State) → (↥S → State) → List Occurrence33
  | 0,_,_,_,_ => []
  | n+1,.done _,_,_,_ => []
  | n+1,.ask ra k,c,u,sigma =>
    let a := encode ra.2
    let b := read33 S c sigma a (u 0)
    ra.1 :: labels33 S encode n (k b) (Function.update c a (some b)) (Fin.tail u) sigma

def touchLabels33 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (encode : Bytes → Addr) :
    (n : Nat) → Code33 O → Cache Addr State → (Fin n → State) → (↥S → State) → List Occurrence33
  | 0,_,_,_,_ => []
  | n+1,.done _,_,_,_ => []
  | n+1,.ask ra k,c,u,sigma =>
    let a := encode ra.2
    let b := read33 S c sigma a (u 0)
    let tail := touchLabels33 S encode n (k b) (Function.update c a (some b)) (Fin.tail u) sigma
    (firstTouchRole33 S encode c ra).elim tail (fun r => r::tail)

theorem labels_all33 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (encode : Bytes → Addr)
    (P : Occurrence33 → Prop) (n : Nat) (p : Code33 O) (c : Cache Addr State)
    (u : Fin n → State) (sigma : ↥S → State) (h : AllRoles33 P p) :
    ∀ r ∈ labels33 S encode n p c u sigma, P r := by
  induction n generalizing p c with
  | zero => simp only [labels33,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | succ n ih =>
    cases p with
    | done o => simp only [labels33,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    | ask ra k =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.1
      · exact ih _ _ (Fin.tail u) (h.2 _) r hr

theorem labels_nodup33 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (encode : Bytes → Addr)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State)
    (sigma : ↥S → State) (h : Linear33 p) : (labels33 S encode n p c u sigma).Nodup := by
  induction n generalizing p c with
  | zero => exact List.nodup_nil
  | succ n ih =>
    cases p with
    | done o => exact List.nodup_nil
    | ask ra k =>
      apply List.nodup_cons.mpr
      constructor
      · intro hr
        exact labels_all33 S encode _ n _ _ (Fin.tail u) sigma (h _).1 _ hr rfl
      · exact ih _ _ (Fin.tail u) (h _).2

theorem touches_sublist33 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (encode : Bytes → Addr)
    (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (sigma : ↥S → State) :
    (touchLabels33 S encode n p c u sigma).Sublist (labels33 S encode n p c u sigma) := by
  induction n generalizing p c with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    cases p with
    | done o => exact List.Sublist.refl _
    | ask ra k =>
      simp only [touchLabels33,firstTouchRole33,labels33]
      split
      · exact (ih _ _ (Fin.tail u)).cons_cons _
      · exact (ih _ _ (Fin.tail u)).cons _

/-- Direct first-touch injectivity on the actual cache reader, not merely on
a consistent-Hash trace. No answer-collision premise is needed for occurrence
labels. Distinct first touches do not have to be distinct source *kinds*. -/
theorem first_touch_injective33 {Addr C D : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C D) (store : Store)
    (n : Nat) (u : Fin n → State) (sigma : ↥S → State) :
    (touchLabels33 S encode n (guarded33 s store) (fun _ => none) u sigma).Nodup :=
  (labels_nodup33 S encode n _ _ u sigma (guarded_range33 s store).2).sublist
    (touches_sublist33 S encode n _ _ u sigma)

theorem shared_not_role33 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O)
    (n : Nat) (ra : Occurrence33 × Bytes) (k : State → Code33 O)
    (c : Cache Addr State) (rho : R → State) (sigma : ↥S → State)
    (shared : encode ra.2 ∈ S) :
    roleEval33 S encode enc cut (n+1) (.ask ra k) c rho sigma =
      roleEval33 S encode enc cut n (k (sigma ⟨encode ra.2,shared⟩))
        (Function.update c (encode ra.2) (some (sigma ⟨encode ra.2,shared⟩))) rho sigma := by
  simp only [roleEval33,read33,dite_eq_left shared]

/- Boundary of this result. The carrier preserves source occurrence provenance
and includes unused coordinates. `whole_family_role_law33` is a whole-call law
for the cache-aware role reader, including every CallResult21 receipt and exit.
`role_native33` gives a matching native Hash for every role atom at the native
read cap. Neither statement replaces the cache reader by independent *received*
attempt kernels.

The next source obligations are the fixed-counter and row decoder identities,
and the off-AnswerCollision30 argument excluding unintended byte-address reuse
at every reached TC/J/TR site. In particular no theorem here identifies the J
subtype with ReceivedTape18, ControlChallenges32 with the received TC decoder,
or sourceGates32 with all reached gate statuses. The provenance-forgetting
projection site33 is not used as an injective coordinate encoding in the law.
FactorTarget32, factor33, cOf33, issued33 and records_value_instance33 are not
asserted. No desired factor is retained as a premise of the occurrence law.

The accepted LateAllocationFailureOutsideModel32 restriction is unchanged;
prover.rs:321,324,412,456 remain its four unrepresented sites. Prefix entropy
and reservation remain in their original unrestricted source positions.
-/

end PTOP.ComposeFactor33P

#print axioms PTOP.ComposeFactor33P.Block33
#print axioms PTOP.ComposeFactor33P.Occurrence33
#print axioms PTOP.ComposeFactor33P.Code33
#print axioms PTOP.ComposeFactor33P.Site33
#print axioms PTOP.ComposeFactor33P.treeSite33
#print axioms PTOP.ComposeFactor33P.saltSite33
#print axioms PTOP.ComposeFactor33P.prefixSite33
#print axioms PTOP.ComposeFactor33P.openingSite33
#print axioms PTOP.ComposeFactor33P.site33
#print axioms PTOP.ComposeFactor33P.erase33
#print axioms PTOP.ComposeFactor33P.mark33
#print axioms PTOP.ComposeFactor33P.record33
#print axioms PTOP.ComposeFactor33P.erase_bind33
#print axioms PTOP.ComposeFactor33P.erase_mark33
#print axioms PTOP.ComposeFactor33P.erase_record33
#print axioms PTOP.ComposeFactor33P.askAll_bind33
#print axioms PTOP.ComposeFactor33P.askAll_pure_bind33
#print axioms PTOP.ComposeFactor33P.material33
#print axioms PTOP.ComposeFactor33P.erase_material33
#print axioms PTOP.ComposeFactor33P.prelude33
#print axioms PTOP.ComposeFactor33P.erase_prelude33
#print axioms PTOP.ComposeFactor33P.afterPrelude33
#print axioms PTOP.ComposeFactor33P.erase_afterPrelude33
#print axioms PTOP.ComposeFactor33P.attempt33
#print axioms PTOP.ComposeFactor33P.erase_attempt33
#print axioms PTOP.ComposeFactor33P.call33
#print axioms PTOP.ComposeFactor33P.erase_call33
#print axioms PTOP.ComposeFactor33P.guarded33
#print axioms PTOP.ComposeFactor33P.erase_guarded33
#print axioms PTOP.ComposeFactor33P.residual33
#print axioms PTOP.ComposeFactor33P.nextRole33
#print axioms PTOP.ComposeFactor33P.preanswer33
#print axioms PTOP.ComposeFactor33P.AllRoles33
#print axioms PTOP.ComposeFactor33P.Linear33
#print axioms PTOP.ComposeFactor33P.all_mono33
#print axioms PTOP.ComposeFactor33P.all_bind33
#print axioms PTOP.ComposeFactor33P.linear_bind33
#print axioms PTOP.ComposeFactor33P.all_record33
#print axioms PTOP.ComposeFactor33P.linear_record33
#print axioms PTOP.ComposeFactor33P.blockRank33
#print axioms PTOP.ComposeFactor33P.Bounds33
#print axioms PTOP.ComposeFactor33P.mark_all33
#print axioms PTOP.ComposeFactor33P.mark_linear33
#print axioms PTOP.ComposeFactor33P.mark_bounds33
#print axioms PTOP.ComposeFactor33P.done_bounds33
#print axioms PTOP.ComposeFactor33P.record_bounds33
#print axioms PTOP.ComposeFactor33P.bind_bounds33
#print axioms PTOP.ComposeFactor33P.material_bounds33
#print axioms PTOP.ComposeFactor33P.prelude_bounds33
#print axioms PTOP.ComposeFactor33P.afterPrelude_bounds33
#print axioms PTOP.ComposeFactor33P.attempt_bounds33
#print axioms PTOP.ComposeFactor33P.AttemptRange33
#print axioms PTOP.ComposeFactor33P.done_range33
#print axioms PTOP.ComposeFactor33P.record_range33
#print axioms PTOP.ComposeFactor33P.range_map33
#print axioms PTOP.ComposeFactor33P.bind_range33
#print axioms PTOP.ComposeFactor33P.attempt_range33
#print axioms PTOP.ComposeFactor33P.call_range33
#print axioms PTOP.ComposeFactor33P.guarded_range33
#print axioms PTOP.ComposeFactor33P.eval_all33
#print axioms PTOP.ComposeFactor33P.eval_roles_nodup33
#print axioms PTOP.ComposeFactor33P.whole_occurrence_injective33
#print axioms PTOP.ComposeFactor33P.roleSet33
#print axioms PTOP.ComposeFactor33P.roles_finite33
#print axioms PTOP.ComposeFactor33P.roles33
#print axioms PTOP.ComposeFactor33P.mem_roles33
#print axioms PTOP.ComposeFactor33P.roles_child33
#print axioms PTOP.ComposeFactor33P.roles_all33
#print axioms PTOP.ComposeFactor33P.roles_property33
#print axioms PTOP.ComposeFactor33P.all_and33
#print axioms PTOP.ComposeFactor33P.read33
#print axioms PTOP.ComposeFactor33P.roleEval33
#print axioms PTOP.ComposeFactor33P.positionEval33
#print axioms PTOP.ComposeFactor33P.position_done33
#print axioms PTOP.ComposeFactor33P.position_native33
#print axioms PTOP.ComposeFactor33P.role_update_unused33
#print axioms PTOP.ComposeFactor33P.occurrence_expect33
#print axioms PTOP.ComposeFactor33P.indexCover33
#print axioms PTOP.ComposeFactor33P.Index33
#print axioms PTOP.ComposeFactor33P.FullRole33
#print axioms PTOP.ComposeFactor33P.indexAnchor33
#print axioms PTOP.ComposeFactor33P.indexEncode33
#print axioms PTOP.ComposeFactor33P.fullEncode33
#print axioms PTOP.ComposeFactor33P.index_mem33
#print axioms PTOP.ComposeFactor33P.full_separates33
#print axioms PTOP.ComposeFactor33P.tcIndex33
#print axioms PTOP.ComposeFactor33P.jIndex33
#print axioms PTOP.ComposeFactor33P.TCIndex33
#print axioms PTOP.ComposeFactor33P.JIndex33
#print axioms PTOP.ComposeFactor33P.TRIndex33
#print axioms PTOP.ComposeFactor33P.indexPartition33
#print axioms PTOP.ComposeFactor33P.reindexFull33
#print axioms PTOP.ComposeFactor33P.role_split33
#print axioms PTOP.ComposeFactor33P.occurrence_split_expect33
#print axioms PTOP.ComposeFactor33P.whole_role_law33
#print axioms PTOP.ComposeFactor33P.all_bind_left33
#print axioms PTOP.ComposeFactor33P.all_bind_constant33
#print axioms PTOP.ComposeFactor33P.roles_bind_left33
#print axioms PTOP.ComposeFactor33P.roles_bind_constant33
#print axioms PTOP.ComposeFactor33P.coverList33
#print axioms PTOP.ComposeFactor33P.coverList_mem33
#print axioms PTOP.ComposeFactor33P.coverList_all33
#print axioms PTOP.ComposeFactor33P.coverFamily33
#print axioms PTOP.ComposeFactor33P.coverFamily_mem33
#print axioms PTOP.ComposeFactor33P.coverFamily_all33
#print axioms PTOP.ComposeFactor33P.whole_family_role_law33
#print axioms PTOP.ComposeFactor33P.positionsOfRoles33
#print axioms PTOP.ComposeFactor33P.positions_match33
#print axioms PTOP.ComposeFactor33P.role_native33
#print axioms PTOP.ComposeFactor33P.firstTouchRole33
#print axioms PTOP.ComposeFactor33P.labels33
#print axioms PTOP.ComposeFactor33P.touchLabels33
#print axioms PTOP.ComposeFactor33P.labels_all33
#print axioms PTOP.ComposeFactor33P.labels_nodup33
#print axioms PTOP.ComposeFactor33P.touches_sublist33
#print axioms PTOP.ComposeFactor33P.first_touch_injective33
#print axioms PTOP.ComposeFactor33P.shared_not_role33
