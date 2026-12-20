import Geom.Soundness
import GeomDec.Decoder

/-!
# Fibre-Indexed Stereographically Scaled Wire Layout (`ScaledLayout`)

Closes Finding 1 of `REFEREE-GEOM.md`: in `Geom/Codes.lean`, `v2Geometry.inv₀ u` removes the
fibre-dependent stereographic denominator factor `d_s(u) = (1 + tNode (u, s)^2)^512` before
applying the four-point circle butterfly `fold::phi`, whereas the pinned Aspis V2 verifier
(`f5w24_one_tx.rs:100-130`, `AspisV2/Funs.lean:24256`) places unscaled circle evaluations on
the wire in C1 and C2 Merkle leaves.

This module extends `RO.Layout` / `RO.fill` to `ScaledLayout` / `scaledFill`, where the C1 and C2
leaf decoders take the fibre index `u : Line₁` and multiply raw wire leaves by `d_s(u)`.
Reusing `Exchange.reduction`, `RO.explained`, `Exchange.reconstruct`, `Strict.wiring`,
`Sequential.agreement`, `Run.read`, `Run.openings`, and `Run.Online.execution` without modifying
any existing module, we prove the exact sequential, strict-run, and online byte-oracle soundness
theorems (`ScaledSequential.paymentBound`, `ScaledSequential.byteOracle`, `ScaledRun.byteOracle`,
`ScaledOnline.byteOracle`) directly for `ScaledLayout`, construct the concrete V2 layout
`v2ScaledLayout`, and prove:

1. `dFactor_ne_zero` and `dFactor_ne_one`: `(1 + tNode (u, s)^2)^512 ∉ {0, 1}` on every V2
   fibre `u` and lane `s`.
2. `v2ScaledLayout_U_eq_raw_phi`: `IOP.U v2Geometry _ (scaledFill v2ScaledLayout T leaves) w`
   equals the raw four-point circle fold `fold::phi` applied directly to the unscaled C1/C2 wire
   bytes, with `(1 + t^2)^512` cancelling identically.
3. `v2ScaledLayout_honest_c1` and `v2ScaledLayout_honest_c2`: encoding honest unscaled circle
   codeword evaluations into canonical C1/C2 leaves and decoding through `v2ScaledLayout` recovers
   the exact cleared `circleBasis` polynomial evaluations.
-/

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.GeomDec

open V2.Sound (p prime_p M F G R H readLimit J BCH25_Theorem_4_6)
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange (Bytes)

/-! ### Part 1: Fibre-indexed `ScaledLayout`, `scaledFill`, and `scaledReplace` -/

/-- Fibre-indexed wire leaf layout: `c1` and `c2` receive the fibre index `u : Line₁` and
`fold` receives the folded index `v : Line₂`, allowing fibre-dependent stereographic scaling
`(1 + tNode (u, s)^2)^512` on raw C1/C2 wire leaves. -/
structure ScaledLayout (B E K P : Type) where
  zero : P
  c1 : Line₁ → P → Lane → (Fin 27 → B) × E
  c2 : Line₁ → P → Lane → Fin 2 → E
  fold : Line₂ → P → Lane → K
  path : Line₁ → List Bool
  height : ∀ i, (path i).length = 21
  distinct : Function.Injective path
  foldedPath : Line₂ → List Bool
  foldedHeight : ∀ i, (foldedPath i).length = 21
  foldedDistinct : Function.Injective foldedPath

/-- Underlying path-only `RO.Layout` sharing the exact `zero`, `path`, and `foldedPath` fields.
Used solely to reuse path/tree lookups (`RO.complete`, `RO.Paths`, `Strict.allLeaves`,
`Strict.opened`, `Run.Paths`, `Sequential.inspect`/`view`/`whole`/`agreement`), never for `fill`. -/
def ScaledLayout.pathsLayout {B E K P : Type} (L : ScaledLayout B E K P) : RO.Layout B E K P where
  zero := L.zero
  c1 := L.c1 (0, 0)
  c2 := L.c2 (0, 0)
  fold := L.fold 0
  path := L.path
  height := L.height
  distinct := L.distinct
  foldedPath := L.foldedPath
  foldedHeight := L.foldedHeight
  foldedDistinct := L.foldedDistinct

/-- Populate `Messages` from raw leaf bytes using fibre-indexed decoders `L.c1`, `L.c2`, `L.fold`. -/
def scaledFill {B E K P : Type} [Field B] [Field E] [Field K]
    (L : ScaledLayout B E K P) (T : Messages B E K) (leaves : Leaves P) : Messages B E K :=
  { T with
    base := fun i => (L.c1 i.1 (leaves.first i.1) i.2).1
    mask := fun i => (L.c1 i.1 (leaves.first i.1) i.2).2
    helpers := fun i => L.c2 i.1 (leaves.second i.1) i.2
    V := fun i => L.fold i.1 (leaves.folded i.1) i.2 }

/-- Fibre-indexed analogue of `RO.replace` (`P4/Paths.lean:78-110`): authenticated leaves agree
with the root-committed complete table on all 21 queried fibres, so `Accept` transfers verbatim. -/
theorem scaledReplace {B E K P X : Type} [Field B] [Field E] [Field K]
    [Fintype E] [Fintype K]
    (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
    (w : Coins D m) (L : ScaledLayout B E K P) (T : Messages B E K)
    (roots : Roots P X) (leaves : Leaves P)
    {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : RO.Paths D m w L.pathsLayout roots leaves l)
    (acc : Accept D A m (scaledFill L T leaves) w) :
    Accept D A m (scaledFill L T (complete L.pathsLayout roots)) w := by
  let all := complete L.pathsLayout roots
  have same (j : Fin 21) :
      let i := index D m w j
      all.first i = leaves.first i ∧ all.second i = leaves.second i ∧
      all.folded i.1 = leaves.folded i.1 := by
    obtain ⟨a, b, c⟩ := auth.paths j
    exact ⟨Root.correct ok _ auth.first a _, Root.correct ok _ auth.second b _,
      Root.correct ok _ auth.folded c _⟩
  have eq (j : Fin 21) :
      let i := index D m w j
      left D m (scaledFill L T all) w i = left D m (scaledFill L T leaves) w i ∧
      rightValue D m (scaledFill L T all) w i = rightValue D m (scaledFill L T leaves) w i := by
    obtain ⟨ha, hb, hc⟩ := same j
    dsimp only
    simp only [left, U, mix, channels, Bword, word, scaledFill, rightValue, Vchan, ha, hb, hc, and_self]
  have lEq : residual D m w (left D m (scaledFill L T all) w) =
      residual D m w (left D m (scaledFill L T leaves) w) :=
    congrArg (Polynomial.ofFn 21) (funext fun j => (eq j).1)
  have rEq : queryClaim D m (scaledFill L T all) w =
      queryClaim D m (scaledFill L T leaves) w := by
    unfold queryClaim IOP.residual
    rw [show (fun j => rightValue D m (scaledFill L T all) w (index D m w j)) =
      (fun j => rightValue D m (scaledFill L T leaves) w (index D m w j)) from
        funext fun j => (eq j).2]
  refine ⟨acc.semantic, acc.distinct, acc.first, acc.second, ?_, ?_⟩
  · rw [show complete L.pathsLayout roots = all from rfl, lEq]
    exact acc.check
  · rw [show complete L.pathsLayout roots = all from rfl, lastClaim, rEq]
    exact acc.final

/-! ### Part 2: Scaled `win`, `Restoration`, `extractable`, `transportWin`, and `decodeWire` -/

section Framework
set_option autoImplicit false
set_option maxRecDepth 4096

variable {P X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m

def scaledWin (L : ScaledLayout M F G P) (scan : Scan)
    (submit : Log P X → Submission D P X → Prop) (l : Log P X) : Prop :=
  ∃ u, submit l u ∧ RO.Paths D m u.w L.pathsLayout u.roots u.leaves l ∧
    Accept D u.A m (scaledFill L u.messages u.leaves) u.w ∧
    ¬ ∃ a, extract D m (scaledFill L u.messages (complete L.pathsLayout u.roots)) u.w
      scan u.perm u.air = some a ∧ Valid u.air a

structure ScaledRestoration (L : ScaledLayout M F G P)
    (submit : Log P X → Submission D P X → Prop)
    (sample : Sampler (Game D Record.excluded) X)
    (book : Book (Game D Record.excluded) P X) (C : Codes D) : Prop where
  recover : ∀ (l : Log P X) (u : Submission D P X), submit l u →
    RO.Paths D Record.excluded u.w L.pathsLayout u.roots u.leaves l →
    Clean (fun _ _ _ => False) l →
    RowLayout D u.A u.perm u.air ∧ Registered D Record.excluded sample book l u.w u.A C
      (scaledFill L u.messages (complete L.pathsLayout u.roots))

theorem scaledExtractable (L : ScaledLayout M F G P) (scan : Scan)
    (submit : Log P X → Submission D P X → Prop)
    (sample : Sampler (Game D Record.excluded) X)
    (book : Book (Game D Record.excluded) P X)
    (C : Codes D) (restore : ScaledRestoration D L submit sample book C)
    (l : Log P X) (ok : Clean (fault S sample book) l) : ¬ scaledWin D L scan submit l := by
  rintro ⟨u, hs, hp, ha, hx⟩
  obtain ⟨rows, reg⟩ := restore.recover l u hs hp (RO.unmarked ok)
  have accept := scaledReplace D u.A m u.w L u.messages u.roots u.leaves ok hp ha
  apply RO.explained D m sample book l u.w u.A scan u.perm u.air C rows ok reg
  refine ⟨accept, ?_⟩
  rintro ⟨_, a, _, h, v, _⟩
  exact hx ⟨a, h, v⟩

theorem scaledTransportWin (e : Fin orderF ≃ F) (u : Exchange.User)
    (decode : Packing (v2 e) S) (book : Book S Bytes (Raw (v2 e)))
    (L : ScaledLayout M F G Bytes) (order : Scan)
    (submit : Log Bytes (Raw (v2 e)) → Submission D Bytes (Raw (v2 e)) → Prop)
    (C : Codes D) (restore : ScaledRestoration D L submit (grouped (v2 e) S decode) book C)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) (E : Exchange.Trace → Prop)
    (transfer : ∀ t l, Exchange.Lift e u Q t l → Clean (fun _ _ _ => False) l →
      E t → scaledWin D L order submit l) :
    prob (event fun y => E (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q := by
  apply le_trans _ (Exchange.reduction e u D decode book bch Q)
  apply prob_mono
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨l, ⟨v⟩, ok⟩
  exact scaledExtractable D L order submit _ book C restore l ok
    (transfer _ _ v (RO.unmarked ok) hy)

def scaledCompleted (L : ScaledLayout M F G Bytes) (u : Submission D Bytes X) : Messages M F G :=
  scaledFill L u.messages (complete L.pathsLayout u.roots)

def scaledPartialMessages (L : ScaledLayout M F G Bytes) (pre : Log Bytes X)
    (key : Key Bytes) (path : List (Exchange.Cell X)) (final : Tail → G) : Messages M F G where
  base x := (L.c1 x.1 (Exchange.fromRoot L.pathsLayout path .copy (L.path x.1)) x.2).1
  mask x := (L.c1 x.1 (Exchange.fromRoot L.pathsLayout path .copy (L.path x.1)) x.2).2
  helpers x := L.c2 x.1 (Exchange.fromRoot L.pathsLayout path .theta (L.path x.1)) x.2
  V x := L.fold x.1 (Exchange.folded L.pathsLayout pre key path (L.foldedPath x.1)) x.2
  final := final
  total := 0
  semantic _ := Exchange.zeroPoly _ _
  answers := 0
  inactive := 0
  first := Exchange.zeroPoly _ _
  second := Exchange.zeroPoly _ _
  certificate _ := Exchange.zeroPoly _ _

def scaledReadPrefix (L : ScaledLayout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)
    (decode : Bytes → Tail → G) (aux : Exchange.Auxiliary D X) : Exchange.Reader D X :=
  fun pre path key => {
    T := scaledPartialMessages L pre key path (decode ((Exchange.serial key).drop 38))
    w := Exchange.coin D pick path
    auxiliary := aux pre path key }

theorem scaledDecodeWire (L : ScaledLayout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)
    (decode : Bytes → Tail → G) (aux : Exchange.Auxiliary D X)
    (l : Log Bytes X) (u : Submission D Bytes X) (b : Exchange.PathData X)
    (h : Exchange.Wire D pick decode l u b) :
    Exchange.Decoded D pick (scaledReadPrefix D L pick decode aux) b l
      (scaledCompleted D L u) u.w := by
  let z := fun i => Exchange.snap D (scaledReadPrefix D L pick decode aux) b i 0
  let T := scaledCompleted D L u
  have trees (i) (hi : i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries) :
      (z i).T.base = T.base ∧ (z i).T.mask = T.mask ∧ (z i).T.helpers = T.helpers := by
    obtain ⟨a, c⟩ := h.trees i hi
    simp only [z, T, Exchange.snap, scaledReadPrefix, scaledPartialMessages, Exchange.fromRoot,
      a, c, Exchange.rootCell, scaledCompleted, scaledFill, complete, Root.value,
      ScaledLayout.pathsLayout]
    exact ⟨trivial, trivial, trivial⟩
  have prev (i j : Test) (hj : j ≠ .masked) (hf : j ≠ .finalRounds)
      (e : Exchange.previousDraw b i j) : (z i).w j = u.w j := by
    unfold Exchange.previousDraw at e
    simp only [z, Exchange.snap, scaledReadPrefix, Exchange.coin, e, Option.bind_some,
      (h.single j hj hf).2, Option.getD_some]
  refine ⟨?_, h.semantic, h.last⟩
  intro i hi hf
  refine ⟨(h.single i hi hf).1, (h.single i hi hf).2, ?_⟩
  cases i <;> try exact True.intro
  · exact trees _ (.inl rfl)
  · exact trees _ (.inr (.inl rfl))
  · exact ⟨trees _ (.inr (.inr (.inl rfl))), prev _ _ (by decide) (by decide) h.batch⟩
  · change (z .fold₁).T.V = T.V
    simp only [z, T, Exchange.snap, scaledReadPrefix, scaledPartialMessages, Exchange.folded,
      Exchange.Absorption.key, h.current.1, h.current.2, scaledCompleted, scaledFill, complete,
      Root.value, ScaledLayout.pathsLayout]
  · refine ⟨trees _ (.inr (.inr (.inr rfl))), ?_, h.coeffs,
      prev _ _ (by decide) (by decide) h.draws.1,
      prev _ _ (by decide) (by decide) h.draws.2.1,
      prev _ _ (by decide) (by decide) h.draws.2.2⟩
    change (z .queries).T.V = T.V
    simp only [z, T, Exchange.snap, scaledReadPrefix, scaledPartialMessages, Exchange.folded,
      Exchange.Absorption.key, Exchange.fromRoot, h.fold, Exchange.rootCell, scaledCompleted,
      scaledFill, complete, Root.value, ScaledLayout.pathsLayout]

/-! ### Part 3: Scaled `Sequential`, `Run`, and `Run.Online` byte-oracle soundness -/

open Exchange.Strict
open Exchange.Strict.Sequential (Attempt Packet Agrees bodies ordered parseProof Stops
  openingsAt openedBytes firstPoly secondPoly startLast readF readG sem quad readAnswers prefixEq
  actualTruth full guide cut cutFixed view whole agreement)

def scaledMessages (L : ScaledLayout M F G Bytes) (a : Packet D) : Messages M F G where
  base x := (L.c1 x.1 (a.leaves.first x.1) x.2).1
  mask x := (L.c1 x.1 (a.leaves.first x.1) x.2).2
  helpers x := L.c2 x.1 (a.leaves.second x.1) x.2
  total := readF (a.body .eta 0) 0
  semantic := IOP.Sequential.sent (fun j => sem (a.body .masked j.val)) (a.w .masked)
    (readF (a.body .eta 0) 0)
  answers := readAnswers (a.body .ood 0) (a.body .affineBatch 0)
  inactive := readG (a.body .kappa 0) 0
  first := firstPoly D a
  V x := L.fold x.1 (a.leaves.folded x.1) x.2
  second := secondPoly D a
  final := Exchange.Payload.decode (a.body .queries 0)
  certificate := IOP.Sequential.sent (fun j => quad (a.body .finalRounds j.val))
    (lastPoint D m a.w) (startLast D a)

theorem scaledSemPrefix {L : ScaledLayout M F G Bytes} {a b : Packet D}
    (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (scaledMessages D L a).semantic i = (scaledMessages D L b).semantic i := by
  simp only [scaledMessages]
  apply IOP.Sequential.causal
  · rw [h.body .eta 0 (.inl (by decide))]
  · intro j hj
    exact congrArg sem (h.body _ _ (.inr ⟨rfl, hj⟩))
  · exact h.masked rfl

theorem scaledLastPrefix {L : ScaledLayout M F G Bytes} {a b : Packet D}
    (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (scaledMessages D L a).certificate i = (scaledMessages D L b).certificate i := by
  simp only [scaledMessages]
  apply IOP.Sequential.causal
  · unfold startLast
    rw [h.body .finalBatch 0 (.inl (by decide)), h.past .finalBatch (by decide)]
  · intro j hj
    exact congrArg quad (h.body _ _ (.inr ⟨rfl, hj⟩))
  · intro j hj
    exact congrArg D.e (h.last rfl j hj)

def scaledActualTruth (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : Payment.Truth D := fun _ i j _ =>
  let T := scaledMessages D L a
  let v := (Payment.candidates D C₀ T).choose j
  Payment.partialPoly (Payment.individual s (data D v) (a.w .copy) (a.w .theta) (a.w .equality)
    (a.w .mu) (a.w .eta)) i (prefixAt i (a.w .masked))

def scaledFull (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : Strategy S :=
  Payment.fixedStrategy D s C₀ (scaledMessages D L a) Payment.booleanRows
    (scaledActualTruth D L s C₀ a)

def scaledGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) : ∀ i, (S i).message
  | .finalRounds => (fun j _ => Payment.quadratics D s (scaledMessages D L a) a.w j
      (prefixAt j (a.w .finalRounds)) : Sequence F G 6 1 2)
  | i => play S (scaledFull D L s C₀ a) i a.w

theorem scaledTruthChain (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) (v : Tuple F) (h : listed D (scaledMessages D L a) v) :
    ∃ j, Chain (fun i => (scaledActualTruth D L s C₀ a (before S .masked a.w) i j
      (prefixAt i (a.w .masked))).val) (a.w .masked)
      (trueTotal D (Payment.completeAir s D) m a.w Payment.booleanRows v)
      (terminal D (Payment.completeAir s D) m a.w
        (trueAnswers D (Payment.completeAir s D) m a.w v)) := by
  let T := scaledMessages D L a
  obtain ⟨j, rfl⟩ := (Payment.candidates D C₀ T).choose_spec v h
  refine ⟨j, ?_⟩
  rw [Payment.answersAt, ← Payment.booleanTotal]
  exact Payment.partialChain (Payment.individual s (data D ((Payment.candidates D C₀ T).choose j))
    (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .eta)) (a.w .masked)

theorem scaledCutEq (L : ScaledLayout M F G Bytes) {a b : Packet D} {i : Test} {k : ℕ}
    (h : Agrees D a i k b) :
    cut i (scaledMessages D L a) = cut i (scaledMessages D L b) := by
  have body (j : Test) (le : j.ctorIdx ≤ i.ctorIdx) : a.body j 0 = b.body j 0 := by
    apply h.body
    rcases lt_or_eq_of_le le with l | e
    · exact .inl l
    · have inj : ∀ x y : Test, x.ctorIdx = y.ctorIdx → x = y := by decide
      exact .inr ⟨inj j i e, Nat.zero_le _⟩
  have first (le : Test.fold₀.ctorIdx ≤ i.ctorIdx) : firstPoly D a = firstPoly D b := by
    simp only [firstPoly, Exchange.Strict.Sequential.firstClaim, body _ le,
      body .ood (le_trans (by decide) le),
      body .affineBatch (le_trans (by decide) le),
      body .kappa (le_trans (by decide) le),
      h.past .kappa (lt_of_lt_of_le (by decide) le),
      h.past .affineBatch (lt_of_lt_of_le (by decide) le)]
  unfold cut
  rw [Messages.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [scaledMessages, h.first]
  · simp only [scaledMessages, h.first]
  all_goals (split; rotate_left; rfl)
  · rename_i le; simp only [scaledMessages, h.second le]
  · rename_i le; simp only [scaledMessages, body _ le]
  · rename_i le; simp only [scaledMessages, body _ le, body .ood (le_trans (by decide) le)]
  · rename_i le; simp only [scaledMessages, body _ le]
  · rename_i le; exact first le
  · rename_i le; simp only [scaledMessages, h.folded le]
  · rename_i le
    simp only [scaledMessages, secondPoly, body _ le, first (le_trans (by decide) le),
      h.past .fold₀ (lt_of_lt_of_le (by decide) le)]
  · rename_i le; simp only [scaledMessages, body _ le]

theorem scaledSameListAt (L : ScaledLayout M F G Bytes) (C₀ : Codes D) {a b : Packet D}
    (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (Payment.candidates D C₀ (scaledMessages D L a)).choose =
      (Payment.candidates D C₀ (scaledMessages D L b)).choose := by
  have eq := congrArg (fun z => (Payment.candidates D C₀ z).choose) (scaledCutEq D L h)
  exact eq

theorem scaledBlockGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (h : Agrees D a i 0 b) :
    scaledGuide D L s C₀ a i = play S (scaledFull D L s C₀ b) i b.w := by
  have hx : scaledGuide D L s C₀ a i = play S (scaledFull D L s C₀ a) i a.w := by
    cases i <;> first | contradiction | rfl
  rw [hx, play, play, Exchange.Strict.Sequential.sameHistory h]
  unfold scaledFull
  rw [cutFixed s C₀ _ i hm hf _ (scaledActualTruth D L s C₀ b), scaledCutEq D L h]
  exact (cutFixed s C₀ _ i hm hf _ _ _).symm

theorem scaledMaskedGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Fin 10) (h : Agrees D a .masked i.val b) :
    (scaledGuide D L s C₀ a .masked : Rounds F).sent i 0 = (scaledMessages D L b).semantic i ∧
    ∀ j, (scaledGuide D L s C₀ a .masked : Rounds F).truth i j 0 =
      scaledActualTruth D L s C₀ b (before S .masked b.w) i j 0 := by
  refine ⟨scaledSemPrefix D i h, ?_⟩
  intro j
  have eq := prefixEq i _ _ (h.masked rfl)
  change scaledActualTruth D L s C₀ a (before S .masked a.w) i j 0 = _
  simp (disch := decide) only [scaledActualTruth, scaledSameListAt D L C₀ i h, h.past, eq]

theorem scaledEndGuide (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    {a b : Packet D} (i : Fin 6) (h : Agrees D a .finalRounds i.val b) :
    (scaledGuide D L s C₀ a .finalRounds : Sequence F G 6 1 2) i 0 =
    (play S (scaledFull D L s C₀ b) .finalRounds b.w : Sequence F G 6 1 2)
      i (prefixAt i (b.w .finalRounds)) := by
  have eq := prefixEq i _ _ (h.last rfl)
  have hw : lastWeight D (Payment.completeAir s D) m a.w =
      lastWeight D (Payment.completeAir s D) m
        (Payment.extend D .finalRounds (before S .finalRounds b.w)) := by
    have hlw : ∀ (A' : Air F G) (w₁ w₂ : Coins D m),
        (∀ j : Test, j.ctorIdx < Test.finalRounds.ctorIdx → w₁ j = w₂ j) →
        lastWeight D A' m w₁ = lastWeight D A' m w₂ := by
      intro A' w₁ w₂ hp
      have h1 : w₁ .masked = w₂ .masked := hp .masked (by decide)
      have h2 : w₁ .ood = w₂ .ood := hp .ood (by decide)
      have h3 : w₁ .kappa = w₂ .kappa := hp .kappa (by decide)
      have h4 : w₁ .fold₀ = w₂ .fold₀ := hp .fold₀ (by decide)
      have h5 : w₁ .fold₁ = w₂ .fold₁ := hp .fold₁ (by decide)
      have h6 : w₁ .queries = w₂ .queries := hp .queries (by decide)
      have h7 : w₁ .residual = w₂ .residual := hp .residual (by decide)
      have h8 : w₁ .finalBatch = w₂ .finalBatch := hp .finalBatch (by decide)
      have hpts : points D m w₁ = points D m w₂ := by unfold points; rw [h2]
      have hwts : weights D A' m w₁ = weights D A' m w₂ := by
        funext r; unfold weights; rw [h1, hpts, h3]
      have hfold : IOP.folded D A' m w₁ = IOP.folded D A' m w₂ := by
        unfold IOP.folded; rw [hwts, h4, h5]
      have hix : IOP.index D m w₁ = IOP.index D m w₂ := by
        funext k; unfold IOP.index; rw [h6]
      have hrho : rho D m w₁ = rho D m w₂ := by
        unfold rho; exact congrArg D.e h7
      have hq : query D A' m w₁ = query D A' m w₂ := by
        funext r; unfold query IOP.residual; rw [hrho, hix]
      unfold lastWeight; rw [hfold, hq, h8]
    exact hlw (Payment.completeAir s D) _ _ fun j hj =>
      (h.past j hj).trans (Payment.earlierCoin D b.w j .finalRounds hj).symm
  have fy : (scaledMessages D L a).final = (scaledMessages D L b).final :=
    congrArg Exchange.Payload.decode (h.body .queries 0 (.inl (by decide)))
  funext j
  apply Subtype.ext
  unfold scaledGuide play scaledFull Payment.fixedStrategy Payment.quadratics
  dsimp only
  simp only [eq, fy, scaledLastPrefix D i h, hw]

theorem scaledAligned (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (a : Packet D) (p : Strategy S)
    (blocks : ∀ i, i ≠ .masked → i ≠ .finalRounds →
      msg D m a.w p i = play S (scaledFull D L s C₀ a) i a.w)
    (masked : msg D m a.w p .masked = play S (scaledFull D L s C₀ a) .masked a.w)
    (last : ∀ j, (msg D m a.w p .finalRounds : Sequence F G 6 1 2) j
      (prefixAt j (a.w .finalRounds)) =
      (play S (scaledFull D L s C₀ a) .finalRounds a.w : Sequence F G 6 1 2) j
        (prefixAt j (a.w .finalRounds))) :
    Tables D (Payment.completeAir s D) m (scaledMessages D L a) a.w p
      Payment.booleanRows (Payment.links s) := by
  have t := Payment.tables D s C₀ (scaledMessages D L a) Payment.booleanRows
    (scaledActualTruth D L s C₀ a) a.w (fun v h _ => scaledTruthChain D L s C₀ a v h)
  obtain ⟨z, hz, rec⟩ := t.final.partialSums
  refine ⟨⟨t.final.evaluation, ?_, ?_, z, hz, ?_⟩, ?_, ?_, ?_, ?_, ?_, t.endpoint, ?_, ?_⟩
  · rw [blocks .residual (by decide) (by decide)]; exact t.final.residuals
  · rw [blocks .finalBatch (by decide) (by decide)]; exact t.final.pair
  · intro i; rw [last i]; exact rec i
  · rw [blocks .affineBatch (by decide) (by decide)]; exact t.parity
  · rw [blocks .affineBatch (by decide) (by decide)]; exact t.values
  · rw [blocks .kappa (by decide) (by decide)]; exact t.kappa
  · rw [blocks .fold₀ (by decide) (by decide)]; exact t.first
  · rw [blocks .fold₁ (by decide) (by decide)]; exact t.second
  · intro v h code
    obtain ⟨r, e, u, q, b, c⟩ := t.semantic v h code
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blocks .theta (by decide) (by decide)]; exact r
    · rw [blocks .equality (by decide) (by decide)]; exact e
    · rw [blocks .mu (by decide) (by decide)]; exact u
    · rw [blocks .eta (by decide) (by decide)]; exact q
    · rw [masked]; exact b
    · rw [masked]; exact c
  · obtain ⟨r, e, u, q⟩ := t.copy
    refine ⟨r, e, ?_, q⟩
    rw [blocks .copy (by decide) (by decide)]; exact u

def scaledAux (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes) (s : Payment.Statement)
    (C₀ : Codes D) (packing : Packing (v2 e) (Game D Record.excluded)) :
    Exchange.Auxiliary D (Raw (v2 e)) :=
  fun pre path key =>
    scaledGuide D L s C₀ (Exchange.Strict.Sequential.inspect L.pathsLayout D
      (grouped (v2 e) S packing) pre path key)

theorem scaledRegistration {Q : ℕ} {u : Exchange.User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
    (L : ScaledLayout M F G Bytes) (s : Payment.Statement) (C₀ : Codes D)
    (packing : Packing (v2 e) (Game D Record.excluded))
    (c : Claim D Q) {l : Log Bytes (Raw (v2 e))} (v : Exchange.Lift e u Q t l)
    (hr : Read e D packing t c) (ho : ordered t c.script) :
    Tables D (Payment.completeAir s D) m (scaledMessages D L (whole L.pathsLayout D c v)) c.w
      (Exchange.combine D (scaledReadPrefix D L (grouped (v2 e) S packing) Exchange.Payload.decode
        (scaledAux D e L s C₀ packing)) (calls D c v))
      Payment.booleanRows (Payment.links s) := by
  apply scaledAligned D L s C₀ (whole L.pathsLayout D c v)
  · intro i hm hf
    have h := scaledBlockGuide D L s C₀ i hm hf
      (agreement v hr ho (i := i) (k := 0) (by cases i <;> decide) L.pathsLayout)
    cases i <;> first | contradiction | exact h
  · have h (i : Fin 10) := scaledMaskedGuide D L s C₀ i
      (agreement v hr ho (i := .masked) (k := i.val) i.isLt L.pathsLayout)
    refine congrArg₂ Rounds.mk ?_ ?_
    · exact funext fun i => funext fun _ => (h i).1
    · exact funext fun i => funext fun j => funext fun _ => (h i).2 j
  · intro j
    exact scaledEndGuide D L s C₀ j
      (agreement v hr ho (i := .finalRounds) (k := j.val) j.isLt L.pathsLayout)

/-! #### Scaled Sequential, Strict Run, and Online byte-oracle theorems -/

def scaledClaim {Q : ℕ} (L : ScaledLayout M F G Bytes) (t : Exchange.Trace) (r : Attempt D Q) :
    Claim D Q where
  script := r.script
  w := r.w
  leaves := r.leaves
  messages := scaledMessages D L ⟨bodies t r.script, r.leaves, r.w⟩

theorem read_scaledClaim_iff {Q : ℕ} (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (t : Exchange.Trace) (r : Attempt D Q) :
    Read e D packing t (scaledClaim D L t r) ↔
      Read e D packing t (Exchange.Strict.Sequential.claim D L.pathsLayout t r) := by
  constructor <;> intro h <;> exact ⟨h.single, h.sem, h.last, h.trees, h.fold, h.batch, h.draws, h.payload⟩

def scaledReadsProof {Q : ℕ} (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (t : Exchange.Trace) (r : Attempt D Q) :=
  Read e D packing t (scaledClaim D L t r) ∧ ordered t r.script

def scaledLoses {Q : ℕ} (L : ScaledLayout M F G Bytes) (p : Payment.Public) (scan : Scan)
    (t : Exchange.Trace) (r : Attempt D Q) :=
  let c := scaledClaim D L t r
  opened D L.pathsLayout t c ∧
  Accept D (Payment.completeAir p.toStatement D) m (scaledFill L c.messages r.leaves) r.w ∧
  ¬ ∃ x, extract D m (scaledFill L c.messages (allLeaves D L.pathsLayout t c)) r.w scan
    Payment.perm (Payment.relation p.toStatement D) = some x ∧
    Valid (Payment.relation p.toStatement D) x

def scaledSeqFailure (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (p : Payment.Public) (scan : Scan)
    (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧ ∃ a : Attempt D Q,
    scaledReadsProof D e L packing z a ∧ scaledLoses D L p scan z a

def scaledSubmissions (u : Exchange.User) (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (p : Payment.Public) (Q : ℕ)
    (log : Log Bytes (Raw (v2 e))) (f : Submission D Bytes (Raw (v2 e))) :=
  ∃ z, ∃ w : Exchange.Lift e u Q z log, ∃ a : Attempt D Q,
    scaledReadsProof D e L packing z a ∧ submission D (scaledClaim D L z a) w p.toStatement = f

theorem scaledRestore (u : Exchange.User) (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (p : Payment.Public) (C₀ : Codes D)
    (Q : ℕ) :
    let sample := grouped (v2 e) S packing
    let reader := scaledReadPrefix D L sample Exchange.Payload.decode
      (scaledAux D e L p.toStatement C₀ packing)
    ScaledRestoration D L (scaledSubmissions D u e L packing p Q) sample
      (Exchange.book D C₀ reader) C₀ := by
  dsimp only
  constructor
  rintro log f ⟨z, w, a, ⟨hr, ho⟩, rfl⟩ _ ok
  let x := scaledClaim D L z a
  let T := scaledCompleted D L (submission D x w p.toStatement)
  let b := calls D x w
  let sample := grouped (v2 e) S packing
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode
    (scaledAux D e L p.toStatement C₀ packing)
  have h := scaledDecodeWire D L sample Exchange.Payload.decode
    (scaledAux D e L p.toStatement C₀ packing) _ _ _ (wiring D packing x w p.toStatement hr)
  exact ⟨Payment.layout p.toStatement D (Payment.completeAir p.toStatement D),
    Exchange.constant D T, Exchange.combine D reader b,
    Payment.booleanRows, Payment.links p.toStatement, (Exchange.playback D T a.w).symm,
    scaledRegistration D L p.toStatement C₀ packing x w hr ho,
    Exchange.reconstruct D sample reader b log T a.w C₀ ok h⟩

theorem scaledSequentialPaymentBound (u : Exchange.User) (e : Fin orderF ≃ F)
    (L : ScaledLayout M F G Bytes) (packing : Packing (v2 e) (Game D Record.excluded))
    (p : Payment.Public) (scan : Scan) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledSeqFailure D e L packing p scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let sample := grouped (v2 e) S packing
  let reader := scaledReadPrefix D L sample Exchange.Payload.decode
    (scaledAux D e L p.toStatement C₀ packing)
  refine ⟨scaledTransportWin D e u packing (Exchange.book D C₀ reader) L scan _ C₀
    (scaledRestore D u e L packing p C₀ Q) bch Q _ ?_, factor_small, factor_read⟩
  rintro z log w ok ⟨_, a, h, op, acc, hx⟩
  let x := scaledClaim D L z a
  have hp := paths D packing L.pathsLayout p x w h.1 op
  refine ⟨submission D x w p.toStatement, ⟨z, w, a, h, rfl⟩, hp, acc, ?_⟩
  rw [completeBytes D L.pathsLayout p x w ok hp]
  exact hx

def scaledSeqWireFailure (e : Fin orderF ≃ F) (L : ScaledLayout M F G Bytes)
    (packing : Packing (v2 e) (Game D Record.excluded)) (p : Payment.Public) (scan : Scan)
    (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (a : Attempt D Q) (x pubBytes claims : Bytes) (stops : Stops),
    parseProof z a.script x claims stops pubBytes ≠ none ∧
    openedBytes D x a ∧
    (let t := (scaledClaim D L z a).messages
     readG claims 0 = secondOut D m t a.w ∧ readG claims 1 = queryClaim D m t a.w) ∧
    scaledReadsProof D e L packing z a ∧ scaledLoses D L p scan z a

theorem scaledSequentialByteOracle (u : Exchange.User) (e : Fin orderF ≃ F)
    (L : ScaledLayout M F G Bytes) (packing : Packing (v2 e) (Game D Record.excluded))
    (p : Payment.Public) (scan : Scan) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledSeqWireFailure D e L packing p scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  obtain ⟨h, r⟩ := scaledSequentialPaymentBound D u e L packing p scan C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h, r⟩
  intro y hy
  obtain ⟨p₀, a, _, _, _, _, _, _, _, hr, hx⟩ := occurs.mp hy
  exact occurs.mpr ⟨p₀, a, hr, hx⟩

def scaledRunAccepts {Q : ℕ} (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (t : Exchange.Trace) (a : Attempt D Q) (p : Payment.Public) (env : Run.Envelope)
    (x claims : Bytes) (stops : Stops) :=
  let c := scaledClaim D L t a
  parseProof t a.script x claims stops (Run.publicBytes p env) ≠ none ∧
  Run.Execution e D (Run.inRounds e D packing) t a ∧
  (∃ perm c₁ c₂ v, Run.Nodes D t a x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m c.messages a.w ∧
  readG claims 1 = queryClaim D m c.messages a.w ∧
  Accept D (Payment.completeAir p.toStatement D) m (scaledFill L c.messages a.leaves) a.w

def scaledRunWireFailure (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (r : Attempt D Q) (x claims : Bytes) (stops : Stops),
    scaledRunAccepts D e packing L z r p env x claims stops ∧
    ¬ ∃ y, extract D m (scaledFill L (scaledClaim D L z r).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z r))) r.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

theorem scaledRunByteOracle (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (u : Exchange.User)
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledRunWireFailure D e packing L p env scan Q
        (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  obtain ⟨h, r⟩ := scaledSequentialPaymentBound D u e L (Run.inRounds e D packing) p scan C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h, r⟩
  intro y hy
  obtain ⟨valid, a, x, cl, stops, ⟨parsed, exec, ⟨perm, c₁, c₂, v, nodes⟩, _, _, acc⟩, miss⟩ :=
    occurs.mp hy
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp parsed
  have hread := Run.read e D _ L.pathsLayout _ a (Run.orderSpec e D packing) exec x cl _ stops z hz
  have hop := Run.openings D L.pathsLayout _ a hp nodes
  exact occurs.mpr ⟨valid, a, ⟨(read_scaledClaim_iff D e L _ _ a).mpr hread.1, hread.2⟩, hop, acc, miss⟩

def scaledOnlineAccepted {Q : ℕ} (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t e l)
    (success : ∀ i, (Run.Online.readCoins e D packing t log i).isSome) (leaves : Leaves Bytes)
    (p : Payment.Public) (env : Run.Envelope) (x claims : Bytes) (stops : Stops) :=
  let r := Run.Online.attempt e D packing t log success leaves
  let c := scaledClaim D L t r
  parseProof t (Run.script log) x claims stops (Run.publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Run.Nodes D t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m c.messages r.w ∧
  readG claims 1 = queryClaim D m c.messages r.w ∧
  Accept D (Payment.completeAir p.toStatement D) m (scaledFill L c.messages leaves) r.w

def scaledOnlineWireFailure (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z e l)
    (success : ∀ i, (Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    scaledOnlineAccepted D e packing L z log success leaves p env x claims stops ∧
    let a := Run.Online.attempt e D packing z log success leaves
    ¬ ∃ y, extract D m (scaledFill L (scaledClaim D L z a).messages
      (allLeaves D L.pathsLayout z (scaledClaim D L z a))) a.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

theorem scaledOnlineByteOracle (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D Record.excluded)) (L : ScaledLayout M F G Bytes)
    (p : Payment.Public) (env : Run.Envelope) (scan : Scan) (u : Exchange.User)
    (hp : Run.Paths L.pathsLayout) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledOnlineWireFailure D e packing L p env scan Q
        (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  obtain ⟨h, r⟩ := scaledRunByteOracle D e packing L p env scan u hp C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h, r⟩
  intro z hz
  obtain ⟨v, l, a, succ, w, x, cl, st, ⟨parse, nodes, g, hcl, acc⟩, miss⟩ := occurs.mp hz
  exact occurs.mpr ⟨v, Run.Online.attempt e D packing _ a succ w, x, cl, st,
    ⟨parse, Run.Online.execution e D packing _ a succ w, nodes, g, hcl, acc⟩, miss⟩

end Framework

/-! ### Part 4: Concrete V2 stereographically scaled wire layout `v2ScaledLayout` -/

/-- Stereographic clearing factor `d_s(u) = (1 + tNode (u, s)^2)^512` in `M = ZMod (2^31 - 1)`. -/
def dFactor (u : Line₁) (s : Lane) : M :=
  (1 + Geom.tNode (u, s) ^ 2) ^ 512

theorem dFactor_ne_zero (u : Line₁) (s : Lane) : dFactor u s ≠ 0 :=
  pow_ne_zero 512 (Geom.one_add_sq_ne_zero_M (Geom.tNode (u, s)))

/-- Purely algebraic lemma over `M = ZMod (2^31 - 1)`: for any nonzero `t : M`,
`(1 + t^2)^512 ≠ 1`. Kept polymorphic in `t : M` so kernel reduction never touches `fibrePt`. -/
private theorem one_add_sq_pow512_ne_one {t : M} (ht : t ≠ 0) : (1 + t ^ 2) ^ 512 ≠ 1 := by
  intro ha512
  have ha_ne : (1 + t ^ 2 : M) ≠ 0 := Geom.one_add_sq_ne_zero_M t
  have hord1 : orderOf (1 + t ^ 2 : M) ∣ 512 := orderOf_dvd_of_pow_eq_one ha512
  have hord2 : orderOf (1 + t ^ 2 : M) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne)
  have hgcd : Nat.gcd 512 (p - 1) = 2 := by
    have hodd : ¬ (2 ∣ 2 ^ 30 - 1) := by norm_num
    have hcop : Nat.Coprime (2 ^ 8) (2 ^ 30 - 1) :=
      Nat.Coprime.pow_left 8 (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
    have h512 : (512 : ℕ) = 2 * 2 ^ 8 := by norm_num
    have hp1 : p - 1 = 2 * (2 ^ 30 - 1) := by unfold p; norm_num
    rw [h512, hp1, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hord_gcd : orderOf (1 + t ^ 2 : M) ∣ 2 := hgcd ▸ Nat.dvd_gcd hord1 hord2
  have ha_sq : (1 + t ^ 2 : M) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_gcd
  rcases sq_eq_one_iff.mp ha_sq with hpos | hneg
  · have ht2 : t ^ 2 = 0 := by linear_combination hpos
    exact ht (sq_eq_zero_iff.mp ht2)
  · have ht2 : t ^ 2 = -2 := by linear_combination hneg
    have h231 : ((2 : M) ^ 31) = 1 := by
      have hp0 : ((p : ℕ) : M) = 0 := ZMod.natCast_self p
      have hnat : (2 ^ 31 : ℕ) = p + 1 := by unfold p; norm_num
      have hcast := congrArg (fun n : ℕ => (n : M)) hnat
      push_cast at hcast
      rw [hp0, zero_add] at hcast
      exact hcast
    have h2sq : ((2 : M) ^ 16) ^ 2 = 2 := by
      rw [← pow_mul, show (16 * 2 : ℕ) = 31 + 1 by norm_num, pow_add, h231, one_mul, pow_one]
    have h2ne : (2 : M) ≠ 0 := Geom.two_ne_zero_M
    have hsq_neg1 : (t * ((2 : M) ^ 16)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, ht2, inv_pow, h2sq]
      field_simp [h2ne]
    exact Geom.one_add_sq_ne_zero_M (t * ((2 : M) ^ 16)⁻¹) (by linear_combination hsq_neg1)

theorem tNode_ne_zero (u : Line₁) (s : Lane) : Geom.tNode (u, s) ≠ 0 := by
  intro ht
  have h1 : V2.ZK.Honest.Trial.Domain.power (Geom.storedExp (u, s)) = (1, 0) := by
    rw [← Geom.storedPt_eq_power, ← Geom.fromStereo_tNode, ht]
    simp [Geom.fromStereo]
  have hdvd : 2 ^ 31 ∣ Geom.storedExp (u, s) := (Geom.power_eq_one_iff _).mp h1
  have hlt : Geom.storedExp (u, s) < 2 ^ 31 := Geom.storedExp_lt (u, s)
  have hpos : 0 < Geom.storedExp (u, s) := by
    unfold Geom.storedExp Geom.fibreExp
    dsimp only
    have hlt_rev := Geom.rev_lt 21 (Geom.fibreIdx u)
    split_ifs <;> omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- On every V2 circle fibre `u` and lane `s`, `(1 + tNode (u, s)^2)^512 ≠ 1` in `M`, proving
that stereographic rescaling is genuinely nontrivial across the entire domain. -/
theorem dFactor_ne_one (u : Line₁) (s : Lane) : dFactor u s ≠ 1 :=
  one_add_sq_pow512_ne_one (tNode_ne_zero u s)

/-- Concrete Aspis V2 stereographically scaled wire leaf layout.
Reads raw unscaled C1, C2, and folded leaf bytes at the exact pinned offsets (`f5w24_format.rs`)
and multiplies C1 and C2 lanes by `dFactor u s = (1 + tNode (u, s)^2)^512` so `scaledFill`
populates `Messages` in cleared stereographic coordinates matching `v2Geometry`. -/
def v2ScaledLayout : ScaledLayout M F G Bytes where
  zero := []
  c1 u x s :=
    let baseOff := 2 + 128 * s.val
    let d := dFactor u s
    (fun j : Fin 27 => d * (Exchange.Payload.word x (baseOff + 4 * j.val) : M),
     Geom.bHom d * Geom.decodeFAt x (baseOff + 108))
  c2 u x s h :=
    Geom.bHom (dFactor u s) * Geom.decodeFAt x (2 + 40 * s.val + 20 * h.val)
  fold _ x s := Geom.decodeGAt x (2 + 40 * s.val)
  path i := Exchange.Strict.Run.path (Exchange.line i).val 21
  height i := Geom.v2Layout.height i
  distinct _ _ h := Geom.v2Layout.distinct h
  foldedPath i := Exchange.Strict.Run.path i.val 21
  foldedHeight i := Geom.v2Layout.foldedHeight i
  foldedDistinct _ _ h := Geom.v2Layout.foldedDistinct h

theorem v2ScaledLayout_paths : Exchange.Strict.Run.Paths v2ScaledLayout.pathsLayout where
  main _ := rfl
  folded _ := rfl

/-! ### Part 5: Exact cancellation of `(1 + t^2)^512` and agreement with raw `fold::phi` -/

/-- Raw unscaled wire column evaluation decoded directly from C1/C2 leaf bytes (no `dFactor`). -/
def rawWord (leaves : Leaves Bytes) (i : Circle) (j : Col) : F :=
  if j.val < 27 then
    Geom.bHom (Exchange.Payload.word (leaves.first i.1) (2 + 128 * i.2.val + 4 * j.val) : M)
  else if j.val < 29 then
    Geom.decodeFAt (leaves.second i.1) (2 + 40 * i.2.val + 20 * (j.val - 27))
  else
    Geom.decodeFAt (leaves.first i.1) (2 + 128 * i.2.val + 108)

/-- Raw unscaled `G`-affine batched evaluation at circle point `i = (u, s)`. -/
def rawBword (leaves : Leaves Bytes) (w : Coins Geom.v2Geometry Record.excluded) (i : Circle) : G :=
  IOP.batch (w .affineBatch : Coeff G) (fun j => Geom.eHom (rawWord leaves i j))

/-- The pinned verifier's raw four-point circle butterfly `fold::phi` (`fold.rs:15-26`,
`f5w24_one_tx.rs:84-90,118-125`, `AspisV2/Funs.lean:24256`) on unscaled lane values. -/
def rawFoldPhi (u : Line₁) (v : Lane → G) (j : Lane) : G :=
  let xu : G := Geom.toG (Geom.fibrePt u).1
  let yu : G := Geom.toG (Geom.fibrePt u).2
  if j.val = 0 then (v 0 + v 1 + v 2 + v 3) / 4
  else if j.val = 1 then (v 0 - v 1 - v 2 + v 3) / (4 * yu)
  else if j.val = 2 then (v 0 + v 1 - v 2 - v 3) / (4 * xu)
  else (v 0 - v 1 + v 2 - v 3) / (4 * xu * yu)

theorem v2ScaledLayout_word_eq (T : Messages M F G) (leaves : Leaves Bytes) (i : Circle) (j : Col) :
    IOP.word Geom.v2Geometry (scaledFill v2ScaledLayout T leaves) i j =
      Geom.bHom (dFactor i.1 i.2) * rawWord leaves i j := by
  unfold IOP.word rawWord scaledFill v2ScaledLayout
  dsimp only
  split_ifs with h1 h2
  · exact map_mul Geom.bHom _ _
  · rfl
  · rfl

theorem v2ScaledLayout_Bword_eq (T : Messages M F G) (leaves : Leaves Bytes)
    (w : Coins Geom.v2Geometry Record.excluded) (u : Line₁) (s : Lane) :
    IOP.Bword Geom.v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w (u, s) =
      (1 + Geom.toG (Geom.tNode (u, s)) ^ 2) ^ 512 * rawBword leaves w (u, s) := by
  unfold IOP.Bword rawBword IOP.batch
  have hd : Geom.eHom (Geom.bHom (dFactor u s)) = (1 + Geom.toG (Geom.tNode (u, s)) ^ 2) ^ 512 := by
    unfold dFactor Geom.toG
    simp only [RingHom.comp_apply, map_pow, map_add, map_one]
  change Geom.eHom (IOP.word Geom.v2Geometry (scaledFill v2ScaledLayout T leaves) (u, s) 0) +
      ∑ j : Fin 29, (w .affineBatch : Coeff G) j *
        Geom.eHom (IOP.word Geom.v2Geometry (scaledFill v2ScaledLayout T leaves) (u, s) j.succ) =
      (1 + Geom.toG (Geom.tNode (u, s)) ^ 2) ^ 512 *
        (Geom.eHom (rawWord leaves (u, s) 0) +
          ∑ j : Fin 29, (w .affineBatch : Coeff G) j * Geom.eHom (rawWord leaves (u, s) j.succ))
  simp only [v2ScaledLayout_word_eq, map_mul, hd]
  generalize (1 + Geom.toG (Geom.tNode (u, s)) ^ 2) ^ 512 = d
  rw [mul_add, Finset.mul_sum]
  exact congrArg (d * Geom.eHom (rawWord leaves (u, s) 0) + ·)
    (Finset.sum_congr rfl fun j _ =>
      (mul_left_comm d ((w .affineBatch : Coeff G) j) (Geom.eHom (rawWord leaves (u, s) j.succ))).symm)

/-- Core seam closure theorem: applying `v2Geometry.inv₀` to `scaledFill v2ScaledLayout` cancels
`(1 + tNode (u, s)^2)^512` identically and equals `fold::phi` on the raw unscaled C1/C2 wire
bytes (`f5w24_one_tx.rs:100-130`, `AspisV2/Funs.lean:24256`). -/
theorem v2ScaledLayout_U_eq_raw_phi (T : Messages M F G) (leaves : Leaves Bytes)
    (w : Coins Geom.v2Geometry Record.excluded) (j : Lane) (u : Line₁) :
    IOP.U Geom.v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w j u =
      rawFoldPhi u (fun s => rawBword leaves w (u, s)) j := by
  unfold IOP.U IOP.channels
  have hfun : (fun k => IOP.Bword Geom.v2Geometry Record.excluded
        (scaledFill v2ScaledLayout T leaves) w (u, k)) =
      (fun k => (1 + Geom.toG (Geom.tNode (u, k)) ^ 2) ^ 512 * rawBword leaves w (u, k)) :=
    funext fun k => v2ScaledLayout_Bword_eq T leaves w u k
  rw [hfun]
  exact Geom.v2Geometry_inv₀_matches_phi u (fun k => rawBword leaves w (u, k)) j

/-! ### Part 6: Honest unscaled circle codeword round-trip through `v2ScaledLayout` -/

/-- Unscaled circle evaluation `((circleBasis K).poly c).eval t / (1 + t^2)^512` written onto
the wire by the honest V2 prover for a circle codeword `c : IOP.Row → K`. -/
def honestCircleWireVal {K : Type} [Field K] (φ : M →+* K) (c : IOP.Row → K) (i : Circle) : K :=
  ((Geom.circleBasis K).poly c).eval (φ (Geom.tNode i)) /
    φ (dFactor i.1 i.2)

/-- Encoding 27 base circle codewords and 1 quintic mask codeword in unscaled form into a
canonical 546-byte C1 leaf and decoding via `v2ScaledLayout.c1 u` recovers the exact cleared
`circleBasis` evaluations `((circleBasis _).poly c).eval (tNode (u, s))`. -/
theorem v2ScaledLayout_honest_c1 (u : Line₁)
    (baseC : Fin 27 → IOP.Row → M) (maskC : IOP.Row → F) (salt : Bytes) (s : Lane) :
    let leaf := encodeC1Leaf (fun r =>
      (fun j => honestCircleWireVal (RingHom.id M) (baseC j) (u, r),
       Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom maskC (u, r)))) salt
    (v2ScaledLayout.c1 u leaf s).1 = (fun j => ((Geom.circleBasis M).poly (baseC j)).eval (Geom.tNode (u, s))) ∧
    (v2ScaledLayout.c1 u leaf s).2 = ((Geom.circleBasis F).poly maskC).eval (Geom.bHom (Geom.tNode (u, s))) := by
  intro leaf
  have hdm : dFactor u s ≠ 0 := dFactor_ne_zero u s
  have hdf : Geom.bHom (dFactor u s) ≠ 0 :=
    fun h => hdm (Geom.bHom.injective (h.trans (map_zero Geom.bHom).symm))
  constructor
  · funext j
    change dFactor u s * (u32Le leaf (2 + 128 * s.val + 4 * j.val) : M) = _
    rw [u32Le_encodeC1Leaf_base, ZMod.natCast_zmod_val]
    unfold honestCircleWireVal
    simp only [RingHom.id_apply]
    exact mul_div_cancel₀ _ hdm
  · change Geom.bHom (dFactor u s) * Geom.decodeFAt leaf (2 + 128 * s.val + 108) = _
    have hdec : Geom.decodeFAt leaf (2 + 128 * s.val + 108) =
        honestCircleWireVal Geom.bHom maskC (u, s) := by
      unfold Geom.decodeFAt
      have hcoords : (fun k : Fin 5 =>
            (Exchange.Payload.word leaf (2 + 128 * s.val + 108 + 4 * k.val) : M)) =
          Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom maskC (u, s)) := by
        funext k
        rw [← u32Le_eq_word, u32Le_encodeC1Leaf_mask, ZMod.natCast_zmod_val]
      rw [hcoords, Equiv.symm_apply_apply]
    rw [hdec]
    unfold honestCircleWireVal
    exact mul_div_cancel₀ _ hdf

/-- Encoding the 2 quintic helper codewords `(H1, H2)` in unscaled form into a canonical 194-byte
C2 leaf and decoding via `v2ScaledLayout.c2 u` recovers the exact cleared `circleBasis` evaluations. -/
theorem v2ScaledLayout_honest_c2 (u : Line₁) (helperC : Fin 2 → IOP.Row → F) (salt : Bytes)
    (s : Lane) (h : Fin 2) :
    let leaf := encodeC2Leaf (fun r hi =>
      Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom (helperC hi) (u, r))) salt
    v2ScaledLayout.c2 u leaf s h =
      ((Geom.circleBasis F).poly (helperC h)).eval (Geom.bHom (Geom.tNode (u, s))) := by
  intro leaf
  have hdm : dFactor u s ≠ 0 := dFactor_ne_zero u s
  have hdf : Geom.bHom (dFactor u s) ≠ 0 :=
    fun h0 => hdm (Geom.bHom.injective (h0.trans (map_zero Geom.bHom).symm))
  change Geom.bHom (dFactor u s) * Geom.decodeFAt leaf (2 + 40 * s.val + 20 * h.val) = _
  have hdec : Geom.decodeFAt leaf (2 + 40 * s.val + 20 * h.val) =
      honestCircleWireVal Geom.bHom (helperC h) (u, s) := by
    unfold Geom.decodeFAt
    have hcoords : (fun k : Fin 5 =>
          (Exchange.Payload.word leaf (2 + 40 * s.val + 20 * h.val + 4 * k.val) : M)) =
        Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom (helperC h) (u, s)) := by
      funext k
      rw [← u32Le_eq_word, u32Le_encodeC2Leaf, ZMod.natCast_zmod_val]
    rw [hcoords, Equiv.symm_apply_apply]
  rw [hdec]
  unfold honestCircleWireVal
  exact mul_div_cancel₀ _ hdf

#print axioms scaledReplace
#print axioms scaledExtractable
#print axioms scaledTransportWin
#print axioms scaledDecodeWire
#print axioms scaledRegistration
#print axioms scaledSequentialPaymentBound
#print axioms scaledSequentialByteOracle
#print axioms scaledRunByteOracle
#print axioms scaledOnlineByteOracle
#print axioms dFactor_ne_zero
#print axioms dFactor_ne_one
#print axioms v2ScaledLayout
#print axioms v2ScaledLayout_paths
#print axioms v2ScaledLayout_Bword_eq
#print axioms v2ScaledLayout_U_eq_raw_phi
#print axioms v2ScaledLayout_honest_c1
#print axioms v2ScaledLayout_honest_c2

end V2.Sound.GeomDec
