import AspisPrivacyInstance48P
import AspisPrivacyCertificate48P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate49.lean (sha256 0d0e90e0034709be): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 5 (suffix 49).

PART A (game identification).  The lane's theorems (privacy_final48b, compose_mixture48) bound
|mass real - baseline| for ABSTRACT predicates real / preAny / hit and a conditional `off` premise.
Here those predicates are instantiated by the PrivacyGame5 objects:
  real  := the G1 event of the cache-mode experiment (G1 and G0 have the same mass: hop01),
  observe := the ideal G4 bit at the shared context sigma = h|S, with det,
  aliasE / preAny / hit := PrivacyGame.Chain.Alias / PreAny / Hit (PrivacyGame5 lines 427-443).
game_off49 is the POINTWISE identification (G1 = G4 on the fresh output off Alias, PreAny, Hit, given B1),
game_final49 is the mixture bound over the full table h and the coin c, stated on the game's own
Space (full uniform table x coin x tape), conclusion on mass weight (G0 true).
What is NOT done here is the identification of the real-call carriers with these generic objects;
that difference is listed in INSTANCE-RESULT.md. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate49P
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Game
variable {A B Pi R C : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]

/-- (1) Pointwise identification: off the three game events, the real G1 bit is the ideal G4 bit
evaluated at the fresh output.  Uses hop12_point, hop23_point and removed_programmed unchanged. -/
theorem game_off49 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N)
    (off : ¬(Alias S p x ∨ PreAny S p d x ∨ Hit S p det d x)) :
    G1 S p d x = G4 det d (x.1, (freshRun S p x).output) := by
  have h12 := hop12_point S p d x (fun h => off (by tauto))
  have h23 := hop23_point S p det d x (fun h => off (Or.inr (Or.inr h)))
  have hh := removed_programmed S p mark det b1 x
  have ho : G3 S p det d x = G4 det d (x.1, (freshRun S p x).output) := by
    exact congrArg (fun oracle => real (d.after (freshRun S p x).output (real d.before x.1)) oracle) hh
  rw [h12, h23, ho]

theorem mass_space49 {N : Nat} [Nonempty C] (e : Space A B C N → Prop) :
    mass (weight : Space A B C N → ℚ) e =
      average (fun pc : (A → B) × C => mass (uniform : (Fin N → B) → ℚ) (fun u => e (pc.1, pc.2, u))) := by
  rw [weight_uniform, mass_uniform_average]
  have h1 : average (fun x : Space A B C N => if e x then (1:ℚ) else 0) =
      average (fun z : ((A → B) × C) × (Fin N → B) => if e (z.1.1, z.1.2, z.2) then (1:ℚ) else 0) := by
    let eqv : _root_.Equiv (Space A B C N) (((A → B) × C) × (Fin N → B)) :=
      { toFun := fun x => ((x.1, x.2.1), x.2.2)
        invFun := fun z => (z.1.1, z.1.2, z.2)
        left_inv := fun x => rfl
        right_inv := fun z => rfl }
    exact average_equiv eqv (fun z : ((A → B) × C) × (Fin N → B) => if e (z.1.1, z.1.2, z.2) then (1:ℚ) else 0)
  rw [h1, average_prod]
  apply congrArg average
  funext pc
  rw [mass_uniform_average]

/-- (1) The game-level statement, in the lane's exact bound shape.  Real side: the G0 event of the
full-uniform-table game on Space = (A -> B) x (C x (Fin n -> B)) (mass equal to the G1 mass by hop01);
ideal side: the average over (h, c) of `baseline`, the model mass of the G4 bit; events: the game's
Alias, PreAny and Hit (with `det`, `mark`, `b1`).  Premises are the lane's own: `law` (killed source law
of the fresh output at sigma = h|S equals the model law off its bad set), `collisionBound`, `aliasBound`,
the two averaged bounds (here stated as masses of the GAME events over the whole Space) and the one-sided
model approximation. -/
theorem game_final49 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2)
    (v : ((A → B) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → B) × C) → Y → Pi) (badI : ((A → B) × C) → Y → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
    (law : ∀ pc : (A → B) × C, SameLaw (uniform : (Fin n → B) → ℚ)
      (kill30 (fun u => Alias S p (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M Q1' Q2' N V : Nat) (eps : ℚ) (baseline : ((A → B) × C) → ℚ)
    (aliasBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ)
      (fun u => Alias S p (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ) (collision pc) ≤ Coll30)
    (preAnyBound : mass (weight : Space A B C n → ℚ) (PreAny S p d) ≤ (Q1':ℚ)*N/M)
    (hitBound : mass (weight : Space A B C n → ℚ) (Hit S p det d) ≤ (Q2':ℚ)*N*V/M)
    (approxUp : ∀ pc : (A → B) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → B) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weight : Space A B C n → ℚ) (fun x => G0 p d x = true) - average baseline| ≤
      (P:ℚ)/M + (Q1':ℚ)*N/M + (Q2':ℚ)*N*V/M + K*eps + Coll30 := by
  have hw : ∀ x : Fin n → B, 0 ≤ (uniform : (Fin n → B) → ℚ) x := fun _ => by unfold uniform; positivity
  have key := compose_mixture48 (PC := (A → B) × C) (X := Fin n → B) (O := Pi) (fun _ => Y)
    (uniform : (Fin n → B) → ℚ) v hw hv
    (fun pc u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output) gm
    (fun pc u => Alias S p (pc.1, pc.2, u)) collision badI
    (fun pc u => PreAny S p d (pc.1, pc.2, u)) (fun pc u => Hit S p det d (pc.1, pc.2, u))
    (fun pc u => G1 S p d (pc.1, pc.2, u) = true) (fun pc o => G4 det d (pc.1, o) = true)
    law
    (fun pc u hoff => by
      have := game_off49 S p mark det b1 d (pc.1, pc.2, u)
        (fun h => hoff (by tauto))
      exact Iff.of_eq (congrArg (fun b => b = true) this))
    P M Q1' Q2' N V eps baseline aliasBound collisionBound
    (by rw [← mass_space49 (PreAny S p d)]; exact preAnyBound)
    (by rw [← mass_space49 (Hit S p det d)]; exact hitBound)
    approxUp approxLo
  have e1 : mass (mixW39 (PC := (A → B) × C) (uniform : (Fin n → B) → ℚ))
      (fun z => G1 S p d (z.1.1, z.1.2, z.2) = true) =
      average (fun pc : (A → B) × C => mass (uniform : (Fin n → B) → ℚ)
        (fun u => G1 S p d (pc.1, pc.2, u) = true)) :=
    mass_mix39 (uniform : (Fin n → B) → ℚ) (fun (pc : (A → B) × C) (u : Fin n → B) => G1 S p d (pc.1, pc.2, u) = true)
  have e2 := mass_space49 (A := A) (B := B) (C := C) (N := n) (fun x => G1 S p d x = true)
  rw [e1, ← e2] at key
  rw [hop01 S p d]
  exact key

end Game

/-! ### Part A2: the lane's source is the honest cache-mode tree (hw, hev all true) -/

/-- With every allocation bit true (the pp.hw / pp.hev premises of the lane), the lane's source
tree srcTree39 is the observation tree of honestCallGuarded21 at the lane's own encoding: this is
the object privacy_conditional36 calls `source` (there at an arbitrary finite coding D, anchor). -/
theorem srcOut_honest49 {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (publish : PVSim.Causal.Publication → Pi)
    (weights evaluation : Nat → Bool) (hw : ∀ k, weights k = true) (hev : ∀ k, evaluation k = true)
    (u : Fin 28423216 → State) :
    srcOut39 s store sigma publish weights evaluation u =
      (fresh (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi)
          28423216 (honestCallGuarded21 s store)) (fun _ => none) u sigma).output := by
  have hw' : weights = fun _ => true := funext hw
  have hev' : evaluation = fun _ => true := funext hev
  subst hw' hev'
  unfold srcOut39 srcTree39
  rw [guarded_fallback32]

/-! ### Part B: the chronological occurrence map and the address census -/

/-- A fresh read's occurrence: the chronological first-touch position.  It is injective on the
distinct non-shared addresses of one run (touches_unique35). -/
theorem occurrence_injective49 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) {n : Nat}
    (t : Tree Addr Ans O n) (u : Fin n → Ans) (sigma : ↥S → Ans) (i j : Fin n) (a : Addr)
    (ti : firstTouches30 S t (fun _ => none) u sigma i = some a)
    (tj : firstTouches30 S t (fun _ => none) u sigma j = some a) : i = j :=
  touches_unique35 S t (fun _ => none) u sigma i j a ti tj

/-- Every address class that carries a whole State operand is long enough to contain it. -/
theorem hidden_kind_holds_state49 (P : Nat) (k : Kind35) (h : wholeKind35 k ≠ none) :
    32 ≤ length35 P k := by
  cases k <;> simp [wholeKind35, length35] at h ⊢ <;> omega

theorem state_bits49 : Fintype.card State = 2 ^ 256 := by
  rw [state_card30]; norm_num

/-- The coin-only and answer-operand preAny constants: Alias is empty in cache mode (a1 = k1 = 0),
and a prefix query can equal at most one read operand per (read position, prefix position, operand
role).  With a2 = k2 = X (the number of incidence cells) and the alphabets MA = 2^256 (State answers), MK = 2^256 - 1 (coins),
the bound is X / 2^256 + X / (2^256 - 1) <= 2 X / (2^256 - 1). -/
theorem preany_numbers49 (X : Nat) :
    ((X : Nat) : ℚ) / ((2:ℚ) ^ 256) + ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) ≤
      2 * ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) := by
  have hx : (0 : ℚ) ≤ ((X : Nat) : ℚ) := Nat.cast_nonneg _
  have hpos : (0 : ℚ) < (2:ℚ) ^ 256 - 1 := by norm_num
  have h1 : ((X : Nat) : ℚ) / ((2:ℚ) ^ 256) ≤ ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) :=
    div_le_div_of_nonneg_left hx hpos (by linarith)
  have e : 2 * ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) =
      ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) + ((X : Nat) : ℚ) / ((2:ℚ) ^ 256 - 1) := by ring
  rw [e]
  linarith

/-! ### Part C: the whole-call cover split into the non-forest part and the forest readback -/

section Cover
variable {I A O X J : Type} {Alph : J → Type} [DecidableEq I]

/-- Non-forest reads (seeds, precommit, binding, mask/source/d streams, refused attempts' preludes and
every other read that is neither in the replay log nor a forest read): every such fresh non-shared read
lies in a window of a selected coordinate.  This is the WholeCallCover39 statement restricted to the
non-forest addresses; it is NOT proved here for the real call (see the report). -/
def NonForestCover49 (isForest : I → Prop) (S : I → Prop) (reads : O → List (I × A))
    (r : X → ((j : J) → Alph j) → List (I × A) × Option O)
    (actual : X → ((j : J) → Alph j) → Finset J) (windows : (j : J) → I → List (Alph j)) : Prop :=
  ∀ x (u : (j : J) → Alph j) i, ¬S i → ¬isForest i →
    AspisRR.Round139.freshCache S (r x u).1 i ≠ none →
    (match (r x u).2 with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
    ∃ j ∈ actual x u, u j ∈ windows j i

/-- The ONE forest value readback hypothesis: the same cover for forest addresses (C1, C2, folded
leaves, parents, salts), which needs the values of the committed forests (c1_value44 for C1; C2,
folded and salt values from the composition lane). -/
def ForestReadback49 (isForest : I → Prop) (S : I → Prop) (reads : O → List (I × A))
    (r : X → ((j : J) → Alph j) → List (I × A) × Option O)
    (actual : X → ((j : J) → Alph j) → Finset J) (windows : (j : J) → I → List (Alph j)) : Prop :=
  ∀ x (u : (j : J) → Alph j) i, ¬S i → isForest i →
    AspisRR.Round139.freshCache S (r x u).1 i ≠ none →
    (match (r x u).2 with | none => True | some pi => ∀ e ∈ reads pi, e.1 ≠ i) →
    ∃ j ∈ actual x u, u j ∈ windows j i

theorem cover49 (isForest : I → Prop) (S : I → Prop) (reads : O → List (I × A))
    (r : X → ((j : J) → Alph j) → List (I × A) × Option O)
    (actual : X → ((j : J) → Alph j) → Finset J) (windows : (j : J) → I → List (Alph j))
    (nf : NonForestCover49 isForest S reads r actual windows)
    (fr : ForestReadback49 isForest S reads r actual windows) :
    WholeCallCover39 S reads r actual windows := by
  intro x u i hs hc hl
  by_cases h : isForest i
  · exact fr x u i hs h hc hl
  · exact nf x u i hs h hc hl

end Cover

def IsForestKind49 : Kind35 → Prop
  | .c1 | .c2 | .folded | .parent | .salt => True
  | _ => False

/-- Forest addresses: those whose shape class is a leaf, a parent or a salt derivation. -/
def IsForest49 (P : Nat) (a : Bytes) : Prop := IsForestKind49 (kindOf35 P a)

theorem hit_bound_guarded49 {R : Type} {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (x0 : AspisRR.Public)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → State)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : Bytes → Prop) (H : X → Bytes → State)
    (p : (C → K) → AspisRR.Round146.Code Bytes State Obs48)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (post : X → Option Obs48 → Program Bytes State R)
    (windows : (j : J) → Bytes → List (Alph j))
    (isForest : Bytes → Prop)
    (nf : NonForestCover49 isForest S (wholeReads48 x0)
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (fr : ForestReadback49 isForest S (wholeReads48 x0)
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (Nn Q F M : Nat)
    (cardActual : ∀ x u, (actual x u).card ≤ Nn)
    (winLen : ∀ j i, (windows j i).length ≤ F)
    (suffixLen : ∀ x u, (eval
      (AspisRR.Round139.programmed (canonicalDetO39 S (wholeReads48 x0))
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.length ≤ Q)
    (alphabet : ∀ j, M ≤ Fintype.card (Alph j))
    (small : Q * F < M) :
    AspisV8R19.OracleResampling.mean (fun x => AspisV8R19.OracleResampling.mean (fun u =>
      if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S (wholeReads48 x0)) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then (1:ℚ) else 0)) ≤
      ((156044361 : Nat) : ℚ) * ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)))) :=
  hit_bound_guarded48 s x0 g actual ext stable agree coins slots ci ti split S H p ao post windows
    (cover49 isForest S (wholeReads48 x0) _ actual windows nf fr) Nn Q F M cardActual winLen suffixLen
    alphabet small

/-- The consumer form of the hit constant (V = 2 * 156044361 * F), from hit_const48. -/
theorem hit_consumer49 (m : ℚ) (Nn Q F M : Nat) (hM : 0 < M) (h2 : 2 * (Q * F) ≤ M)
    (hm : m ≤ ((156044361 : Nat) : ℚ) * ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ))))) :
    m ≤ (Q : ℚ) * Nn * (2 * 156044361 * F) / M :=
  hm.trans (hit_const48 156044361 Nn Q F M hM h2)

/-- FINDING.  With ONE coordinate for the whole private-coin input pc, the window of that coordinate
at an address is the fibre of the coin-operand map pc -> State.  A window bound W <= F therefore forces
|PC| <= F * 2^256: the single-PC-coordinate design only works if pc is nothing more than one 256-bit
coin operand.  The coin fields (nonce, root, salt seed per attempt) must be separate State-valued
coordinates of J. -/
theorem pc_window_forces_small49 {PC Sx : Type} [Fintype PC] [Fintype Sx] (coinOp : PC → Sx) (F M : Nat)
    (hM : Fintype.card Sx ≤ M)
    (h : ∀ s : Sx, (Finset.univ.filter (fun pc : PC => coinOp pc = s)).card ≤ F) :
    Fintype.card PC ≤ F * M := by
  have e := Finset.card_eq_sum_card_fiberwise (f := coinOp) (s := (Finset.univ : Finset PC))
    (t := (Finset.univ : Finset Sx)) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at e
  rw [e]
  calc (∑ s : Sx, (Finset.univ.filter (fun pc : PC => coinOp pc = s)).card)
      ≤ ∑ _s : Sx, F := Finset.sum_le_sum (fun s _ => h s)
    _ = F * Fintype.card Sx := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ F * M := Nat.mul_le_mul_left F hM


end PTOP.AspisPrivacyCertificate49P

#print axioms PTOP.AspisPrivacyCertificate49P.game_off49
#print axioms PTOP.AspisPrivacyCertificate49P.mass_space49
#print axioms PTOP.AspisPrivacyCertificate49P.game_final49
#print axioms PTOP.AspisPrivacyCertificate49P.srcOut_honest49
#print axioms PTOP.AspisPrivacyCertificate49P.occurrence_injective49
#print axioms PTOP.AspisPrivacyCertificate49P.hidden_kind_holds_state49
#print axioms PTOP.AspisPrivacyCertificate49P.state_bits49
#print axioms PTOP.AspisPrivacyCertificate49P.preany_numbers49
#print axioms PTOP.AspisPrivacyCertificate49P.cover49
#print axioms PTOP.AspisPrivacyCertificate49P.hit_bound_guarded49
#print axioms PTOP.AspisPrivacyCertificate49P.hit_consumer49
#print axioms PTOP.AspisPrivacyCertificate49P.pc_window_forces_small49
