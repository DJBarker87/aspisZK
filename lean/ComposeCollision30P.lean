import ComposeMemo29P
/- Pass 36 pivot port of lean/ComposeCollision30.lean (sha256 0b4838ab44207669): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Eighteenth pass. Answer collisions are a separate loss from address Alias
and from the observer's PreAny. The counting argument uses the chronological
read cap, not an asserted exact number of seed-like reads.

The full requested factor is not asserted: no_factor30 exposes its terminal
boundary for permitted OS-failure inputs and any independent publishing atom.
The source branch has zero reads, hence no AnswerCollision, Alias or PreAny.
The accepted MODEL atom remains an explicit support condition; this is not an
exhibited complete native successful run. The conditional compose_bound30
records the added term without claiming the missing source law. Global cOf,
issued and records_value are not manufactured from alignment assumptions. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCollision30P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain CallLawPivot T1AssemblyPivot
open ComposeMemo29P ComposeSplit28P ComposeArithmetic22P ComposeObligations26P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [local irreducible] Nat.choose

/-- The whole-operand rows of ALPHABET section 2. Stream blocks and squeeze
answers used only through field/query decoding are deliberately absent.
Statement digests are a shared input, not a new draw from the private tape. -/
inductive WholeKind30 where
  | seed | binding | salt | digest | transcriptState
  deriving DecidableEq

/-- Actual non-shared first touches of the cache reader. Skips, shared reads,
and cache hits leave a none cell. The index is a chronological position;
a hit consumes its position but does not use its answer coordinate. -/
def firstTouches30 {Addr Ans O : Type} [Fintype Addr] (S : Finset Addr) :
    {n : Nat} → Tree Addr Ans O n → Cache Addr Ans → (Fin n → Ans) →
      (↥S → Ans) → (Fin n → Option Addr)
  | _, .done _, _, _, _ => Fin.elim0
  | _, .skip t, c, u, sigma => Fin.cons none (firstTouches30 S t c (Fin.tail u) sigma)
  | _, .ask _ a k, c, u, sigma =>
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else (c a).getD (u 0)
    Fin.cons (if a ∉ S ∧ c a = none then some a else none)
      (firstTouches30 S (k b) (Function.update c a (some b)) (Fin.tail u) sigma)


/-- Only first-touch answers classified as whole operands are compared.
`kind` can record actual later uses, even when the run stops early. Counting
needs no independence assumption on that classification or on the addresses.
The actual source-to-kind classification is a separate attachment. -/
def AnswerCollision30 {Addr Ans O : Type} [Fintype Addr] {n : Nat}
    (S : Finset Addr) (t : Tree Addr Ans O n) (sigma : ↥S → Ans)
    (kind : (Fin n → Ans) → Fin n → Option WholeKind30) (u : Fin n → Ans) : Prop :=
  ∃ (i j : Fin n) (a b : Addr) (ki kj : WholeKind30), i < j ∧ a ≠ b ∧
    firstTouches30 S t (fun _ => none) u sigma i = some a ∧
    firstTouches30 S t (fun _ => none) u sigma j = some b ∧
    kind u i = some ki ∧ kind u j = some kj ∧ u i = u j


abbrev Pair30 (n : Nat) := (j : Fin n) × Fin j.val

theorem pair_count30 (n : Nat) : Fintype.card (Pair30 n) = n.choose 2 := by
  simp only [Pair30, Fintype.card_sigma, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ]
    simp [Nat.add_comm]

theorem coordinate_mass30 {I Ans : Type} [Fintype I] [Fintype Ans] [Nonempty Ans]
    (i j : I) (hne : i ≠ j) :
    mass (uniform : (I → Ans) → ℚ) (fun u => u i = u j) = 1 / Fintype.card Ans := by
  rw [mass_uniform_average]
  change average (fun u : I → Ans => (if u i = u j then (1:ℚ) else 0)) = _
  rw [average_read i (fun b u => if b = u j then (1:ℚ) else 0)
    (by intros; simp [hne.symm])]
  have inner (b : Ans) : average (fun u : I → Ans => if b = u j then (1:ℚ) else 0) =
      1 / Fintype.card Ans := by
    rw [average_read j (fun v (_ : I → Ans) => if b = v then (1:ℚ) else 0)
      (by intros; rfl)]
    simp only [average_const]
    simp [average]
  simp_rw [inner]
  exact average_const _



/-- Union bound over unordered chronological pairs. In particular this does
not assume that the adaptively selected first-touch addresses are independent. -/
theorem answer_collision_bound30 {Addr Ans O : Type} [Fintype Addr]
    [Fintype Ans] [Nonempty Ans] {n : Nat}
    (S : Finset Addr) (t : Tree Addr Ans O n) (sigma : ↥S → Ans)
    (kind : (Fin n → Ans) → Fin n → Option WholeKind30) :
    mass (uniform : (Fin n → Ans) → ℚ) (AnswerCollision30 S t sigma kind) ≤
      (n.choose 2 : ℚ) / Fintype.card Ans := by
  let cell : Pair30 n → (Fin n → Ans) → Prop := fun p u =>
    u ⟨p.2.val, Nat.lt_trans p.2.isLt p.1.isLt⟩ = u p.1
  have cover : ∀ u, AnswerCollision30 S t sigma kind u → ∃ p, cell p u := by
    rintro u ⟨i,j,a,b,ki,kj,lt,_,_,_,_,_,eq⟩
    exact ⟨⟨j,⟨i.val,lt⟩⟩,eq⟩
  calc
    _ ≤ mass uniform (fun u => ∃ p, cell p u) :=
      mass_mono (uniform : (Fin n → Ans) → ℚ) (fun _ => by unfold uniform; positivity) cover
    _ ≤ ∑ p, mass uniform (cell p) :=
      mass_exists_le (uniform : (Fin n → Ans) → ℚ) (fun _ => by unfold uniform; positivity) cell
    _ = ∑ _p : Pair30 n, (1:ℚ) / Fintype.card Ans := by
      apply Finset.sum_congr rfl
      intro p _
      convert coordinate_mass30 (Ans:=Ans) (⟨p.2.val, Nat.lt_trans p.2.isLt p.1.isLt⟩ : Fin n) p.1
        (by
          intro h
          have he : p.2.val = p.1.val := congrArg (fun z : Fin n => z.val) h
          exact (Nat.ne_of_lt p.2.isLt) he) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pair_count30]
      ring


/-- Conservative call-level charge. No sharper role inventory is asserted. -/
def Coll30 : ℚ := (28427056 : Nat).choose 2 / (256 : ℚ)^32

theorem state_card30 : Fintype.card State = 256^32 := by
  simp only [State, Fintype.card_fun, Fintype.card_fin]

theorem collision_value30 : Coll30 = 404048742200040 / (256 : ℚ)^32 := by
  unfold Coll30
  rw [Nat.choose_two_right]
  norm_num




/-- This is a count ceiling, including early exits, not a first-touch count. -/
theorem call_read_cap30 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    (eval H (honestCallGuarded21 s store)).1.length ≤ 28427056 :=
  (read_counts21 H s store).2

theorem call_collision_bound30 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (t : Tree Addr State O 28427056) (sigma : ↥S → State)
    (kind : (Fin 28427056 → State) → Fin 28427056 → Option WholeKind30) :
    mass uniform (AnswerCollision30 S t sigma kind) ≤ Coll30 := by
  simpa only [Coll30, state_card30, Nat.cast_pow, Nat.cast_ofNat] using
    answer_collision_bound30 S t sigma kind



/-- In the four-read witness the seed roles are positions zero and two. -/
def seedKinds30 (_ : Fin 4 → Bool) (i : Fin 4) : Option WholeKind30 :=
  if i = 0 ∨ i = 2 then some .seed else none

theorem colliding_seeds_inside30 (u : Fin 4 → Bool) (same : u 0 = u 2) :
    AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
      (fun _ => false) seedKinds30 u := by
  refine ⟨0,2,.inl 0,.inl 1,.seed,.seed,by decide,by decide,?_,?_,?_,?_,same⟩
  · simp [firstTouches30,collidingSeeds29]
  · simp [firstTouches30,collidingSeeds29,Function.update_apply,Fin.cons,Fin.tail,Fin.cases]
    rfl
  · simp [seedKinds30]
  · simp [seedKinds30]



/-- The old forbidden receipt event is wholly inside the newly charged event. -/
theorem discrepancy_inside30 (u : Fin 4 → Bool) (bad : incompatible29 ((u 0,u 1),(u 2,u 3))) :
    AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
      (fun _ => false) seedKinds30 u := colliding_seeds_inside30 u bad.1


/-- Exact off-collision repair of the four-read witness. This is a local
reader calculation, not a factor theorem for the entire 21 call. -/
theorem witness_factor30 (u : Fin 4 → Bool)
    (off : ¬ AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
      (fun _ => false) seedKinds30 u) :
    cacheHeads29 u = ((u 0,u 1),(u 2,u 3)) := by
  have ne : u 0 ≠ u 2 := fun h => off (colliding_seeds_inside30 u h)
  simp [cacheHeads29,collidingSeeds29,fresh,Fin.tail,Ne.symm ne]

/-- Exact event for the two seed draws; the other two roles are stream heads. -/
theorem witness_collision_iff30 (u : Fin 4 → Bool) :
    AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
      (fun _ => false) seedKinds30 u ↔ u 0 = u 2 := by
  constructor
  · rintro ⟨i,j,a,b,ki,kj,lt,_,_,_,hi,hj,eq⟩
    have ii : i = 0 ∨ i = 2 := by
      by_contra h
      simp [seedKinds30,h] at hi
    have jj : j = 0 ∨ j = 2 := by
      by_contra h
      simp [seedKinds30,h] at hj
    rcases ii with rfl | rfl <;> rcases jj with rfl | rfl
    all_goals first | exact eq | omega
  · exact colliding_seeds_inside30 u

/-- The seed-collision charge is 1/2 in the Boolean witness. Its incompatible
independent receipts have the smaller mass 1/4 from independent_heads_mass29. -/
theorem witness_collision_mass30 :
    mass (uniform : (Fin 4 → Bool) → ℚ)
      (AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
        (fun _ => false) seedKinds30) = 1/2 := by
  have eq : AnswerCollision30 (∅ : Finset (Fin 2 ⊕ Bool)) collidingSeeds29
        (fun _ => false) seedKinds30 = (fun u => u 0 = u 2) := by
    funext u
    exact propext (witness_collision_iff30 u)
  rw [eq]
  have h := coordinate_mass30 (Ans:=Bool) (0 : Fin 4) 2 (by decide)
  norm_num only [Fintype.card_bool] at h
  convert h using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

/-- Killing preserves the bad mass in a separate none atom. -/
def kill30 {X O : Type} (bad : X → Prop) (f : X → O) (x : X) : Option O :=
  if bad x then none else some (f x)

/-- Conditional probability-chain replacement. PreAny remains its OWN loss;
Coll30 is added exactly once and is not absorbed into eps. The killed law and
the final ideal approximation are premises, NOT concrete source attachments. -/
theorem compose_bound30 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (aliasE collision : X → Prop) (badI : Y → Prop)
    (preAny hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (kill30 (fun x => aliasE x ∨ collision x) f)
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) →
      (real x ↔ observe (f x)))
    (P M Q1 Q2 N V : Nat) (eps baseline : ℚ)
    (aliasBound : mass w aliasE ≤ (P:ℚ)/M)
    (collisionBound : mass w collision ≤ Coll30)
    (preAnyBound : mass w preAny ≤ (Q1:ℚ)*N/M)
    (hitBound : mass w hit ≤ (Q2:ℚ)*N*V/M)
    (approx : |mass v (fun y => observe (g y)) - baseline| ≤ K*eps) :
    |mass w real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps + Coll30 := by
  have h := off_alias_bound28 w v hw hv f g (fun x => aliasE x ∨ collision x)
    badI (fun x => preAny x ∨ hit x) real observe law off
  have hab := mass_union w hw aliasE collision
  have hph := mass_union w hw preAny hit
  have ht := abs_sub_le (mass w real) (mass v (fun y => observe (g y))) baseline
  linarith

/-- Earliest actual terminal branch. The private nonce can be rejected before
any hash query. It is NOT a collision of first-touch answers. -/
theorem zero_nonce30 (t : PrivateTape) (available : Fin 16 → Bool) :
    getSecrets ((fun _ => 0),t) available = .error false := by
  simp [getSecrets,nonzero]

/-- Source prelude identity, with no oracle or sampled-source premise. -/
theorem prelude_error30 (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) (os : Bool)
    (err : getSecrets coins available = .error os) :
    preludeCode st w coins enc available store =
      .done ⟨.Rejected (if os then .entropyOS else .entropyZero),store,[]⟩ := by
  simp only [preludeCode,err]

/-- The corresponding actual 21 attempt, not the old legacy continuation. -/
theorem attempt_error30 {C D : Type} (s : CallInputs21 C D) (k : Nat)
    (store : Store) (os : Bool)
    (err : getSecrets (s.data k).coins (s.data k).available = .error os) :
    attemptCode21 s k store =
      .done ⟨store,.terminal (if os then .entropyOS else .entropyZero)⟩ := by
  cases os <;>
    simp [attemptCode21,backbone21,attemptData7,preludeProgram14m,preludeCode,err,
      afterPrelude614m,afterPrelude314m,selectPadding14m,afterPrefix4,
      prefixMaterial4,afterPrefix6,openingMaterial6,finishAttempt21,prefixRun7,
      preludeFailure21,AspisV8R19.OracleProgramOps.bind,record,eval]

/-- OS failure is also a zero-read branch with a NONZERO supplied nonce. -/
theorem unavailable30 (nonce : State) (t : PrivateTape) (nz : nonzero nonce) :
    getSecrets (nonce,t) (fun _ => false) = .error true := by
  simp [getSecrets,nz,entropy,List.finRange_succ]

/-- An explicit allowed source input for the stop witness. It retains the
public, history and every arithmetic callback; only the environment input is
set to first-fill OS failure with a nonzero nonce. -/
def blockedInput30 {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  {s with data := fun k => {s.data k with
    coins := ((fun _ => 1),(s.data k).coins.2), available := fun _ => false}}

theorem blocked_precheck30 {C D : Type} (s : CallInputs21 C D) :
    publicPrecheck21 (blockedInput30 s) = publicPrecheck21 s := rfl

theorem blocked_nonce30 {C D : Type} (s : CallInputs21 C D) :
    nonzero ((blockedInput30 s).data 0).coins.1 := by
  refine ⟨0,?_⟩
  change (1 : Fin 256) ≠ 0
  decide

theorem blocked_entropy30 {C D : Type} (s : CallInputs21 C D) :
    getSecrets ((blockedInput30 s).data 0).coins
      ((blockedInput30 s).data 0).available = .error true :=
  unavailable30 _ _ (blocked_nonce30 s)

/-- The real retry loop stops on that terminal. No later attempt is run. -/
theorem call_error30 {C D : Type} (s : CallInputs21 C D) (fuel k : Nat)
    (store : Store) (os : Bool)
    (err : getSecrets (s.data k).coins (s.data k).available = .error os) :
    callCode21 s (fuel+1) k store = .done
      ⟨store,.terminal (if os then .entropyOS else .entropyZero),
        [⟨k,[],⟨store,.terminal (if os then .entropyOS else .entropyZero)⟩⟩]⟩ := by
  rw [callCode21,attempt_error30 s k store os err]
  cases os <;> rfl

theorem guarded_error30 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pass : publicPrecheck21 s = true) (os : Bool)
    (err : getSecrets (s.data 0).coins (s.data 0).available = .error os) :
    honestCallGuarded21 s store = .done
      ⟨store,.terminal (if os then .entropyOS else .entropyZero),
        [⟨0,[],⟨store,.terminal (if os then .entropyOS else .entropyZero)⟩⟩]⟩ := by
  simp only [honestCallGuarded21,pass,ite_true,honestCall21]
  exact call_error30 s 7 0 store os err

/-- Padding a pure return introduces no first touch. -/
theorem pure_touches30 {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (observe : O → Z) (cut : Z) (n : Nat) (o : O)
    (sigma : ↥S → State) (u : Fin n → State) :
    firstTouches30 S (observationTree29 encode observe cut n (.done o))
      (fun _ => none) u sigma = fun _ => none := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [observationTree29,ComposeP.toTree,firstTouches30]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (Fin.tail u)) j

theorem pure_no_collision30 {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (observe : O → Z) (cut : Z) (n : Nat) (o : O)
    (sigma : ↥S → State) (u : Fin n → State)
    (kind : (Fin n → State) → Fin n → Option WholeKind30) :
    ¬ AnswerCollision30 S (observationTree29 encode observe cut n (.done o)) sigma kind u := by
  rintro ⟨i,j,a,b,ki,kj,_,_,hi,_⟩
  rw [pure_touches30] at hi
  cases hi

/-- Precise law obstruction, independent of how the ideal bad flag is chosen.
A zero-read terminal has constant absent publication and no answer collision.
Any positive-weight ideal publication atom contradicts its killed joint law.
This does not assert that every choice of observation has publication coverage. -/
theorem terminal_law_obstruction30 {X Y O : Type} [Fintype X] [Fintype Y]
    [Fintype O] [Nonempty X] (g : Y → Option O) (badI : Y → Prop)
    (y : Y) (accepted : g y ≠ none) :
    ¬ SameLaw (uniform : X → ℚ) (fun _ => some (none : Option O))
      (uniform : Y → ℚ) (fun t => if badI t then none else some (g t)) := by
  intro law
  have he := law_event law (fun o : Option (Option O) => o ≠ some none)
  have zero : mass (uniform : X → ℚ) (fun _ => (some (none : Option O)) ≠ some none) = 0 := by
    simp only [mass,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero]
  rw [zero] at he
  have cover : ∀ t : Y, t = y →
      (if badI t then (none : Option (Option O)) else some (g t)) ≠ some none := by
    intro t ht
    subst t
    split_ifs <;> simp_all
  have positive : (0:ℚ) < uniform y := by
    have : Nonempty Y := ⟨y⟩
    unfold uniform
    exact div_pos zero_lt_one (by exact_mod_cast Fintype.card_pos)
  have bound := mass_mono (uniform : Y → ℚ) uniform_nonneg cover
  rw [mass_atom] at bound
  linarith

/-- Symbolic padding lemma; never normalize 28,427,056 skips. -/
theorem pure_fresh30 {Addr O Z : Type} [Fintype Addr] (S : Finset Addr)
    (encode : Bytes → Addr) (observe : O → Z) (cut : Z) (n : Nat) (o : O)
    (sigma : ↥S → State) (u : Fin n → State) :
    fresh S (observationTree29 encode observe cut n (.done o)) (fun _ => none) u sigma =
      ⟨observe o,(fun _ => none),∅,false⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (Fin.tail u)

/-- The entire cache-mode call is terminal, without a read or a collision,
for this allowed environment input. No arithmetic/source/tower callback is
restricted: this branch occurs before any of them is reached. -/
theorem terminal_source30 {Addr C D Pi : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C D) (store : Store)
    (observe : CallResult21 → Option Pi) (cut : Option Pi) (n : Nat)
    (sigma : ↥S → State) (u : Fin n → State)
    (kind : (Fin n → State) → Fin n → Option WholeKind30)
    (precheck : publicPrecheck21 s = true)
    (nz : nonzero (s.data 0).coins.1)
    (unavailable : (s.data 0).available = fun _ => false)
    (absent : observe ⟨store,.terminal .entropyOS,[⟨0,[],⟨store,.terminal .entropyOS⟩⟩]⟩ = none) :
    (fresh S (observationTree29 encode observe cut n (honestCallGuarded21 s store))
      (fun _ => none) u sigma).output = none ∧
    (fresh S (observationTree29 encode observe cut n (honestCallGuarded21 s store))
      (fun _ => none) u sigma).reads = ∅ ∧
    ¬ AnswerCollision30 S
      (observationTree29 encode observe cut n (honestCallGuarded21 s store)) sigma kind u := by
  have err : getSecrets (s.data 0).coins (s.data 0).available = .error true := by
    rw [unavailable]
    exact unavailable30 _ _ nz
  rw [guarded_error30 s store precheck true err]
  rw [pure_fresh30]
  exact ⟨absent,rfl,pure_no_collision30 S encode observe cut n _ sigma u kind⟩

/-- PreAny is not a catch-all for terminal errors: with no prover reads it is
false, regardless of the observer's precomputation. -/
theorem terminal_preAny30 {Addr C D Pi R : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C D) (store : Store)
    (observe : CallResult21 → Option Pi) (cut : Option Pi) (n Q1 Q2 : Nat)
    (d : TwoPhase Addr State (Option Pi) R Q1 Q2)
    (x : Space Addr State Unit n)
    (precheck : publicPrecheck21 s = true)
    (err : getSecrets (s.data 0).coins (s.data 0).available = .error true) :
    ¬ PreAny S (fun _ : Unit => observationTree29 encode observe cut n
      (honestCallGuarded21 s store)) d x := by
  rw [guarded_error30 s store precheck true err]
  simp only [PreAny,freshRun,pure_fresh30,Finset.notMem_empty,false_and,exists_false,not_false_eq_true]

section ExactConsumer
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedAssemblyPivot CausalWitness20P
variable {F E A B Ch C TC J TR Pi : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → Pi) (failed refused : Pi)
  (stop : Columns F n → C → Prop) (W : C → Columns F n)
  (hW : ∀ c, W c ∈ typedColumns base)

/-- One surviving publication atom of the EXACT retained consumer. The
premises concern this model atom; they do not purport to construct a complete
native successful run, or to exclude an actual native error. -/
theorem stopped_accepts30 (tc : TC) (j : J) (tr : TR) (a : A) (b : B)
    (pair : joint j = some (a,b))
    (pass : specPassT pivot base aSource bSource (issued (cOf tc)) bTyped)
    (nonstop : ¬ stop (W (cOf tc)) (cOf tc))
    (published : let y := valueT pivot base aSource bSource terminal (issued (cOf tc)) bTyped (W (cOf tc)) (hW (cOf tc)) (a,b);
      publishOut (cOf tc,(y.1.val,y.2)) tr ≠ failed ∧
      publishOut (cOf tc,(y.1.val,y.2)) tr ≠ refused) :
    ¬ ((stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
        publishOut failed refused stop W hW (tc,j,tr)) = failed ∨
      (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
        publishOut failed refused stop W hW (tc,j,tr)) = refused) := by
  simpa only [stoppedAttempt22,pair,Option.isSome_some,Bool.true_eq,
    true_and,nonstop,ite_false,jointAttempt22,Option.elim_some,obs20,obsT,pass,
    ite_true,publishT,not_or] using published

/-- A positive independent publication atom cannot be coupled to the zero-read
source terminal using ONLY an answer-collision kill. Arbitrary ideal bad flags
cannot repair this: killed mass and terminal mass are different atoms. -/
theorem stopped_terminal_obstruction30 {X : Type} [Fintype X] [Nonempty X]
    (t : AttemptTape26 TC J TR)
    (accept : let o := stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop W hW t;
      ¬ (o = failed ∨ o = refused))
    (badI : (Fin K → AttemptTape26 TC J TR) → Prop) :
    ¬ SameLaw (uniform : X → ℚ)
      (fun _ => some (none : Publication Pi K))
      (uniform : (Fin K → AttemptTape26 TC J TR) → ℚ)
      (fun u => if badI u then none else some
        (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
          publishOut failed refused stop W hW)
          (fun o => o = failed ∨ o = refused) K u)) := by
  apply terminal_law_obstruction30
    (fun u => call (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
      publishOut failed refused stop W hW) (fun o => o = failed ∨ o = refused) K u)
    badI (fun _ => t)
  simp only [K,call,accept,ite_false,ne_eq,reduceCtorEq,not_false_eq_true]

/-- The counterexample is attached to the cache-mode translation of the ACTUAL
21 call, with PC fixed (Unit), not to an arithmetic toy. Terminal observation
is absent publication. A nonzero nonce and an unavailable first OS fill suffice.
An ideal publishing atom is the only additional support condition. -/
theorem no_factor30 {Addr C0 D0 : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (s : CallInputs21 C0 D0) (store : Store)
    (observe : CallResult21 → Publication Pi K) (cut : Publication Pi K) (N : Nat)
    (sigma : ↥S → State)
    (kind : (Fin N → State) → Fin N → Option WholeKind30)
    (precheck : publicPrecheck21 s = true)
    (nz : nonzero (s.data 0).coins.1)
    (unavailable : (s.data 0).available = fun _ => false)
    (absent : observe ⟨store,.terminal .entropyOS,[⟨0,[],⟨store,.terminal .entropyOS⟩⟩]⟩ = none)
    (t : AttemptTape26 TC J TR)
    (accept : let o := stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint publishOut failed refused stop W hW t;
      ¬ (o = failed ∨ o = refused))
    (badI : (Fin K → AttemptTape26 TC J TR) → Prop) :
    ¬ SameLaw (uniform : (Fin N → State) → ℚ)
      (kill30 (AnswerCollision30 S
        (observationTree29 encode observe cut N (honestCallGuarded21 s store)) sigma kind)
        (fun u => (fresh S
          (observationTree29 encode observe cut N (honestCallGuarded21 s store))
          (fun _ => none) u sigma).output))
      (uniform : (Fin K → AttemptTape26 TC J TR) → ℚ)
      (fun u => if badI u then none else some
        (call (stoppedAttempt22 pivot base aSource bSource terminal bTyped issued cOf joint
          publishOut failed refused stop W hW)
          (fun o => o = failed ∨ o = refused) K u)) := by
  have source : kill30 (AnswerCollision30 S
        (observationTree29 encode observe cut N (honestCallGuarded21 s store)) sigma kind)
        (fun u => (fresh S
          (observationTree29 encode observe cut N (honestCallGuarded21 s store))
          (fun _ => none) u sigma).output) =
      (fun _ : Fin N → State => some (none : Publication Pi K)) := by
    funext u
    have h := terminal_source30 S encode s store observe cut N sigma u kind precheck nz unavailable absent
    simp only [kill30,h.2.2,ite_false,h.1]
  rw [source]
  exact stopped_terminal_obstruction30 pivot base aSource bSource terminal bTyped issued cOf joint
    publishOut failed refused stop W hW t accept badI

end ExactConsumer
end PTOP.ComposeCollision30P

#print axioms PTOP.ComposeCollision30P.WholeKind30
#print axioms PTOP.ComposeCollision30P.firstTouches30
#print axioms PTOP.ComposeCollision30P.AnswerCollision30
#print axioms PTOP.ComposeCollision30P.Pair30
#print axioms PTOP.ComposeCollision30P.pair_count30
#print axioms PTOP.ComposeCollision30P.coordinate_mass30
#print axioms PTOP.ComposeCollision30P.answer_collision_bound30
#print axioms PTOP.ComposeCollision30P.Coll30
#print axioms PTOP.ComposeCollision30P.state_card30
#print axioms PTOP.ComposeCollision30P.collision_value30
#print axioms PTOP.ComposeCollision30P.call_read_cap30
#print axioms PTOP.ComposeCollision30P.call_collision_bound30
#print axioms PTOP.ComposeCollision30P.seedKinds30
#print axioms PTOP.ComposeCollision30P.colliding_seeds_inside30
#print axioms PTOP.ComposeCollision30P.discrepancy_inside30
#print axioms PTOP.ComposeCollision30P.witness_factor30
#print axioms PTOP.ComposeCollision30P.witness_collision_iff30
#print axioms PTOP.ComposeCollision30P.witness_collision_mass30
#print axioms PTOP.ComposeCollision30P.kill30
#print axioms PTOP.ComposeCollision30P.compose_bound30
#print axioms PTOP.ComposeCollision30P.zero_nonce30
#print axioms PTOP.ComposeCollision30P.prelude_error30
#print axioms PTOP.ComposeCollision30P.attempt_error30
#print axioms PTOP.ComposeCollision30P.unavailable30
#print axioms PTOP.ComposeCollision30P.blockedInput30
#print axioms PTOP.ComposeCollision30P.blocked_precheck30
#print axioms PTOP.ComposeCollision30P.blocked_nonce30
#print axioms PTOP.ComposeCollision30P.blocked_entropy30
#print axioms PTOP.ComposeCollision30P.call_error30
#print axioms PTOP.ComposeCollision30P.guarded_error30
#print axioms PTOP.ComposeCollision30P.pure_touches30
#print axioms PTOP.ComposeCollision30P.pure_no_collision30
#print axioms PTOP.ComposeCollision30P.terminal_law_obstruction30
#print axioms PTOP.ComposeCollision30P.pure_fresh30
#print axioms PTOP.ComposeCollision30P.terminal_source30
#print axioms PTOP.ComposeCollision30P.terminal_preAny30
#print axioms PTOP.ComposeCollision30P.stopped_accepts30
#print axioms PTOP.ComposeCollision30P.stopped_terminal_obstruction30
#print axioms PTOP.ComposeCollision30P.no_factor30
