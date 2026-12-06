import HonestCallHybrid

/-! Contextual single-switch obligation and finite hybrid composition.
No lane imports and no concrete-system bound. -/
set_option autoImplicit false
namespace HonestCall
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Only information already available to Campaign's continuations or its own
chosen actions. No diagnostic origin, checked mark or internal phase read. -/
inductive Seen (Public Request Publication Q A Ctx : Type) where
  | answer : Q → A → Seen Public Request Publication Q A Ctx
  | called : Request → Seen Public Request Publication Q A Ctx
  | reply : Reply Publication → Seen Public Request Publication Q A Ctx
  | proved : Public → Reply Publication → Seen Public Request Publication Q A Ctx
  | verdict : Publication → Bool → Seen Public Request Publication Q A Ctx
  | context : Ctx → Seen Public Request Publication Q A Ctx

def visibleEntry : Entry Public Request Publication Q A Ctx → Option (Seen Public Request Publication Q A Ctx)
  | .read .requester q a | .read (.ownProver _) q a => some (.answer q a)
  | .event (.request _ r _) => some (.called r)
  | .event (.replyReturned _ reply true) => some (.reply reply)
  | .event (.ownReply x reply) => some (.proved x reply)
  | .event (.submitted _ pub verdict) => some (.verdict pub verdict)
  | .event (.contextChanged c) => some (.context c)
  | _ => none

def visible (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) := log.filterMap visibleEntry

def observation (z : (Bool × Store × SimStore) × Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) := (z.1.1, visible z.2)

/-- The arbitrary earlier schedule is identical on both sides. Exactly ordinal k
changes; subsequent calls are simulated with their persistent simulator store. -/
def singleSwitch (earlier : Nat → World) (k : Nat) (world : World) (i : Nat) : World :=
  if i < k then earlier i else if i = k then world else .simulated

def callerOrigin : Origin → Bool
  | .requester | .ownProver _ => true | _ => false

def phaseOrdinal : Origin → Option Nat
  | .sampler i | .code i | .simulator i _ => some i | _ => none

/-- A caller query to a selected call's internal point, in either temporal order.
Repeated reads are retained. There is NO disjointness premise. -/
def SharedOracleReuse (k : Nat) (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (p t : Nat) (origin other : Origin) (q : Q) (a b : A),
    log[p]? = some (Entry.read origin q a) ∧ phaseOrdinal origin = some k ∧
    log[t]? = some (Entry.read other q b) ∧ callerOrigin other = true

/-- Internal points reused across distinct calls, including honest/simulated
mixtures. These are different from the caller's before/after queries above. -/
def CrossCallOracleReuse (k : Nat) (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (p t : Nat) (origin other : Origin) (q : Q) (a b : A) (j : Nat),
    log[p]? = some (Entry.read origin q a) ∧ phaseOrdinal origin = some k ∧
    log[t]? = some (Entry.read other q b) ∧ phaseOrdinal other = some j ∧ j ≠ k

def reachedLoss (loss : Request → Nat → ℚ) (k : Nat)
    (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : ℚ :=
  (log.filterMap (fun e => match e with
    | .event (.request i r _) =>
      if i = k then some (loss r (readsFrom log callerOrigin)) else none
    | _ => none)).sum

def Law.expect {T : Type} (law : Law T) (f : T → ℚ) : ℚ :=
  (law.weights.map fun z => z.2 * f z.1).sum

def sumCalls (f : Nat → ℚ) : Nat → ℚ
  | 0 => 0
  | n+1 => sumCalls f n + f n

variable (E : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
  (law : Law (Draw Secrets Q A Seed))

/-- Complete SINGLE-CALL contextual experiment, not a marginal publication
claim. Quantification over C and the common arbitrary earlier schedule includes
every reachable earlier log, request chosen from it, and mixed persistent state.
The test sees the JOINT earlier and suffix, so averaging cannot hide correlations.
A law is fixed, not arbitrarily conditioned to reveal future coins. A lane must
establish this under its actual law, including any needed conditional-law lemma.
The public failed-check branch is the same checkedCall on both sides. Prover
bottom and withheld replies, submissions, further calls and oracle reuse remain
inside the tested joint distribution. No state conversion or exchangeability is
assumed: the dormant other store stays as specified by scheduled. -/
noncomputable def OneCallObligation (loss : Request → Nat → ℚ) : Prop :=
  ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (earlier : Nat → World) (k : Nat)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop),
    let realStep := fun d => scheduledExecution P E (singleSwitch earlier k .real) c C d
    let simStep := fun d => scheduledExecution P E (singleSwitch earlier k .simulated) c C d
    distributionDistance (law.mass (fun d => test (observation (realStep d))))
      (law.mass (fun d => test (observation (simStep d)))) ≤
    law.expect (fun d => reachedLoss loss k (simStep d).2) +
      law.mass (fun d => SharedOracleReuse k (realStep d).2 ∨ SharedOracleReuse k (simStep d).2) +
      law.mass (fun d => CrossCallOracleReuse k (realStep d).2 ∨ CrossCallOracleReuse k (simStep d).2)

def localCharge (loss : Request → Nat → ℚ)
    (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.expect (fun d => reachedLoss loss k (scheduledExecution P E (cutoff k) c C d).2)

noncomputable def sharedCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => SharedOracleReuse k (scheduledExecution P E (cutoff (k+1)) c C d).2 ∨
    SharedOracleReuse k (scheduledExecution P E (cutoff k) c C d).2)

noncomputable def crossCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => CrossCallOracleReuse k (scheduledExecution P E (cutoff (k+1)) c C d).2 ∨
    CrossCallOracleReuse k (scheduledExecution P E (cutoff k) c C d).2)

/-- Separate provider/law bounds, not extra campaign resources. Caller/phase
reuse includes queries before and after the call; internal reuse covers calls. -/
noncomputable def ReuseBound (shared cross : Budget → ℚ) : Prop :=
  ∀ b C, CampaignBudget P E c law b .real C → CampaignBudget P E c law b .simulated C →
    sumCalls (sharedCharge P E c law C) b.calls ≤ shared b ∧
    sumCalls (crossCharge P E c law C) b.calls ≤ cross b

/-- Uniformizing adaptive requests is separate from composition. In particular,
endpoint budgets alone do NOT assert that intermediate hybrid work is bounded. -/
def ReachedChargeBound (loss : Request → Nat → ℚ) (bound : Budget → ℚ) : Prop :=
  ∀ b C, CampaignBudget P E c law b .real C → CampaignBudget P E c law b .simulated C →
    sumCalls (localCharge P E c law loss C) b.calls ≤ bound b

 theorem distance_triangle (p q r : ℚ) : distributionDistance p r ≤
    distributionDistance p q + distributionDistance q r := by
  unfold distributionDistance
  apply max_le <;>
    have h1 := le_max_left (p-q) (q-p) <;>
    have h2 := le_max_right (p-q) (q-p) <;>
    have h3 := le_max_left (q-r) (r-q) <;>
    have h4 := le_max_right (q-r) (r-q) <;> linarith

theorem distance_chain (p f : Nat → ℚ) (n : Nat)
    (h : ∀ i, i < n → distributionDistance (p i) (p (i+1)) ≤ f i) :
    distributionDistance (p 0) (p n) ≤ sumCalls f n := by
  induction n with
  | zero => simp [distributionDistance, sumCalls]
  | succ n ih =>
    calc
      _ ≤ distributionDistance (p 0) (p n) + distributionDistance (p n) (p (n+1)) :=
        distance_triangle _ _ _
      _ ≤ sumCalls f n + f n := add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
      _ = sumCalls f (n+1) := rfl

theorem switch_real (k : Nat) : singleSwitch (fun _ => .real) k .real = cutoff (k+1) := by
  funext i
  simp only [singleSwitch, cutoff]
  split_ifs <;> simp_all <;> omega

theorem switch_sim (k : Nat) : singleSwitch (fun _ => .real) k .simulated = cutoff k := by
  funext i
  simp [singleSwitch, cutoff]

/-- The real budget gives the high endpoint; cutoff zero is the simulator.
There is no assumed execution join in this generic composition. -/
theorem hybrid_high_endpoint (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hb : CampaignBudget P E c law b .real C) (d : Draw Secrets Q A Seed)
    (hd : d ∈ law.weights.map Prod.fst) :
    scheduledExecution P E (cutoff b.calls) c C d = execution P E .real c C d := by
  exact scheduled_cutoff_real P E d d.oracle C c P.initial P.simInitial 0 0 0 b.calls (by
    rw [Nat.zero_add, requestCount_positions]
    exact (hb d hd).2.2)

theorem hybrid_low_endpoint : cutoff 0 = (fun _ => World.simulated) := by
  funext i
  simp [cutoff]

/-- Model-level finite composition: request-dependent losses are summed over
reached requests in the adjacent hybrids, plus explicitly bounded reuse terms.
Both stores and every query use the original interface's shared oracle. -/
theorem manyCallPrivacy_reached (loss : Request → Nat → ℚ)
    (one : OneCallObligation P E c law loss) (shared cross : Budget → ℚ)
    (reuse : ReuseBound P E c law shared cross) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget P E c law b .real C) (hs : CampaignBudget P E c law b .simulated C) :
    distributionDistance (law.mass (fun d => (execution P E .real c C d).1.1 = true))
      (law.mass (fun d => (execution P E .simulated c C d).1.1 = true)) ≤
    sumCalls (localCharge P E c law loss C) b.calls + shared b + cross b := by
  let p := fun i => law.mass (fun d => (scheduledExecution P E (cutoff i) c C d).1.1 = true)
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      localCharge P E c law loss C i + sharedCharge P E c law C i + crossCharge P E c law C i := by
    intro i hi
    have h := one C (fun _ => .real) i (fun z => z.1 = true)
    dsimp only at h
    rw [switch_real, switch_sim] at h
    simpa only [distributionDistance, max_comm, p, observation, localCharge, sharedCharge, crossCharge] using h
  have chain := distance_chain p (fun i => localCharge P E c law loss C i +
    sharedCharge P E c law C i + crossCharge P E c law C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => localCharge P E c law loss C i +
      sharedCharge P E c law C i + crossCharge P E c law C i) n =
      sumCalls (localCharge P E c law loss C) n + sumCalls (sharedCharge P E c law C) n +
      sumCalls (crossCharge P E c law C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; linarith
  rw [sums] at chain
  have high : p b.calls = law.mass (fun d => (execution P E .real c C d).1.1 = true) := by
    unfold p Law.mass
    congr 1
    apply List.map_congr_left
    intro z hz
    dsimp only
    have he := hybrid_high_endpoint P E c law b C hr z.1 (List.mem_map_of_mem hz)
    by_cases hp : (execution P E .real c C z.1).1.1 = true
    · have hp' : (scheduledExecution P E (cutoff b.calls) c C z.1).1.1 = true := by simpa only [he] using hp
      simp only [if_pos hp, if_pos hp']
    · have hp' : ¬ (scheduledExecution P E (cutoff b.calls) c C z.1).1.1 = true := by simpa only [he] using hp
      simp only [if_neg hp, if_neg hp']
  have low : p 0 = law.mass (fun d => (execution P E .simulated c C d).1.1 = true) := by
    simp only [p, scheduledExecution, hybrid_low_endpoint, scheduled_constant, execution]
  rw [high, low] at chain
  have bounds := reuse b C hr hs
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  linarith

def composedTerms (base shared cross : Budget → ℚ) : PrivacyTerms :=
  ⟨base, fun _ => 0, fun _ => 0, fun _ => 0, fun b => shared b + cross b, fun _ => 0, fun _ => 0⟩

theorem manyCallPrivacy_of_oneCall (loss : Request → Nat → ℚ)
    (one : OneCallObligation P E c law loss) (base shared cross : Budget → ℚ)
    (charges : ReachedChargeBound P E c law loss base)
    (reuse : ReuseBound P E c law shared cross) (b : Budget) :
    ManyCallPrivacy P E c law b (composedTerms base shared cross) := by
  intro C hr hs
  have h := manyCallPrivacy_reached P E c law loss one shared cross reuse b C hr hs
  have hc := charges b C hr hs
  simp only [PrivacyTerms.bound, composedTerms, add_zero]
  linarith

#print axioms OneCallObligation
#print axioms manyCallPrivacy_reached
#print axioms manyCallPrivacy_of_oneCall
end HonestCall
