import HonestCallProgrammed

/-! INTERFACE REVISION 2: revised one-call obligation, revised many-call
privacy and the finite hybrid composition restated for them. No lane import
and no concrete-system bound. The observation is the ORIGINAL `Seen`
projection of the ORIGINAL-format entries; aux records are never observed. -/
set_option autoImplicit false
namespace HonestCall.Rev2
open HonestCall

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- The other party's view: final bit and `visible` of the original-format log. -/
def pobservation {R : Type} (z : PRun Public Request Publication Q A Ctx (Bool × R)) :=
  (z.result.1, visible (entries z.journal))

/-- Point q was made public by call k's reply before log position t
(delivered or withheld; withholding does not shrink the carve-out, which only
makes the obligation harder). -/
def ExposedBefore (exposed : Publication → List Q) (k : Nat)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (t : Nat) (q : Q) : Prop :=
  ∃ (pos : Nat) (pub : Publication) (deliver : Bool), pos < t ∧
    log[pos]? = some (Entry.event (.replyReturned k (some pub) deliver)) ∧ q ∈ exposed pub

/-- Revised SharedOracleReuse: a caller read of a point read internally by call
k, EXCEPT a read made after k's reply of a point that reply exposes. A caller
recomputing public Fiat-Shamir challenges of a delivered proof is therefore not
charged; any caller read of an internal point BEFORE the reply still is. -/
def PrivateReuse (exposed : Publication → List Q) (k : Nat)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (p t : Nat) (origin other : Origin) (q : Q) (a b : A),
    log[p]? = some (Entry.read origin q a) ∧ phaseOrdinal origin = some k ∧
    log[t]? = some (Entry.read other q b) ∧ callerOrigin other = true ∧
    ¬ ExposedBefore exposed k log t q

/-- BAD EVENT 1 and 2, as they involve call k: a dropped patch OF call k (its
point was read earlier by anyone, or was patched earlier), or a later call's
patch dropped BECAUSE call k read or patched that point. -/
def DroppedPatch (k : Nat) (aux : List (Aux Q A)) : Prop :=
  ∃ (owner : Nat) (q : Q) (a : A) (outcome : PatchOutcome),
    Aux.patch owner q a outcome ∈ aux ∧ outcome ≠ .installed ∧
    (owner = k ∨ (∃ o, outcome = .readBefore o ∧ phaseOrdinal o = some k) ∨ outcome = .patchedBefore k)

/-- Patched-point reuse across calls: an internal read of call k answered from
another call's patch, or an internal read of another call answered from k's. -/
def ForeignPatchRead (k : Nat) (aux : List (Aux Q A)) : Prop :=
  ∃ (origin : Origin) (q : Q) (owner : Nat), Aux.patchedRead origin q owner ∈ aux ∧
    ((phaseOrdinal origin = some k ∧ owner ≠ k) ∨
     (owner = k ∧ ∃ j, phaseOrdinal origin = some j ∧ j ≠ k))

def ProgrammingBad (k : Nat) (aux : List (Aux Q A)) : Prop :=
  DroppedPatch k aux ∨ ForeignPatchRead k aux

/-- Cross-ordinal key reuse at call k: another REACHED call ordinal j ≠ k carries
the same key value under the lane's key projection (for Aspis: the nonce-key
coordinates compared by the reservation store, whose duplicate refusal is
visible). The obligation charges it; its summed mass is a separate bound. -/
def KeyClash {K : Type} (keyOf : Draw Secrets Q A Seed → Nat → K) (k : Nat) (d : Draw Secrets Q A Seed)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (j : Nat) (r : Request) (x : Public), j ≠ k ∧ Entry.event (.request j r x) ∈ log ∧ keyOf d j = keyOf d k

variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
  (law : Law (Draw Secrets Q A Seed)) {K : Type} (keyOf : Draw Secrets Q A Seed → Nat → K)

/-- REVISED one-call obligation. Same quantifiers as `OneCallObligation`
(arbitrary campaign, arbitrary common earlier schedule, selected ordinal k,
arbitrary joint test of prefix and continuation, later calls simulated), on the
ONE programmed oracle. Charges: the reached loss, revised caller reuse,
unchanged internal cross-call reuse, the programming bad events of k, and
cross-ordinal key reuse at k. -/
noncomputable def ROneCallObligation (loss : Request → Nat → ℚ) : Prop :=
  ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (earlier : Nat → World) (k : Nat)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop),
    let realStep := fun d => pscheduledExecution RP E (singleSwitch earlier k .real) c C d
    let simStep := fun d => pscheduledExecution RP E (singleSwitch earlier k .simulated) c C d
    distributionDistance (law.mass (fun d => test (pobservation (realStep d))))
      (law.mass (fun d => test (pobservation (simStep d)))) ≤
    law.expect (fun d => reachedLoss loss k (entries (simStep d).journal)) +
      law.mass (fun d => PrivateReuse RP.exposed k (entries (realStep d).journal) ∨
        PrivateReuse RP.exposed k (entries (simStep d).journal)) +
      law.mass (fun d => CrossCallOracleReuse k (entries (realStep d).journal) ∨
        CrossCallOracleReuse k (entries (simStep d).journal)) +
      law.mass (fun d => ProgrammingBad k (auxOf (realStep d).journal) ∨
        ProgrammingBad k (auxOf (simStep d).journal)) +
      law.mass (fun d => KeyClash keyOf k d (entries (realStep d).journal) ∨
        KeyClash keyOf k d (entries (simStep d).journal))

/-- The SAME obligation restricted to the all-real earlier schedule (calls before
k honest, k switched, calls after k simulated). This is the only instance the
composition uses, as in the original proof. Strictly weaker hypothesis. -/
noncomputable def ROneCallObligationReal (loss : Request → Nat → ℚ) : Prop :=
  ∀ (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop),
    let realStep := fun d => pscheduledExecution RP E (cutoff (k+1)) c C d
    let simStep := fun d => pscheduledExecution RP E (cutoff k) c C d
    distributionDistance (law.mass (fun d => test (pobservation (realStep d))))
      (law.mass (fun d => test (pobservation (simStep d)))) ≤
    law.expect (fun d => reachedLoss loss k (entries (simStep d).journal)) +
      law.mass (fun d => PrivateReuse RP.exposed k (entries (realStep d).journal) ∨
        PrivateReuse RP.exposed k (entries (simStep d).journal)) +
      law.mass (fun d => CrossCallOracleReuse k (entries (realStep d).journal) ∨
        CrossCallOracleReuse k (entries (simStep d).journal)) +
      law.mass (fun d => ProgrammingBad k (auxOf (realStep d).journal) ∨
        ProgrammingBad k (auxOf (simStep d).journal)) +
      law.mass (fun d => KeyClash keyOf k d (entries (realStep d).journal) ∨
        KeyClash keyOf k d (entries (simStep d).journal))

theorem rOneCall_real (loss : Request → Nat → ℚ) (h : ROneCallObligation RP E c law keyOf loss) :
    ROneCallObligationReal RP E c law keyOf loss := by
  intro C k test
  have h1 := h C (fun _ => .real) k test
  rw [switch_real, switch_sim] at h1
  exact h1

def PCampaignBudget (b : Budget) (world : World) (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  ∀ d, d ∈ law.weights.map Prod.fst → Budgeted b (entries (pexecution RP E world c C d).journal)

/-- The real budget is literally the original one. -/
theorem pcampaignBudget_real_iff (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx) :
    PCampaignBudget RP E c law b .real C ↔ CampaignBudget RP.base E c law b .real C := by
  unfold PCampaignBudget CampaignBudget
  constructor <;> intro h d hd
  · rw [← (pexecution_real RP E c C d).2.1]; exact h d hd
  · rw [(pexecution_real RP E c C d).2.1]; exact h d hd

/-- REVISED many-call privacy. The real side is the ORIGINAL `execution`. -/
noncomputable def RManyCallPrivacy (b : Budget) (eps : PrivacyTerms) : Prop :=
  ∀ C, CampaignBudget RP.base E c law b .real C → PCampaignBudget RP E c law b .simulated C →
    distributionDistance (law.mass (fun d => (execution RP.base E .real c C d).1.1 = true))
      (law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true)) ≤ eps.bound b

def plocalCharge (loss : Request → Nat → ℚ) (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.expect (fun d => reachedLoss loss k (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

noncomputable def psharedCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => PrivateReuse RP.exposed k (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    PrivateReuse RP.exposed k (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

noncomputable def pcrossCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => CrossCallOracleReuse k (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    CrossCallOracleReuse k (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

noncomputable def pprogCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => ProgrammingBad k (auxOf (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    ProgrammingBad k (auxOf (pscheduledExecution RP E (cutoff k) c C d).journal))

noncomputable def pkeyCharge (C : Campaign Public Witness Request Publication Q A Ctx) (k : Nat) : ℚ :=
  law.mass (fun d => KeyClash keyOf k d (entries (pscheduledExecution RP E (cutoff (k+1)) c C d).journal) ∨
    KeyClash keyOf k d (entries (pscheduledExecution RP E (cutoff k) c C d).journal))

/-- Separate provider/law bounds on the four summed event masses. -/
noncomputable def PReuseBound (shared cross prog keys : Budget → ℚ) : Prop :=
  ∀ b C, CampaignBudget RP.base E c law b .real C → PCampaignBudget RP E c law b .simulated C →
    sumCalls (psharedCharge RP E c law C) b.calls ≤ shared b ∧
    sumCalls (pcrossCharge RP E c law C) b.calls ≤ cross b ∧
    sumCalls (pprogCharge RP E c law C) b.calls ≤ prog b ∧
    sumCalls (pkeyCharge RP E c law keyOf C) b.calls ≤ keys b

def PReachedChargeBound (loss : Request → Nat → ℚ) (bound : Budget → ℚ) : Prop :=
  ∀ b C, CampaignBudget RP.base E c law b .real C → PCampaignBudget RP E c law b .simulated C →
    sumCalls (plocalCharge RP E c law loss C) b.calls ≤ bound b

theorem mass_congr_support {T : Type} (L : Law T) (e f : T → Prop)
    (h : ∀ d, d ∈ L.weights.map Prod.fst → (e d ↔ f d)) : L.mass e = L.mass f := by
  unfold Law.mass
  congr 1
  apply List.map_congr_left
  intro z hz
  have hz' := propext (h z.1 (List.mem_map_of_mem hz))
  rw [hz']

/-- High endpoint: under the real budget the last hybrid IS the original real execution. -/
theorem phybrid_high (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hb : CampaignBudget RP.base E c law b .real C) (d : Draw Secrets Q A Seed)
    (hd : d ∈ law.weights.map Prod.fst) :
    (pscheduledExecution RP E (cutoff b.calls) c C d).result = (execution RP.base E .real c C d).1 := by
  have hreal := pexecution_real RP E c C d
  have hcount : 0 + requestCount (entries (pexecution RP E .real c C d).journal) ≤ b.calls := by
    rw [hreal.2.1, Nat.zero_add, requestCount_positions]
    exact (hb d hd).2.2
  have he := pscheduled_cutoff_real RP E d d.oracle b.calls C c RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty rfl hcount
  unfold pscheduledExecution
  rw [he]
  exact hreal.1

/-- Revised finite composition. The telescoping argument of
`manyCallPrivacy_reached` transfers unchanged: only the two endpoint identities
are re-proved for the programmed oracle. It needs the obligation only for the
all-real earlier schedule. -/
theorem rmanyCallPrivacy_reached (loss : Request → Nat → ℚ)
    (one : ROneCallObligationReal RP E c law keyOf loss) (shared cross prog keys : Budget → ℚ)
    (reuse : PReuseBound RP E c law keyOf shared cross prog keys) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E c law b .real C) (hs : PCampaignBudget RP E c law b .simulated C) :
    distributionDistance (law.mass (fun d => (execution RP.base E .real c C d).1.1 = true))
      (law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true)) ≤
    sumCalls (plocalCharge RP E c law loss C) b.calls + shared b + cross b + prog b + keys b := by
  let p := fun i => law.mass (fun d => (pscheduledExecution RP E (cutoff i) c C d).result.1 = true)
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      plocalCharge RP E c law loss C i + psharedCharge RP E c law C i + pcrossCharge RP E c law C i +
        pprogCharge RP E c law C i + pkeyCharge RP E c law keyOf C i := by
    intro i hi
    have h := one C i (fun z => z.1 = true)
    dsimp only at h
    simpa only [distributionDistance, max_comm, p, pobservation, plocalCharge, psharedCharge,
      pcrossCharge, pprogCharge, pkeyCharge] using h
  have chain := distance_chain p (fun i => plocalCharge RP E c law loss C i + psharedCharge RP E c law C i +
    pcrossCharge RP E c law C i + pprogCharge RP E c law C i + pkeyCharge RP E c law keyOf C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => plocalCharge RP E c law loss C i + psharedCharge RP E c law C i +
      pcrossCharge RP E c law C i + pprogCharge RP E c law C i + pkeyCharge RP E c law keyOf C i) n =
      sumCalls (plocalCharge RP E c law loss C) n + sumCalls (psharedCharge RP E c law C) n +
      sumCalls (pcrossCharge RP E c law C) n + sumCalls (pprogCharge RP E c law C) n +
      sumCalls (pkeyCharge RP E c law keyOf C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; linarith
  rw [sums] at chain
  have high : p b.calls = law.mass (fun d => (execution RP.base E .real c C d).1.1 = true) := by
    apply mass_congr_support
    intro d hd
    rw [phybrid_high RP E c law b C hr d hd]
  have low : p 0 = law.mass (fun d => (pexecution RP E .simulated c C d).result.1 = true) := by
    simp only [p, pexecution, hybrid_low_endpoint]
  rw [high, low] at chain
  have bounds := reuse b C hr hs
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  linarith [bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]

/-- Programming and key charges are reported in the `other` and `ordinalKeys`
slots of PrivacyTerms. -/
def pcomposedTerms (base shared cross prog keys : Budget → ℚ) : PrivacyTerms :=
  ⟨base, fun _ => 0, fun _ => 0, fun _ => 0, fun b => shared b + cross b, keys, prog⟩

theorem rmanyCallPrivacy_of_oneCall (loss : Request → Nat → ℚ)
    (one : ROneCallObligation RP E c law keyOf loss) (base shared cross prog keys : Budget → ℚ)
    (charges : PReachedChargeBound RP E c law loss base)
    (reuse : PReuseBound RP E c law keyOf shared cross prog keys) (b : Budget) :
    RManyCallPrivacy RP E c law b (pcomposedTerms base shared cross prog keys) := by
  intro C hr hs
  have h := rmanyCallPrivacy_reached RP E c law keyOf loss (rOneCall_real RP E c law keyOf loss one)
    shared cross prog keys reuse b C hr hs
  have hc := charges b C hr hs
  simp only [PrivacyTerms.bound, pcomposedTerms]
  linarith

#print axioms ROneCallObligation
#print axioms rOneCall_real
#print axioms pcampaignBudget_real_iff
#print axioms phybrid_high
#print axioms rmanyCallPrivacy_reached
#print axioms rmanyCallPrivacy_of_oneCall
end HonestCall.Rev2
