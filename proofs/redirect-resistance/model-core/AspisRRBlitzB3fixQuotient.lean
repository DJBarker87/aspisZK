import AspisRRBlitzB3fixView
import AspisRRBlitzB3fixLeak

set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Quotient
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSwap AspisRR.RealComposition
open AspisRR.BlitzB3fix.View
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- A canonical representative, not a new observational channel: the same
reply and store, with just ordinal i's simulator reads erased from the state. -/
abbrev VisQ (Publication SimStore Q A : Type) := Vis Publication SimStore Q A

def project (i : Nat) (v : Vis Publication SimStore Q A) : VisQ Publication SimStore Q A :=
  (v.1, v.2.1, eraseCallReads i v.2.2)

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def hidHitQ (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (R : VisQ Publication SimStore Q A → List Q) (σ : Seed × Seed) : Prop :=
  let w := (preTrace RP i c r x ss σ.1 σ.2).runFrom H s
  ∃ qa ∈ w.result.1.2, shownB RP deliver w.result.1.1 qa.1 = false ∧
    qa.1 ∈ R (project i (if deliver then some w.result.1.1 else none, w.result.2,
      (install i (w.result.1.2.filter fun qb => shownB RP deliver w.result.1.1 qb.1) w.final).1))

/-- The direct fixed-H proposal. Retained to state its additional obstruction;
it is NOT claimed to be instantiable for answer-only root-closing addresses. -/
def PatchFreshQBelow (n : Nat) (slaw : Nat → Law (Seed × Seed)) (eps delta : ℚ) : Prop :=
  ∀ i, i < n → ∀ c r x ss H s deliver m (R : VisQ Publication SimStore Q A → List Q),
    (∀ v, (R v).length ≤ m) →
    (slaw i).mass (hidHitQ RP i c r x ss H s deliver R) ≤ m * eps + delta

/-- The one-call patch has a constant address under a constant oracle, even
with the corrected quotient view and with no store leak. -/
theorem constant_oracle_hit (i : Nat) (σ : Nat × Nat) :
    hidHitQ Leak.provider i () () () () (fun _ => 0) OracleState.empty false (fun _ => [1]) σ := by
  simp [hidHitQ, preTrace, Leak.provider, plift, embed, lift, PTrace.bind, PTrace.runFrom,
    OracleState.empty, effective, findPatch, shownB]

theorem quotient_fixedH_forces_one (n : Nat) (hn : 0 < n) (slaw : Nat → Law (Nat × Nat))
    (eps delta : ℚ) (h : PatchFreshQBelow Leak.provider n slaw eps delta) : 1 ≤ eps + delta := by
  have hp := h 0 hn () () () () (fun _ => 0) OracleState.empty false 1 (fun _ => [1]) (by intro v; simp)
  have hm : (slaw 0).mass (hidHitQ Leak.provider 0 () () () () (fun _ => 0)
      OracleState.empty false (fun _ => [1])) = 1 := by
    rw [mass_congr _ _ (fun _ => True) (fun σ => iff_true_intro (constant_oracle_hit 0 σ)), mass_true]
  rw [hm] at hp
  simpa using hp

variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (C : Campaign Public Witness Request Publication Q A Ctx)

/-- Exact actual prefix before i. Neither its execution nor its result uses
call i's coins; pre_congr is the imported structural proof of that fact. -/
def prefixRun (i : Nat) (d : Draw Secrets Q A Seed) :=
  (pre RP E d i C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty

/-- One-call event, averaged jointly over oracle and coins. R receives the
background draw with current coins removed, plus the projected output. It is
not given the call's raw read list or returned patch. -/
def quotientHitAt (zero : Seed × Seed) (i : Nat)
    (R : Draw Secrets Q A Seed → VisQ Publication SimStore Q A → List Q)
    (d : Draw Secrets Q A Seed) : Prop :=
  let z := prefixRun RP E ctx C i d
  match z.result with
  | .inl _ => False
  | .inr h => RP.base.allowed h.c h.r ∧
      hidHitQ RP i h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss d.oracle z.final h.deliver
        (R (setCoins d i zero)) (d.simSamplerCoins i, d.simCodeCoins i)

/-- Proposed provider/privacy premise, under the SAME law and campaign as the
final theorem. The background may contain H and other coins; current coins are
scrubbed. The full post-call SimStore is retained. No claim of satisfiability
for RP_L is made without a joint provider/law instance. -/
def ReachablePatchFreshQ (law : Law (Draw Secrets Q A Seed)) (zero : Seed × Seed)
    (n : Nat) (eps delta : ℚ) : Prop :=
  ∀ i, i < n → ∀ m (R : Draw Secrets Q A Seed → VisQ Publication SimStore Q A → List Q),
    (∀ d v, (R d v).length ≤ m) →
      law.mass (quotientHitAt RP E ctx C zero i R) ≤ m * eps + delta

/-- Fixed-list forward event: the list cannot depend on current coins or
current call outputs. Dropped and shown patch points are included. -/
def forwardHitAt (zero : Seed × Seed) (i : Nat) (L : Draw Secrets Q A Seed → List Q)
    (d : Draw Secrets Q A Seed) : Prop :=
  let z := prefixRun RP E ctx C i d
  match z.result with
  | .inl _ => False
  | .inr h => RP.base.allowed h.c h.r ∧
      ∃ qa ∈ ((preTrace RP i h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom d.oracle z.final).result.1.2,
        qa.1 ∈ L (setCoins d i zero)

/-- Proposed averaged fixed-list provider premise, before the later call's
coins are drawn. This replaces a false universal-fixed-oracle premise. -/
def ForwardFreshBelow (law : Law (Draw Secrets Q A Seed)) (zero : Seed × Seed)
    (n : Nat) (epsFwd : ℚ) : Prop :=
  ∀ i, i < n → ∀ m (L : Draw Secrets Q A Seed → List Q),
    (∀ d, (L d).length ≤ m) → law.mass (forwardHitAt RP E ctx C zero i L) ≤ m * epsFwd

/-- Canonical quotient selector: run the suffix from the projected state and
take at most T read addresses. Its background input has current coins removed. -/
def suffixList (i T : Nat) (d : Draw Secrets Q A Seed) (v : VisQ Publication SimStore Q A) : List Q :=
  match (prefixRun RP E ctx C i d).result with
  | .inl _ => []
  | .inr h => (rAddrs (entries ((pscheduled RP E (fun _ => .simulated) d (h.next v.1)
      h.c h.st v.2.1 (i+1) h.j h.o).runFrom d.oracle v.2.2).journal)).take T

/-- The actual prefix's simulator-side reads, truncated to the proven envelope.
Each later call is charged once against this entire list, not once per owner. -/
def priorSimList (i S : Nat) (d : Draw Secrets Q A Seed) : List Q :=
  (((prefixRun RP E ctx C i d).final.reads.filter (fun qo =>
    match qo.2 with | .simulator _ _ => true | _ => false)).map Prod.fst).take S

/-- FIRST UNPROVED LEMMA. Earliest hidden read plus first divergence should
embed every erasure clash in the actual run's forward event. This is a named
residual, never an assumption used to manufacture a proved final theorem. -/
def HiddenReadQuotientInclusion (zero : Seed × Seed) (n T S : Nat) : Prop :=
  ∀ d : Draw Secrets Q A Seed,
    requestCount (entries (AspisRR.RealSimSplit.simJournal RP E ctx C d)) ≤ n →
    nReads (entries (AspisRR.RealSimSplit.simJournal RP E ctx C d)) ≤ T →
    readsFrom (entries (AspisRR.RealSimSplit.simJournal RP E ctx C d)) AspisRR.RealCoupling.simSide ≤ S →
    HiddenRead RP (AspisRR.RealSimSplit.simJournal RP E ctx C d) →
      (∃ i, i < n ∧ quotientHitAt RP E ctx C zero i (suffixList RP E ctx C i T) d) ∨
      (∃ i, i < n ∧ forwardHitAt RP E ctx C zero i (priorSimList RP E ctx C i S) d)

#check @constant_oracle_hit
#check @quotient_fixedH_forces_one
#print axioms constant_oracle_hit
#print axioms quotient_fixedH_forces_one
#check @ReachablePatchFreshQ
#check @ForwardFreshBelow
#check @HiddenReadQuotientInclusion
end AspisRR.BlitzB3fix.Quotient
