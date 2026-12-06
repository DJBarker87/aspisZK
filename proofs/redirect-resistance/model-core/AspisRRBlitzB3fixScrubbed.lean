import AspisRRBlitzB3fixForward
import AspisRRBlitzGlueCoins

set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Scrubbed
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSwap AspisRR.RealComposition
open AspisRR.BlitzGlue AspisRR.BlitzB3fix.View AspisRR.BlitzB3fix.Quotient
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample K : Type}
variable [DecidableEq Q]
attribute [local instance] Classical.propDecidable

/-- Replacement randomness is independent of the original draw. Only this
scrubbed store, never the raw store, is exposed to quotient selectors. -/
def storeProject (scrub : Nat → K → SimStore → SimStore) (i : Nat) (η : K)
    (v : Vis Publication SimStore Q A) : Vis Publication SimStore Q A :=
  (v.1, scrub i η v.2.1, v.2.2)

def project (scrub : Nat → K → SimStore → SimStore) (i : Nat) (η : K)
    (v : Vis Publication SimStore Q A) : VisQ Publication SimStore Q A :=
  (v.1, scrub i η v.2.1, eraseCallReads i v.2.2)

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
variable (C : Campaign Public Witness Request Publication Q A Ctx)

/-- Unshown attempted patch and shown-only post-call view at the actual prefix.
The first component is used to define the event; it is not supplied to R. -/
noncomputable def callData (i : Nat) (d : Draw Secrets Q A Seed) :
    Option (Patch Q A × Vis Publication SimStore Q A) :=
  let z := prefixRun RP E ctx C i d
  match z.result with
  | .inl _ => none
  | .inr h => if RP.base.allowed h.c h.r then
      let w := (preTrace RP i h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss
        (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom d.oracle z.final
      some (w.result.1.2.filter (fun qa => !shownB RP h.deliver w.result.1.1 qa.1),
        (if h.deliver then some w.result.1.1 else none, w.result.2,
          (install i (w.result.1.2.filter (fun qa => shownB RP h.deliver w.result.1.1 qa.1)) w.final).1))
    else none

def hitAt (zero : Seed × Seed) (i : Nat)
    (R : Draw Secrets Q A Seed → Vis Publication SimStore Q A → List Q)
    (d : Draw Secrets Q A Seed) : Prop :=
  match callData RP E ctx C i d with
  | none => False
  | some z => ∃ qa ∈ z.1, qa.1 ∈ R (setCoins d i zero) z.2

def quotientHitAt (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed) (i : Nat)
    (R : Draw Secrets Q A Seed → K → VisQ Publication SimStore Q A → List Q)
    (z : Draw Secrets Q A Seed × K) : Prop :=
  hitAt RP E ctx C zero i (fun d v => R d z.2 (project scrub i z.2 v)) z.1

/-- Privacy/provider premise for the same actual law as the final theorem,
extended by independent replacement randomness. R sees neither the erased
current-call reads nor the retained current-call nonces. Background coins at i
are overwritten by zero. H remains part of the background, as needed by suffix
execution; hence the oracle averaging here is essential. -/
def ReachablePatchFreshQ (law : HonestCall.Law (Draw Secrets Q A Seed)) (klaw : HonestCall.Law K)
    (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n : Nat) (eps deltaFresh : ℚ) : Prop :=
  ∀ i, i < n → ∀ m (R : Draw Secrets Q A Seed → K → VisQ Publication SimStore Q A → List Q),
    (∀ d η v, (R d η v).length ≤ m) →
    (pairLaw law klaw).mass (quotientHitAt RP E ctx C scrub zero i R) ≤ m * eps + deltaFresh

/-- The full suffix journal records reads AND every attempted patch, including
dropped points. Raw simulator stores are absent. This is a projection of the
privacy lane's (result Bool, full journal, final oracle state) observation. -/
def suffixObservation (i : Nat) (d : Draw Secrets Q A Seed) (v : Vis Publication SimStore Q A) :
    List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) :=
  match (prefixRun RP E ctx C i d).result with
  | .inl _ => []
  | .inr h => ((pscheduled RP E (fun _ => .simulated) d (h.next v.1)
      h.c h.st v.2.1 (i+1) h.j h.o).runFrom d.oracle v.2.2).journal

def StoreScrubClash (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed) (i : Nat)
    (z : Draw Secrets Q A Seed × K) : Prop :=
  ∃ w, callData RP E ctx C i z.1 = some w ∧
    suffixObservation RP E ctx C i (setCoins z.1 i zero) w.2 ≠
      suffixObservation RP E ctx C i (setCoins z.1 i zero) (storeProject scrub i z.2 w.2)

/-- Abstract store-scrub premise, owner privacy lane. A concrete instance pays
deltaScrub >= mass(KeyClash_i) + 64*n/2^190, under its explicit provenance,
horizon, availability and KeysProduct55 hypotheses. This is a continuation
coupling requirement, not freshness of an arbitrary function of the raw store. -/
def StoreScrubBelow (law : HonestCall.Law (Draw Secrets Q A Seed)) (klaw : HonestCall.Law K)
    (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n : Nat) (deltaScrub : ℚ) : Prop :=
  ∀ i, i < n → (pairLaw law klaw).mass (StoreScrubClash RP E ctx C scrub zero i) ≤ deltaScrub

theorem pairLaw_left_mass {X Y : Type} (law : HonestCall.Law X) (klaw : HonestCall.Law Y) (ev : X → Prop) :
    (pairLaw law klaw).mass (fun z => ev z.1) = law.mass ev := by
  simp only [mass_ws, pairLaw, ws_pair, ws_const, klaw.normalized, one_mul]

/-- The store-scrub loss is additive once per call for its canonical suffix
selector. Read erasure and the first-divergence argument remain separate. -/
theorem store_scrub_hit_le (law : HonestCall.Law (Draw Secrets Q A Seed)) (klaw : HonestCall.Law K)
    (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n T i : Nat) (deltaScrub : ℚ) (hi : i < n)
    (hs : StoreScrubBelow RP E ctx C law klaw scrub zero n deltaScrub) :
    law.mass (hitAt RP E ctx C zero i (suffixList RP E ctx C i T)) ≤
      (pairLaw law klaw).mass (fun z => hitAt RP E ctx C zero i
        (fun d v => suffixList RP E ctx C i T d (storeProject scrub i z.2 v)) z.1) + deltaScrub := by
  rw [← pairLaw_left_mass _ klaw]
  refine le_trans (mass_mono _ _ _ (fun z h => ?_))
    ((mass_or_le _ _ _).trans (add_le_add (le_refl _) (hs i hi)))
  by_cases hb : StoreScrubClash RP E ctx C scrub zero i z
  · exact Or.inr hb
  · apply Or.inl
    cases hw : callData RP E ctx C i z.1 with
    | none => simp only [hitAt, hw] at h
    | some w =>
      have he : suffixObservation RP E ctx C i (setCoins z.1 i zero) w.2 =
          suffixObservation RP E ctx C i (setCoins z.1 i zero) (storeProject scrub i z.2 w.2) := by
        by_contra hn
        exact hb ⟨w, hw, hn⟩
      have hl : suffixList RP E ctx C i T (setCoins z.1 i zero) w.2 =
          suffixList RP E ctx C i T (setCoins z.1 i zero) (storeProject scrub i z.2 w.2) :=
        by
          cases hz : (prefixRun RP E ctx C i (setCoins z.1 i zero)).result <;>
            simpa [suffixList, suffixObservation, hz] using
              congrArg (fun log => (rAddrs (entries log)).take T) he
      simp only [hitAt, hw] at h ⊢
      simpa only [hl] using h

/-- Exact first remaining soundness residual. No theorem assumes this to claim
the missing final result. A single actual-run forward event per later ordinal
must cover erasure divergences, so there is no n-squared forward charge. -/
def HiddenReadScrubbedInclusion (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (n T S : Nat) : Prop :=
  ∀ z : Draw Secrets Q A Seed × K,
    requestCount (entries (AspisRR.RealSimSplit.simJournal RP E ctx C z.1)) ≤ n →
    nReads (entries (AspisRR.RealSimSplit.simJournal RP E ctx C z.1)) ≤ T →
    readsFrom (entries (AspisRR.RealSimSplit.simJournal RP E ctx C z.1)) AspisRR.RealCoupling.simSide ≤ S →
    HiddenRead RP (AspisRR.RealSimSplit.simJournal RP E ctx C z.1) →
      (∃ i, i < n ∧ quotientHitAt RP E ctx C scrub zero i
        (fun d _ v => suffixList RP E ctx C i T d v) z) ∨
      (∃ i, i < n ∧ Quotient.forwardHitAt RP E ctx C zero i (priorSimList RP E ctx C i S) z.1) ∨
      (∃ i, i < n ∧ StoreScrubClash RP E ctx C scrub zero i z)

#check @ReachablePatchFreshQ
#check @StoreScrubBelow
#check @HiddenReadScrubbedInclusion
#check @pairLaw_left_mass
#check @store_scrub_hit_le
#print axioms pairLaw_left_mass
#print axioms store_scrub_hit_le
end AspisRR.BlitzB3fix.Scrubbed
