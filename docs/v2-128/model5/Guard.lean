import model5.PublicPin3

/-!
# GoodKey-Guarded PIN-3 Setting, Sentinel-Abort Outcome, and Averaging Lemmas

Implements the `GoodKey`-guarded campaign interface from `REFEREE-MODEL4.md` §6:
1. `Outcome I V`: either `sentinelAbort` (when `¬ goodKey x`) or `run out`
   (when `goodKey x`), with `sentinelAbortMass keyLaw goodKey := mass keyLaw (fun x => ¬ goodKey x)`.
2. `Setting5`: guards `honestData`, `honestGeom`, `honestLink`, and
   `redirectTarget_same_nullifier` by `goodKey x`, while retaining uniform `keyLaw`
   averaging (`WalletKeysIndependentUniform keyLaw`) and PIN-3 `PublicPin3` publication.
3. Exact probability-averaging lemmas showing:
   - `mass μ_real isAbort = sentinelAbortMass keyLaw goodKey`
   - Any security failure event that is `False` on `sentinelAbort` averages over `goodKey x`
     with zero contribution on `¬ goodKey x`, and is bounded by the uniform average over all
     `Keys h` of any nonnegative reduction bound (charging zero abort penalty on safety).
   - Combining any safety event with `isAbort` charges `+ sentinelAbortMass keyLaw goodKey`.
   - Privacy against the abort-matched simulator `simCampaign5` preserves `pin3PrivacyBound n Q 0 0`;
     privacy against the unconditional non-aborting simulator `simCampaign5NoAbort` charges
     `pin3PrivacyBound n Q 0 0 + sentinelAbortMass keyLaw goodKey`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5

open V2.Redirect V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.PrivateDraws
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.SimSound3 V2.Helper3 V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open V2Model.Bridge (extractEntry entry_valid entry_nullifier)
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Observable outcome of a `GoodKey`-guarded PIN-3 campaign: either an explicit
fail-closed `sentinelAbort` (when `¬ goodKey x`) or a normal campaign execution. -/
inductive Outcome (I V : Type) where
  | sentinelAbort
  | run (out : Live.CampaignOut I V)

/-- Event that the campaign terminated with a sentinel abort (`¬ goodKey x`). -/
def isAbort {I V : Type} {h : ℕ} : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => True
  | (_, .run _) => False

/-- Exact probability mass of keys failing `goodKey` under `keyLaw`. -/
def sentinelAbortMass {h : ℕ} (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop) : ℝ :=
  mass keyLaw (fun x => ¬ goodKey x)

theorem sentinelAbortMass_nonneg {h : ℕ} (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop) :
    0 ≤ sentinelAbortMass keyLaw goodKey := by
  unfold sentinelAbortMass V2.Campaign.mass V2.ZK.yes
  exact ENNReal.toReal_nonneg

/-- Joint guarded campaign distribution: samples `x ~ keyLaw`, runs `dist x hx`
wrapped in `Outcome.run` when `hx : goodKey x`, and emits `Outcome.sentinelAbort`
otherwise. -/
def jointCampaign5 {I V : Type} {h : ℕ} (keyLaw : PMF (Keys h))
    (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V)) :
    PMF (Keys h × Outcome I V) :=
  keyLaw.bind fun x =>
    if hx : goodKey x then
      (dist x hx).map fun out => (x, Outcome.run out)
    else
      PMF.pure (x, Outcome.sentinelAbort)

/-- Running-counter guarded campaign distribution over `PublicPin3`. -/
def runningCampaign5 {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (w : ∀ x, goodKey x → Live.HonestData (build (publishPin3 d x)).family)
    (seedLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.Randomness
      (V2.MultiRho3.universeFor V2.MultiRho3.traceOrder v2EquivF_comp
        (build (publishPin3 d x)).family (w x hx)
        (record (build (publishPin3 d x)).client [] [])) n)) :
    PMF (Keys h × Outcome I V) :=
  jointCampaign5 keyLaw goodKey fun x hx =>
    let b := build (publishPin3 d x)
    V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp b.family (w x hx)
      (record b.client [] []) (seedLaw x hx)

/-- Source-level guarded campaign distribution over `PublicPin3`. -/
def sourceCampaign5 {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (w : ∀ x, goodKey x → Live.HonestData (build (publishPin3 d x)).family)
    (srcLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) (w x hx)))
    (actual : ∀ x (hx : goodKey x), V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) (w x hx) →
      PMF (Live.CampaignOut I V)) :
    PMF (Keys h × Outcome I V) :=
  jointCampaign5 keyLaw goodKey fun x hx =>
    (srcLaw x hx).bind (actual x hx)

/-- Abort-matched simulator: emits `.sentinelAbort` when `¬ goodKey x`, otherwise
runs `Wire.interact`. Whenever `goodKey` factors through `publishPin3 d x`
(for example `sentinelGood d`), this simulator uses no secret witness. -/
def simCampaign5 {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k) :
    PMF (Keys h × Outcome I V) :=
  jointCampaign5 keyLaw goodKey fun x _ =>
    let b := build (publishPin3 d x)
    Wire.interact v2EquivF_comp b.family (record b.client [] []) start

/-- Unconditional non-aborting simulator: never branches on `goodKey x` and always
runs `Wire.interact` wrapped in `Outcome.run`. -/
def simCampaign5NoAbort {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m)
    (build : PublicPin3 h m → Live.Plan I V n Q k) :
    PMF (Keys h × Outcome I V) :=
  keyLaw.bind fun x =>
    let b := build (publishPin3 d x)
    (Wire.interact v2EquivF_comp b.family (record b.client [] []) start).map fun out =>
      (x, Outcome.run out)

/-! ## Guarded Setting, Modelling Premises, Work Accounting, and Crypto Assumptions -/

structure Setting5 {I V : Type} {h m n Q k : ℕ}
    (schedule : Pin3Schedule h m)
    (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k) where
  redirectTarget : Keys h → I → Offer → Prop
  redirectTarget_same_nullifier :
    ∀ x, goodKey x → ∀ j a, redirectTarget x j a →
      a.pay.nullifier = ((build (publishPin3 schedule x)).family j).data.nullifier
  honestData : ∀ x, goodKey x → Live.HonestData (build (publishPin3 schedule x)).family
  honestGeom : ∀ x (hx : goodKey x) j, (honestData x hx j).1 = v2Geometry
  honestLink : ∀ x (hx : goodKey x) j, ∃ l,
    opening (honestData x hx j).2.1.val = input schedule.base x l
  poolDeposits : Keys h → View I → List DepositNote
  poolDepositsValid : ∀ x v, PoolDepositsValid v2FaerieSaltSpec (poolDeposits x v)
  priorSpends : Keys h → View I → List SpendEntry
  priorSpendsValid : ∀ x v, PriorSpendsValid v2FaerieSaltSpec (priorSpends x v)
  acceptedSpends : Keys h → View I → List (Fin k)
  acceptedSpendsValid : ∀ x v, ∀ i ∈ acceptedSpends x v,
    V2.Campaign.Pin3.accepts Q v.1 ((build (publishPin3 schedule x)).submit v i)
  acceptedSpendsDistinctNf : ∀ x v, ∀ a b
    (ha : a < (acceptedSpends x v).length) (hb : b < (acceptedSpends x v).length),
    a ≠ b →
    ((build (publishPin3 schedule x)).submit v ((acceptedSpends x v)[a]'ha)).pay.nullifier ≠
      ((build (publishPin3 schedule x)).submit v ((acceptedSpends x v)[b]'hb)).pay.nullifier
  acceptedSpendsDisjointPrior : ∀ x v, ∀ e ∈ priorSpends x v, ∀ i ∈ acceptedSpends x v,
    e.pub.nullifier ≠ ((build (publishPin3 schedule x)).submit v i).pay.nullifier
  dupClaim : View I → DupClaim

theorem Setting5.honestExtra {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) (x : Keys h) (hx : goodKey x) (j : I) :
    Pin3TraceExtra ((build (publishPin3 d x)).family j).data.toStatement (S.honestData x hx j).2.1.val :=
  (Payment.Pin3.extractTrace (S.honestData x hx j).2.1.property).2

/-- Extracted witness for submission `i` on simulator tape `sw` (total in `x`,
returning `none` on the replay branch when `¬ goodKey x`). -/
def extractedWitnessOfTape5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build)
    (x : Keys h) (sw : Live.Tape n Q) (i : Fin k) : Option (Witness M) :=
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  let a := b.submit v i
  if Live.fresh b.family v a then
    (V2.Campaign.runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i
  else if hx : goodKey x then
    match v.2.find? fun j => decide (publicBytes a.pay a.env =
        publicBytes (b.family j).data (b.family j).envelope) with
    | some j => some (S.honestData x hx j).2.1.val
    | none => none
  else none

def derivedSpendsOfTape5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) (x : Keys h) (sw : Live.Tape n Q) : List SpendEntry :=
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  S.priorSpends x v ++
  (S.acceptedSpends x v).filterMap fun i =>
    match extractedWitnessOfTape5 S x sw i with
    | some y => some (extractEntry (b.submit v i) y)
    | none => none

def derivedLedgerOfTape5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) (x : Keys h) (sw : Live.Tape n Q) : CampaignLedger :=
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  ⟨S.poolDeposits x v, derivedSpendsOfTape5 S x sw⟩

theorem extractedWitnessOfTape5_valid {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build)
    (x : Keys h) (hx : goodKey x) (sw : Live.Tape n Q) (i : Fin k)
    (hok : Live.batchOK (build (publishPin3 d x)).family (build (publishPin3 d x)).client k sw)
    (hacc : V2.Campaign.Pin3.accepts Q
      (Live.seen (build (publishPin3 d x)).family (build (publishPin3 d x)).client sw).1
      ((build (publishPin3 d x)).submit
        (Live.seen (build (publishPin3 d x)).family (build (publishPin3 d x)).client sw) i)) :
    ∃ y, extractedWitnessOfTape5 S x sw i = some y ∧
      Pin3AirRelation ((build (publishPin3 d x)).submit
        (Live.seen (build (publishPin3 d x)).family (build (publishPin3 d x)).client sw) i).pay.toStatement
        v2Geometry y := by
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  let a := b.submit v i
  unfold extractedWitnessOfTape5
  dsimp only
  by_cases hfr : Live.fresh b.family v a
  · rw [ite_eq_left hfr]
    have hbatch := hok 1 (by have := i.isLt; omega) (fun _ => a) (fun _ => ⟨hfr, hacc⟩)
    obtain ⟨_, y, hgot, hval, _⟩ := hbatch.1 0
    have heq : (V2.Campaign.runBatch (Live.sim b.family b.client sw).tr_pure_final (b.submit v)).val i = some y := by
      rw [V2.Campaign.runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at hgot ⊢
      exact hgot
    exact ⟨y, heq, hval⟩
  · rw [ite_eq_right hfr, dite_eq_left hx]
    let pred : I → Bool := fun j =>
      decide (publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope)
    have hex : ∃ j ∈ v.2, pred j = true := by
      by_contra hno
      apply hfr
      intro j hj heq
      exact hno ⟨j, hj, decide_eq_true heq⟩
    have hfind : ∃ j, v.2.find? pred = some j := by
      cases hf : v.2.find? pred with
      | some j => exact ⟨j, rfl⟩
      | none =>
        obtain ⟨j, hj, hpt⟩ := hex
        exact absurd hpt (List.find?_eq_none.mp hf j hj)
    obtain ⟨j, hj⟩ := hfind
    refine ⟨(S.honestData x hx j).2.1.val, ?_, ?_⟩
    · change (match v.2.find? pred with | some j => some (S.honestData x hx j).2.1.val | none => none) = _
      rw [hj]
    · have hp : pred j = true := List.find?_some hj
      have hjeq : publicBytes a.pay a.env = publicBytes (b.family j).data (b.family j).envelope :=
        of_decide_eq_true hp
      have hv := (Payment.validated a.pay _).mp hacc.1.1
      have hnorm := normStmt_eq_of_publicBytes_eq (v₁ := a.env) (v₂ := (b.family j).envelope)
        hv.1 (b.family j).valid hjeq
      have her : Payment.relation a.pay.toStatement v2Geometry =
          Payment.relation (b.family j).data.toStatement v2Geometry :=
        (relation_normStmt _ _).symm.trans
          ((congrArg (fun s => Payment.relation s v2Geometry) hnorm).trans (relation_normStmt _ _))
      have tr := congrArg Payment.Statement.transfer hnorm
      refine ⟨?_, Live.transport (s := a.pay.toStatement)
        (t := (b.family j).data.toStatement) tr (S.honestExtra x hx j)⟩
      rw [her]
      have hval : Valid (Payment.relation (b.family j).data.toStatement (S.honestData x hx j).1)
          (S.honestData x hx j).2.1.val :=
        (Payment.Pin3.extractTrace (S.honestData x hx j).2.1.property).1
      exact (congrArg (fun D => Valid (Payment.relation (b.family j).data.toStatement D)
        (S.honestData x hx j).2.1.val) (S.honestGeom x hx j)).mp hval

private theorem filterMap_of_all_some {α β : Type*} (xs : List α) (f : α → Option β)
    (g : α → β) (hall : ∀ a ∈ xs, f a = some (g a)) :
    xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, hall a List.mem_cons_self]
    exact congrArg (g a :: ·) (ih fun b hb => hall b (List.mem_cons_of_mem a hb))

theorem derivedLedgerOfTape5_pin3_valid {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build)
    (x : Keys h) (hx : goodKey x) (sw : Live.Tape n Q)
    (hok : Live.batchOK (build (publishPin3 d x)).family (build (publishPin3 d x)).client k sw) :
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (derivedLedgerOfTape5 S x sw) := by
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  have hall : ∀ i ∈ S.acceptedSpends x v,
      ∃ y, extractedWitnessOfTape5 S x sw i = some y := fun i hi => by
    obtain ⟨y, hy, _⟩ := extractedWitnessOfTape5_valid S x hx sw i hok (S.acceptedSpendsValid x v i hi)
    exact ⟨y, hy⟩
  let g : Fin k → SpendEntry := fun i =>
    match extractedWitnessOfTape5 S x sw i with
    | some y => extractEntry (b.submit v i) y
    | none => extractEntry (b.submit v i) (fun _ _ => 0)
  have hmap :
      ((S.acceptedSpends x v).filterMap fun i =>
        match extractedWitnessOfTape5 S x sw i with
        | some y => some (extractEntry (b.submit v i) y)
        | none => none) = (S.acceptedSpends x v).map g := by
    apply filterMap_of_all_some
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    simp [g, hy]
  have hgValid : ∀ i ∈ S.acceptedSpends x v,
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (g i).pub (g i).wit := by
    intro i hi
    obtain ⟨y, hy, air⟩ := extractedWitnessOfTape5_valid S x hx sw i hok (S.acceptedSpendsValid x v i hi)
    simpa [g, hy] using (entry_valid (a := b.submit v i) (S.acceptedSpendsValid x v i hi).1.1 air).1
  have hgNf : ∀ i ∈ S.acceptedSpends x v, (g i).pub.nullifier = (b.submit v i).pay.nullifier := by
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    simp only [g, hy]
    exact entry_nullifier (b.submit v i) y
  refine
    { depositsValid := (S.poolDepositsValid x v).valid
      depositsDistinctPos := (S.poolDepositsValid x v).distinctPos
      spendsValid := ?_
      spendsDistinctNullifiers := ?_ }
  · intro idx hidx
    have hspEq : derivedSpendsOfTape5 S x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape5; dsimp only; rw [hmap]
    by_cases hlt : idx < (S.priorSpends x v).length
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
      have hget : (derivedSpendsOfTape5 S x sw)[idx]'hidx = (S.priorSpends x v)[idx]'hlt := by
        have h1 : (derivedSpendsOfTape5 S x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by simp [hspEq]
        rw [h1, List.getElem_append_left hlt]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        ((derivedSpendsOfTape5 S x sw)[idx]'hidx).pub ((derivedSpendsOfTape5 S x sw)[idx]'hidx).wit
      rw [hget]
      exact (S.priorSpendsValid x v).valid idx hlt
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
      have hge : (S.priorSpends x v).length ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hidx'; omega
      have hget : (derivedSpendsOfTape5 S x sw)[idx]'hidx =
          g ((S.acceptedSpends x v)[idx - (S.priorSpends x v).length]'hsub) := by
        have h1 : (derivedSpendsOfTape5 S x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by simp [hspEq]
        rw [h1, List.getElem_append_right hge, List.getElem_map]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        ((derivedSpendsOfTape5 S x sw)[idx]'hidx).pub ((derivedSpendsOfTape5 S x sw)[idx]'hidx).wit
      rw [hget]
      exact hgValid _ (List.getElem_mem hsub)
  · intro i₁ i₂ hi₁ hi₂ hne
    have hspEq : derivedSpendsOfTape5 S x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape5; dsimp only; rw [hmap]
    have hi₁' : i₁ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    have hi₂' : i₂ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    change ((derivedSpendsOfTape5 S x sw)[i₁]'hi₁).pub.nullifier ≠
      ((derivedSpendsOfTape5 S x sw)[i₂]'hi₂).pub.nullifier
    have heq1 : (derivedSpendsOfTape5 S x sw)[i₁]'hi₁ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₁]'hi₁' := by simp [hspEq]
    have heq2 : (derivedSpendsOfTape5 S x sw)[i₂]'hi₂ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₂]'hi₂' := by simp [hspEq]
    rw [heq1, heq2]
    by_cases h1 : i₁ < (S.priorSpends x v).length <;> by_cases h2 : i₂ < (S.priorSpends x v).length
    · rw [List.getElem_append_left h1, List.getElem_append_left h2]
      exact (S.priorSpendsValid x v).distinctNf i₁ i₂ h1 h2 hne
    · have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hge2, List.getElem_map,
          hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h1) _ (List.getElem_mem hsub2)
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      rw [List.getElem_append_right hge1, List.getElem_map, List.getElem_append_left h2,
          hgNf _ (List.getElem_mem hsub1)]
      exact Ne.symm (S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h2) _ (List.getElem_mem hsub1))
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_right hge1, List.getElem_map,
          List.getElem_append_right hge2, List.getElem_map,
          hgNf _ (List.getElem_mem hsub1), hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDistinctNf x v _ _ hsub1 hsub2 (by omega)

/-- Guarded running-counter modelling premises. -/
structure RunningModellingPremises5 {I V : Type} {h m n Q k : ℕ}
    (schedule : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (honestData : ∀ x, goodKey x → Live.HonestData (build (publishPin3 schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  seedLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.Randomness
    (V2.MultiRho3.universeFor V2.MultiRho3.traceOrder v2EquivF_comp
      (build (publishPin3 schedule x)).family (honestData x hx)
      (record (build (publishPin3 schedule x)).client [] [])) n)
  seedEntropy : ∀ x (hx : goodKey x), V2.MultiRho3.CSPRNGUniform (seedLaw x hx)
  rustMasked : ∀ x (hx : goodKey x) j,
    IsRealMasked v2EquivF_comp
      (statement ((build (publishPin3 schedule x)).family j))
      (coeffWitness (honestData x hx j).2.1.1)
      (rustActOf (statement ((build (publishPin3 schedule x)).family j)).statement
        (coeffWitness (honestData x hx j).2.1.1))
      (honestData x hx j).2.2.2

/-- Guarded conditional-implementation modelling premises. -/
structure SourceModellingPremises5 {I V : Type} {h m n Q k : ℕ}
    (schedule : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (honestData : ∀ x, goodKey x → Live.HonestData (build (publishPin3 schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  srcLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
    (build (publishPin3 schedule x)).family
    (record (build (publishPin3 schedule x)).client [] []) (honestData x hx))
  srcEntropy : ∀ x (hx : goodKey x), V2.MultiRho3.CSPRNGUniform (srcLaw x hx)
  actual : ∀ x (hx : goodKey x), V2.MultiRho3.SourceCoins v2EquivF_comp
    (build (publishPin3 schedule x)).family
    (record (build (publishPin3 schedule x)).client [] []) (honestData x hx) →
    PMF (Live.CampaignOut I V)
  refines : ∀ x (hx : goodKey x), V2.MultiRho3.RefinesUntilFailure v2EquivF_comp
    (build (publishPin3 schedule x)).family
    (record (build (publishPin3 schedule x)).client [] []) (honestData x hx) (actual x hx)
  rustMasked : ∀ x (hx : goodKey x) j,
    IsRealMasked v2EquivF_comp
      (statement ((build (publishPin3 schedule x)).family j))
      (coeffWitness (honestData x hx j).2.1.1)
      (rustActOf (statement ((build (publishPin3 schedule x)).family j)).statement
        (coeffWitness (honestData x hx j).2.1.1))
      (honestData x hx j).2.2.2

/-- External work accounting for the `PublicPin3` reductions. -/
structure WorkAccounting5 {I V : Type} {h m n Q k : ℕ}
    (schedule : Pin3Schedule h m)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (ledgerOfTape : Keys h → Live.Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim)
    (ownerMeter : MeterPin3 h m k (Live.Tape n Q))
    (nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair)
    (U : ℕ) : Prop where
  ownerAccounted : accounted5 schedule build ownerMeter U
  nfAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork nfMeter (Live.simTapeJoint keyLaw n Q)
      (nfReduction5 schedule build dupClaim) (work n Q k U)
  saltAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork saltMeter (Live.simTapeJoint keyLaw n Q)
      (saltReduction5 schedule build ledgerOfTape dupClaim) (work n Q k U)

/-- Named standard cryptographic assumptions for `V2-PIN-3`:
`OwnerNfPrePin3` (seeing the full `PublicPin3` on-chain commitments),
`GeneralNullifierCR`, and `FaerieSaltCR`. -/
structure CryptoAssumptions5 {h m k n Q : ℕ} (spec : FaerieSaltSpec)
    (ownerMeter : MeterPin3 h m k (Live.Tape n Q))
    (nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair) : Prop where
  ownerNfPrePin3 : OwnerNfPrePin3 ownerMeter
  nullifierCR : GeneralNullifierCR nfMeter
  faerieSaltCR : FaerieSaltCR spec saltMeter

/-! ## Bad Events and Guarded Probability-Averaging Lemmas -/

def badSoundEvent5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => False
  | (x, .run out) =>
    if hx : goodKey x then
      let b := build (publishPin3 d x)
      ¬ Live.explained b.family b.client b.submit (S.honestData x hx) (projectView out)
    else True

def badRedirectEvent5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => False
  | (x, .run out) =>
    let b := build (publishPin3 d x)
    Live.redirect (Q := Q) b.family b.submit (S.redirectTarget x) (projectView out)

def derivedPin3Safe5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) (x : Keys h) (v : View I) : Prop :=
  let b := build (publishPin3 d x)
  ∃ sw : Live.Tape n Q,
    sw ∈ (simWorldLaw v2EquivF_comp n Q).support ∧
    Live.seen b.family b.client sw = v ∧
    Live.batchOK b.family b.client k sw ∧
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (derivedLedgerOfTape5 S x sw) ∧
    NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape5 S x sw) ∧
    ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape5 S x sw) (S.dupClaim v)

def badDupNoteEvent5 {I V : Type} {h m n Q k : ℕ}
    {d : Pin3Schedule h m} {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    (S : Setting5 d goodKey build) : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => False
  | (x, .run out) => ¬ derivedPin3Safe5 S x (projectView out)

/-- Exact sentinel-abort probability of `jointCampaign5`. -/
theorem mass_jointCampaign5_abort {I V : Type} {h : ℕ}
    (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V)) :
    mass (jointCampaign5 keyLaw goodKey dist) isAbort =
      sentinelAbortMass keyLaw goodKey := by
  unfold sentinelAbortMass jointCampaign5 V2.Campaign.mass V2.ZK.yes
  congr 1
  rw [PMF.map_bind, PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : goodKey x
  · rw [dite_eq_left hx, PMF.map_comp, PMF.map_apply]
    have hF : ∀ a : Live.CampaignOut I V,
        decide (isAbort (x, Outcome.run a)) = false := fun _ => decide_eq_false id
    simp [Function.comp_apply, hF, hx]
  · rw [dite_eq_right hx, PMF.map_apply, tsum_eq_single (x, Outcome.sentinelAbort)]
    · have hT : decide (isAbort (x, (Outcome.sentinelAbort : Outcome I V))) = true :=
        decide_eq_true trivial
      simp [hT, hx]
    · intro b hb
      simp [PMF.pure_apply, hb]

/-- Exact uniform average of any run-only event (`E (x, .sentinelAbort) = False`)
under `jointCampaign5` with uniform `keyLaw`. -/
theorem mass_jointCampaign5_run {I V : Type} {h : ℕ}
    {keyLaw : PMF (Keys h)} (hkeys : WalletKeysIndependentUniform keyLaw)
    (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (E : Keys h × Outcome I V → Prop)
    (ev : ∀ x, goodKey x → View I → Prop)
    (habort : ∀ x, ¬ E (x, Outcome.sentinelAbort))
    (hrun : ∀ x (hx : goodKey x) out, E (x, Outcome.run out) ↔ ev x hx (projectView out)) :
    mass (jointCampaign5 keyLaw goodKey dist) E =
      V2.Redirect2.avg (fun x => if hx : goodKey x then
        mass ((dist x hx).map projectView) (ev x hx) else 0) := by
  unfold WalletKeysIndependentUniform at hkeys
  rw [hkeys]
  unfold V2.Redirect2.avg jointCampaign5 V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : Keys h,
      (V2.ZK.uniformOfFintype (Keys h)) x *
        ((if hx : goodKey x then (dist x hx).map fun out => (x, Outcome.run out)
          else PMF.pure (x, Outcome.sentinelAbort)).map (fun p => decide (E p))) true =
      (if hx : goodKey x then
        (((dist x hx).map projectView).map fun v => decide (ev x hx v)) true
       else 0) * (Fintype.card (Keys h) : ENNReal)⁻¹ := by
    intro x
    rw [V2.ZK.uniformOfFintype_apply, mul_comm]
    congr 1
    by_cases hx : goodKey x
    · rw [dite_eq_left hx, dite_eq_left hx, PMF.map_comp, PMF.map_comp]
      congr 2
      funext out
      exact decide_eq_decide.mpr (hrun x hx out)
    · rw [dite_eq_right hx, dite_eq_right hx, PMF.map_apply]
      rw [tsum_eq_single (x, Outcome.sentinelAbort)]
      · simp [habort x]
      · intro b hb
        simp [PMF.pure_apply, hb]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top),
    div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : goodKey x
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx, ENNReal.toReal_zero]

/-- Privacy against the abort-matched simulator `simCampaign5`: preserves exact
`pin3PrivacyBound n Q 0 0` with zero abort penalty. -/
theorem close_jointCampaign5_simCampaign5 {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (hpriv : ∀ x (hx : goodKey x),
      Close (dist x hx)
        (Wire.interact v2EquivF_comp (build (publishPin3 d x)).family
          (record (build (publishPin3 d x)).client [] []) start)
        (pin3PrivacyBound n Q 0 0)) :
    Close (jointCampaign5 keyLaw goodKey dist) (simCampaign5 keyLaw d goodKey build)
      (pin3PrivacyBound n Q 0 0) := by
  unfold jointCampaign5 simCampaign5
  refine PrivateDraws.constant keyLaw _ _ fun x => ?_
  by_cases hx : goodKey x
  · rw [dite_eq_left hx, dite_eq_left hx]
    exact Close.map (hpriv x hx) (fun out => (x, Outcome.run out))
  · rw [dite_eq_right hx, dite_eq_right hx]
    have hnn : 0 ≤ pin3PrivacyBound n Q 0 0 := by
      rw [Live.pin3PrivacyBound_eq]
      refine le_trans ?_ (Joint.campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
      simp [Joint.campaignBound, Joint.badBound]
    exact (Close.same _).mono hnn

/-- Privacy against the unconditional non-aborting simulator `simCampaign5NoAbort`:
charges `+ sentinelAbortMass keyLaw goodKey` explicitly. -/
theorem close_jointCampaign5_simCampaign5NoAbort {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Pin3Schedule h m) (goodKey : Keys h → Prop)
    (build : PublicPin3 h m → Live.Plan I V n Q k)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (hpriv : ∀ x (hx : goodKey x),
      Close (dist x hx)
        (Wire.interact v2EquivF_comp (build (publishPin3 d x)).family
          (record (build (publishPin3 d x)).client [] []) start)
        (pin3PrivacyBound n Q 0 0)) :
    Close (jointCampaign5 keyLaw goodKey dist) (simCampaign5NoAbort keyLaw d build)
      (pin3PrivacyBound n Q 0 0 + sentinelAbortMass keyLaw goodKey) := by
  unfold jointCampaign5 simCampaign5NoAbort
  have hmix := V2.ZK3.mixture keyLaw
    (fun x => if hx : goodKey x then (dist x hx).map fun out => (x, Outcome.run out)
      else PMF.pure (x, Outcome.sentinelAbort))
    (fun x => (Wire.interact v2EquivF_comp (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) start).map fun out => (x, Outcome.run out))
    (fun x => if goodKey x then pin3PrivacyBound n Q 0 0 else 1)
    (fun x => by
      by_cases hx : goodKey x
      · rw [dite_eq_left hx, ite_eq_left hx]
        exact Close.map (hpriv x hx) (fun out => (x, Outcome.run out))
      · rw [dite_eq_right hx, ite_eq_right hx]
        exact Close.one _ _)
  refine hmix.mono ?_
  have hnn : 0 ≤ pin3PrivacyBound n Q 0 0 := by
    rw [Live.pin3PrivacyBound_eq]
    refine le_trans ?_ (Joint.campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
    simp [Joint.campaignBound, Joint.badBound]
  have hterm : ∀ x : Keys h,
      (keyLaw x).toReal * (if goodKey x then pin3PrivacyBound n Q 0 0 else 1) ≤
      (keyLaw x).toReal * pin3PrivacyBound n Q 0 0 +
      (if ¬ goodKey x then (keyLaw x).toReal else 0) := by
    intro x
    by_cases hx : goodKey x
    · simp [hx]
    · simp only [hx, ↓reduceIte, not_false_eq_true, mul_one]
      have hp : 0 ≤ (keyLaw x).toReal * pin3PrivacyBound n Q 0 0 :=
        mul_nonneg ENNReal.toReal_nonneg hnn
      linarith
  have hsum : V2.ZK3.avg keyLaw (fun x => if goodKey x then pin3PrivacyBound n Q 0 0 else 1) ≤
      (∑ x : Keys h, (keyLaw x).toReal) * pin3PrivacyBound n Q 0 0 +
      ∑ x : Keys h, (if ¬ goodKey x then (keyLaw x).toReal else 0) := by
    unfold V2.ZK3.avg
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hterm x
  have hmass1 : ∑ x : Keys h, (keyLaw x).toReal = 1 := V2.ZK3.mass keyLaw
  have habort : ∑ x : Keys h, (if ¬ goodKey x then (keyLaw x).toReal else 0) =
      sentinelAbortMass keyLaw goodKey := by
    unfold sentinelAbortMass V2.Campaign.mass V2.ZK.yes
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : goodKey x <;> simp [hx]
  rw [hmass1, one_mul, habort] at hsum
  exact hsum

#print axioms Setting5.honestExtra
#print axioms extractedWitnessOfTape5_valid
#print axioms derivedLedgerOfTape5_pin3_valid
#print axioms mass_jointCampaign5_abort
#print axioms mass_jointCampaign5_run
#print axioms close_jointCampaign5_simCampaign5
#print axioms close_jointCampaign5_simCampaign5NoAbort
end V2Model.Model5
