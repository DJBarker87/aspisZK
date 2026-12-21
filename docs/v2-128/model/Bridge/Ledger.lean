import model.Bridge.Entry
import model.Hypotheses

noncomputable section
namespace V2Model.Bridge

open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Campaign.Seeded V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ProverRefine2 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem extractedWitnessOfTape_valid {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (extra : ∀ x j, Pin3TraceExtra ((build (publish d x)).family j).data.toStatement (w x j).2.1.val)
    (x : Keys h) (sw : Tape n Q) (i : Fin k)
    (hok : V2.Campaign.Pin3.batchOK (build (publish d x)).family (build (publish d x)).client k sw)
    (hacc : V2.Campaign.Pin3.accepts Q (seen (build (publish d x)).family (build (publish d x)).client sw).1
      ((build (publish d x)).submit
        (seen (build (publish d x)).family (build (publish d x)).client sw) i)) :
    ∃ y, extractedWitnessOfTape d build w x sw i = some y ∧
      Pin3AirRelation ((build (publish d x)).submit
        (seen (build (publish d x)).family (build (publish d x)).client sw) i).pay.toStatement
        v2Geometry y := by
  let b := build (publish d x)
  let v := seen b.family b.client sw
  let a := b.submit v i
  unfold extractedWitnessOfTape
  dsimp only
  by_cases hfr : fresh b.family v a
  · rw [ite_eq_left hfr]
    have hbatch := hok 1 (by have := i.isLt; omega) (fun _ => a) (fun _ => ⟨hfr, hacc⟩)
    obtain ⟨_, y, hgot, hval, _⟩ := hbatch.1 0
    have heq : (runBatch (sim b.family b.client sw).tr_pure_final (b.submit v)).val i = some y := by
      rw [runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at hgot ⊢
      exact hgot
    exact ⟨y, heq, hval⟩
  · rw [ite_eq_right hfr]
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
    refine ⟨(w x j).2.1.val, ?_, ?_⟩
    · change (match v.2.find? pred with | some j => some (w x j).2.1.val | none => none) = _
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
      refine ⟨?_, V2.Campaign.Pin3.transport (s := a.pay.toStatement)
        (t := (b.family j).data.toStatement) tr (extra x j)⟩
      rw [her]
      have hval : Valid (Payment.relation (b.family j).data.toStatement (w x j).1) (w x j).2.1.val :=
        (w x j).2.1.property
      exact (congrArg (fun D => Valid (Payment.relation (b.family j).data.toStatement D) (w x j).2.1.val)
        (geom x j)).mp hval

structure Setting {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m)
    (build : Public h m → Plan I V n Q k) where
  /-- We allow any redirect predicate which preserves the nullifier. -/
  redirectTarget : Keys h → I → Offer → Prop
  redirectTarget_same_nullifier :
    ∀ x j a, redirectTarget x j a →
      a.pay.nullifier = ((build (publish schedule x)).family j).data.nullifier
  /-- Honest witnesses for all `I`-indexed payments on `v2Geometry`, linked to `schedule`. -/
  honestData : ∀ x, HonestData (build (publish schedule x)).family
  honestGeom : ∀ x j, (honestData x j).1 = v2Geometry
  /-- Honest payments use the PIN-3 witness format. Only the replay case uses this field. -/
  honestExtra : ∀ x j, Pin3TraceExtra ((build (publish schedule x)).family j).data.toStatement
    (honestData x j).2.1.val
  honestLink : ∀ x j, ∃ l, opening (honestData x j).2.1.val = input schedule x l
  /-- Pool `AS2D` v2 deposits settled in the campaign (valid positions `< 8 × 2^20`, derived
  deposit salts, non-empty sentinels, distinct positions). -/
  poolDeposits : Keys h → View I → List DepositNote
  poolDepositsValid : ∀ x v, PoolDepositsValid v2FaerieSaltSpec (poolDeposits x v)
  /-- Optional prior settled PIN-3 spends (empty for a fresh pool; concretely proved in `NonVacuity`). -/
  priorSpends : Keys h → View I → List SpendEntry
  priorSpendsValid : ∀ x v, PriorSpendsValid v2FaerieSaltSpec (priorSpends x v)
  /-- Indices of campaign submissions accepted by the pool's `ASQ2` handler (each passes
  verification and carries a pairwise distinct nullifier disjoint from `priorSpends`,
  enforced by the pool's B1 nullifier marker account). -/
  acceptedSpends : Keys h → View I → List (Fin k)
  acceptedSpendsValid : ∀ x v, ∀ i ∈ acceptedSpends x v,
    V2.Campaign.Pin3.accepts Q v.1 ((build (publish schedule x)).submit v i)
  acceptedSpendsDistinctNf : ∀ x v, ∀ a b
    (ha : a < (acceptedSpends x v).length) (hb : b < (acceptedSpends x v).length),
    a ≠ b →
    ((build (publish schedule x)).submit v ((acceptedSpends x v)[a]'ha)).pay.nullifier ≠
      ((build (publish schedule x)).submit v ((acceptedSpends x v)[b]'hb)).pay.nullifier
  acceptedSpendsDisjointPrior : ∀ x v, ∀ e ∈ priorSpends x v, ∀ i ∈ acceptedSpends x v,
    e.pub.nullifier ≠ ((build (publish schedule x)).submit v i).pay.nullifier
  /-- Attacker's optional duplicate-note claim (depends only on public view `v`). -/
  dupClaim : View I → DupClaim

/-- Campaign spend entries **derived** directly from `priorSpends` and the extracted witnesses
of `acceptedSpends` on simulator tape `sw` (via `runBatch` / honest replay and `extractEntry`). -/
def derivedSpendsOfTape {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build)
    (x : Keys h) (sw : Tape n Q) : List SpendEntry :=
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  S.priorSpends x v ++
  (S.acceptedSpends x v).filterMap fun i =>
    match extractedWitnessOfTape schedule build S.honestData x sw i with
    | some y => some (extractEntry (b.submit v i) y)
    | none => none

/-- Campaign ledger **derived** directly from pool deposits, prior proved spends, and the
extracted witnesses of all accepted campaign spends on tape `sw`. -/
def derivedLedgerOfTape {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build)
    (x : Keys h) (sw : Tape n Q) : CampaignLedger :=
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  ⟨S.poolDeposits x v, derivedSpendsOfTape S x sw⟩

private theorem filterMap_of_all_some {α β : Type*} (xs : List α) (f : α → Option β)
    (g : α → β) (hall : ∀ a ∈ xs, f a = some (g a)) :
    xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, hall a List.mem_cons_self]
    exact congrArg (g a :: ·) (ih fun b hb => hall b (List.mem_cons_of_mem a hb))


/-- The same extracted trace determines the public payment, the opening
and both output salts. This applies to every accepted index, including
submissions which the pool has yet to settle. -/
theorem extracted_pin3_valid {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build) (x : Keys h) (sw : Tape n Q) (i : Fin k)
    (hok : V2.Campaign.Pin3.batchOK (build (publish schedule x)).family
      (build (publish schedule x)).client k sw)
    (acc : let b := build (publish schedule x)
           let v := seen b.family b.client sw
           V2.Campaign.Pin3.accepts Q v.1 (b.submit v i)) :
    let b := build (publish schedule x)
    let a := b.submit (seen b.family b.client sw) i
    ∃ y, extractedWitnessOfTape schedule build S.honestData x sw i = some y ∧
      Pin3AirRelation a.pay.toStatement v2Geometry y ∧
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        (extractEntry a y).pub (extractEntry a y).wit := by
  let b := build (publish schedule x)
  let a := b.submit (seen b.family b.client sw) i
  obtain ⟨y,hy,air⟩ := extractedWitnessOfTape_valid schedule build S.honestData S.honestGeom
    S.honestExtra x sw i hok acc
  exact ⟨y,hy,air,(entry_valid (a := a) acc.1.1 air).1⟩

/-- All new entries come from byte extraction or an honest replay. -/
theorem derivedLedgerOfTape_pin3_valid {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build)
    (x : Keys h) (sw : Tape n Q)
    (hok : V2.Campaign.Pin3.batchOK (build (publish schedule x)).family (build (publish schedule x)).client k sw) :
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (derivedLedgerOfTape S x sw) := by
  let b := build (publish schedule x)
  let v := seen b.family b.client sw
  have hall : ∀ i ∈ S.acceptedSpends x v,
      ∃ y, extractedWitnessOfTape schedule build S.honestData x sw i = some y := fun i hi => by
    obtain ⟨y, hy, _⟩ := extractedWitnessOfTape_valid schedule build S.honestData S.honestGeom S.honestExtra
      x sw i hok (S.acceptedSpendsValid x v i hi)
    exact ⟨y, hy⟩
  let g : Fin k → SpendEntry := fun i =>
    match extractedWitnessOfTape schedule build S.honestData x sw i with
    | some y => extractEntry (b.submit v i) y
    | none =>
      -- unreachable for `i ∈ S.acceptedSpends x v`
      extractEntry (b.submit v i) (fun _ _ => 0)
  have hmap :
      ((S.acceptedSpends x v).filterMap fun i =>
        match extractedWitnessOfTape schedule build S.honestData x sw i with
        | some y => some (extractEntry (b.submit v i) y)
        | none => none) = (S.acceptedSpends x v).map g := by
    apply filterMap_of_all_some
    intro i hi
    obtain ⟨y, hy⟩ := hall i hi
    simp [g, hy]
  have hgValid : ∀ i ∈ S.acceptedSpends x v,
      ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (g i).pub (g i).wit := by
    intro i hi
    obtain ⟨y,hy,_,hpin3⟩ := extracted_pin3_valid S x sw i hok (S.acceptedSpendsValid x v i hi)
    simpa [g, hy] using hpin3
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
    change ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
      ((S.priorSpends x v ++ _)[idx]'hidx).pub ((S.priorSpends x v ++ _)[idx]'hidx).wit
    have hspEq : derivedSpendsOfTape S x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape; dsimp only; rw [hmap]
    by_cases hlt : idx < (S.priorSpends x v).length
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by
        rwa [← hspEq]
      have hget : (derivedSpendsOfTape S x sw)[idx]'hidx = (S.priorSpends x v)[idx]'hlt := by
        have h1 : (derivedSpendsOfTape S x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by simp [hspEq]
        rw [h1, List.getElem_append_left hlt]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        ((derivedSpendsOfTape S x sw)[idx]'hidx).pub ((derivedSpendsOfTape S x sw)[idx]'hidx).wit
      rw [hget]
      exact (S.priorSpendsValid x v).valid idx hlt
    · have hidx' : idx < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by
        rwa [← hspEq]
      have hge : (S.priorSpends x v).length ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hidx'; omega
      have hget : (derivedSpendsOfTape S x sw)[idx]'hidx =
          g ((S.acceptedSpends x v)[idx - (S.priorSpends x v).length]'hsub) := by
        have : (derivedSpendsOfTape S x sw)[idx]'hidx =
            (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[idx]'hidx' := by
          simp [hspEq]
        rw [this, List.getElem_append_right hge, List.getElem_map]
      change ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)
        ((derivedSpendsOfTape S x sw)[idx]'hidx).pub ((derivedSpendsOfTape S x sw)[idx]'hidx).wit
      rw [hget]
      exact hgValid _ (List.getElem_mem hsub)
  · intro i₁ i₂ hi₁ hi₂ hne
    have hspEq : derivedSpendsOfTape S x sw = S.priorSpends x v ++ (S.acceptedSpends x v).map g := by
      unfold derivedSpendsOfTape; dsimp only; rw [hmap]
    have hi₁' : i₁ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    have hi₂' : i₂ < (S.priorSpends x v ++ (S.acceptedSpends x v).map g).length := by rwa [← hspEq]
    change ((derivedSpendsOfTape S x sw)[i₁]'hi₁).pub.nullifier ≠
      ((derivedSpendsOfTape S x sw)[i₂]'hi₂).pub.nullifier
    have heq1 : (derivedSpendsOfTape S x sw)[i₁]'hi₁ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₁]'hi₁' := by simp [hspEq]
    have heq2 : (derivedSpendsOfTape S x sw)[i₂]'hi₂ =
        (S.priorSpends x v ++ (S.acceptedSpends x v).map g)[i₂]'hi₂' := by simp [hspEq]
    rw [heq1, heq2]
    by_cases h1 : i₁ < (S.priorSpends x v).length <;> by_cases h2 : i₂ < (S.priorSpends x v).length
    · rw [List.getElem_append_left h1, List.getElem_append_left h2]
      exact (S.priorSpendsValid x v).distinctNf i₁ i₂ h1 h2 hne
    · have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hge2, List.getElem_map]
      rw [hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h1) _ (List.getElem_mem hsub2)
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      rw [List.getElem_append_right hge1, List.getElem_map, List.getElem_append_left h2]
      rw [hgNf _ (List.getElem_mem hsub1)]
      exact Ne.symm (S.acceptedSpendsDisjointPrior x v _ (List.getElem_mem h2) _ (List.getElem_mem hsub1))
    · have hge1 : (S.priorSpends x v).length ≤ i₁ := Nat.le_of_not_lt h1
      have hge2 : (S.priorSpends x v).length ≤ i₂ := Nat.le_of_not_lt h2
      have hsub1 : i₁ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₁'; omega
      have hsub2 : i₂ - (S.priorSpends x v).length < (S.acceptedSpends x v).length := by
        simp only [List.length_append, List.length_map] at hi₂'; omega
      rw [List.getElem_append_right hge1, List.getElem_map,
          List.getElem_append_right hge2, List.getElem_map]
      rw [hgNf _ (List.getElem_mem hsub1), hgNf _ (List.getElem_mem hsub2)]
      exact S.acceptedSpendsDistinctNf x v _ _ hsub1 hsub2 (by omega)

#print axioms extractedWitnessOfTape_valid
#print axioms extracted_pin3_valid
#print axioms derivedLedgerOfTape_pin3_valid
end V2Model.Bridge
