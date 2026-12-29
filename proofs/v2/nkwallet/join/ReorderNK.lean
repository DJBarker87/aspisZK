import nkwallet.join.OnlineNK
import B12Reorder

/-!
# Split-Key Lazy Campaign and Expansion Reordering (`ReorderNK`)

Ports the `logOf` / `resultOf` / `visit` / `seeded` / `compileWith` / `executeWith` /
`fixedWith` / `idealWith` layer of `B12LazyCampaign.lean` and `B12Reorder.lean` onto
`OnlineNK` (`verdict12 := GuardSZ.check12NK`, `fillNK`, `finish12`, `issueNK`, `compileNK`),
reusing `MultiRho3.reordered`, `MultiRho3.permSeed`, `MultiRho3.traceOrder`, and
`MultiRho3.through` verbatim.
-/

noncomputable section
namespace V2.NKWallet.Join.ReorderNK

open PMF
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Hybrid.Lazy.Forest V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.NK.R3.Stop12
open V2.MultiRho3
open V2.NKWallet.Join.OnlineNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

section Core
variable (e : Fin orderF ≃ Sound.F) (H : MultiRho3.Hash) (c : Request)

def logOfNK (x : Coins) : Log :=
  fillNK e c x H (8 * widthAttempt) order.symm (fun _ => none)

def stoppedNK (x : Coins) (i : Fin 8) : Prop :=
  StopsAtNK e x (logOfNK e H c x) i

def resultOfNK (x : Coins) : Outcome :=
  finish12 e x (logOfNK e H c x)

theorem stopTestNK (bundle : Coins) (i : Fin 8) :
    stoppedNK e H c (through bundle i) i ↔ stoppedNK e H c bundle i := by
  have move (x y : Coins) (ha : Stopping3.CoinsAgreeUpto x y i.val)
      (hx : stoppedNK e H c x i) : stoppedNK e H c y i := by
    have hl : logOfNK e H c x = logOfNK e H c y :=
      (fill_and_finish_indep_after_stopNK e c x y H i ha hx).1
    unfold stoppedNK StopsAtNK at hx ⊢
    rw [← hl]
    constructor
    · intro j hj
      rw [← (ha.1 j (le_of_lt hj)).2]
      exact hx.1 j hj
    rw [← (ha.1 i le_rfl).2]
    exact hx.2
  exact ⟨move _ _ (agreePrefix bundle i).1, move _ _ (agreePrefix bundle i).2⟩

def visitNK (bundle : Coins) : (fuel : ℕ) → fuel ≤ 7 → Outcome
  | 0, _ => resultOfNK e H c bundle
  | j + 1, h =>
    let i : Fin 8 := ⟨7 - (j + 1), by omega⟩
    let x := through bundle i
    if stoppedNK e H c x i then resultOfNK e H c x else visitNK bundle j (by omega)

theorem visitEqNK (bundle : Coins) (fuel : ℕ) (hf : fuel ≤ 7) :
    visitNK e H c bundle fuel hf = resultOfNK e H c bundle := by
  induction fuel with
  | zero => rfl
  | succ j ih =>
    rw [visitNK]
    split
    · rename_i hs
      exact (fill_and_finish_indep_after_stopNK e c _ _ H _ (agreePrefix bundle _).1 hs).2.1
    · exact ih _

theorem fixedDriveNK {V : Type} {n r : ℕ} (w : Coins) (k : Log → Game V n r)
    (m : ℕ) (p : Fin m → Event) (l : Log) :
    MultiRho3.fixed H (driveNK e c w k m p l) = MultiRho3.fixed H (k (fillNK e c w H m p l)) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [driveNK, MultiRho3.fixed, fillNK]
    exact ih _ _

theorem dryDriveNK {V : Type} {n r : ℕ} (w : Coins) (k : Log → Game V n r)
    (m : ℕ) (p : Fin m → Event) (l : Log) :
    Secret.ideal (driveNK e c w k m p l) H =
      Secret.ideal (k (fillNK e c w H m p l)) H := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [driveNK, Secret.ideal, fillNK]
    exact ih _ _

end Core

section Reorder
variable (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F) (H : MultiRho3.Hash)
  {V : Type} {n r : ℕ}

def compileWithNK : {n r : ℕ} → Calls V n r → Game V n (Online.charge n r)
  | _, _, .done v => .done v
  | n, r + 1, .ask b t => by
    rw [show Online.charge n (r + 1) = Online.charge n r + 1 by unfold Online.charge; omega]
    exact .ask b fun z => compileWithNK (t z)
  | _, _, .pay c t => by
    rw [single]
    exact .ask (List.ofFn c.publicInput.bytes) fun u =>
      .pay (reordered π e c.publicInput u) (freshCoins e)
        (by rw [reorderedLaw]; exact (Close.same _).mono (by rw [Seeded.Strict.floorValue]; positivity))
        fun a => issueNK e a c fun y => compileWithNK (t y)

def executeWithNK : {n r : ℕ} → Calls V n r → (Fin n → Digest) → PMF V
  | _, _, .done v, _ => v
  | _, _, .ask k t, x => executeWithNK (t (H k)) x
  | _, _, .pay b t, x =>
    let a := permSeed π e b.publicInput (H (List.ofFn b.publicInput.bytes)) H (x 0)
    executeWithNK (t (visitNK e H b a 7 le_rfl)) (Fin.tail x)

theorem fixedWithNK (t : Calls V n r) :
    MultiRho3.fixed H (compileWithNK π e t) =
      (uniformOfFintype (Fin n → Digest)).bind (executeWithNK π e H t) := by
  induction t with
  | done v => simp only [compileWithNK, MultiRho3.fixed, executeWithNK, bind_const]
  | @ask n r b t ih =>
    rw [compileWithNK]
    refine (castFixed H (show Online.charge n (r + 1) = Online.charge n r + 1 by unfold Online.charge; omega) _).trans ?_
    rw [MultiRho3.fixed, ih]
    rfl
  | @pay n r b t ih =>
    rw [compileWithNK]
    refine (castFixed H (single n r) _).trans ?_
    rw [MultiRho3.fixed, MultiRho3.fixed, Deferred.replace rootSlot,
      Hybrid.Lazy.split (Fin.consEquiv (fun _ : Fin (n + 1) => Digest)).symm]
    apply congrArg (PMF.bind _)
    funext z
    simp only [Equiv.symm_symm, Fin.consEquiv, Equiv.coe_fn_mk, executeWithNK, Fin.cons_zero,
      Fin.tail_cons, permSeedOnly, issueNK, fixedDriveNK, visitEqNK, Function.update_self, bind_const]
    exact ih _

theorem idealWithNK (t : Calls V n r) :
    Secret.ideal (compileWithNK π e t) H = Secret.ideal (compileNK e t) H := by
  induction t with
  | done => rfl
  | @ask n r b t ih =>
    rw [compileWithNK, compileNK]
    refine (castIdeal (show Online.charge n (r + 1) = Online.charge n r + 1 by unfold Online.charge; omega) _ H).trans
      (Eq.trans ?_ (castIdeal (show Online.charge n (r + 1) = Online.charge n r + 1 by unfold Online.charge; omega) _ H).symm)
    rw [stepAsk, stepAsk]
    exact ih _
  | @pay n r b t ih =>
    rw [compileWithNK, compileNK]
    refine (castIdeal (single n r) _ H).trans (Eq.trans ?_ (castIdeal (single n r) _ H).symm)
    rw [stepAsk, stepAsk, Secret.payIdeal, Secret.payIdeal]
    let K (a : Coins) := Secret.ideal (compileNK e (t (resultOfNK e H b a))) H
    have eq := congrArg (fun p : PMF Coins => p.bind K)
      ((reorderedLaw π e b.publicInput (H (List.ofFn b.publicInput.bytes))).trans
        (drawLaw e b.publicInput (H (List.ofFn b.publicInput.bytes))).symm)
    simp only [PMF.bind_map] at eq
    have driveLaw (a : Coins) (k : Outcome → Game V n (Online.charge n r)) :
        Secret.ideal (issueNK e a b k) H = Secret.ideal (k (resultOfNK e H b a)) H := by
      rw [issueNK, dryDriveNK, resultOfNK, logOfNK]
    simp only [experiment, driveLaw, ih]
    exact eq

theorem reorderDistanceNK {A : Type} [Fintype A] (μ : PMF A) (t : A → Calls V n r)
    (U : A → Finset Bytes)
    (hdom : ∀ x, Wire.scope (compileWithNK π e (t x)) ⊆ U x)
    (q k p : ℕ) (budget : r ≤ q + 1369 * k + 2 ^ 28 * p) :
    Close
      (μ.bind fun x =>
        (uniformOfFintype (Deferred.Table (U x))).bind fun u =>
          (uniformOfFintype (Fin n → Digest)).bind fun z =>
            executeWithNK π e (Deferred.oracle (U x) start u) (t x) z)
      (μ.bind fun x =>
        (uniformOfFintype (Deferred.Table (U x))).bind fun u =>
          Secret.ideal (compileNK e (t x)) (Deferred.oracle (U x) start u))
      (n * Secret.cost internal 200 (Strict.limit n q k p) radix) := by
  have hreal (x : A) :
      ((uniformOfFintype (Deferred.Table (U x))).bind fun u =>
        (uniformOfFintype (Fin n → Digest)).bind fun z =>
          executeWithNK π e (Deferred.oracle (U x) start u) (t x) z) =
      ((uniformOfFintype (Deferred.Table (U x))).bind fun u =>
        Secret.real [] (compileWithNK π e (t x)) (emptyHistory (Deferred.oracle (U x) start u))) := by
    have eq := shared (U x) (compileWithNK π e (t x)) (hdom x) (a := 0) Fin.elim0 start
      (by intro key; simp [start, Seen])
    simpa only [fixedWithNK, emptyHistory] using eq
  have hideal (x : A) :
      ((uniformOfFintype (Deferred.Table (U x))).bind fun u =>
        Secret.ideal (compileWithNK π e (t x)) (Deferred.oracle (U x) start u)) =
      ((uniformOfFintype (Deferred.Table (U x))).bind fun u =>
        Secret.ideal (compileNK e (t x)) (Deferred.oracle (U x) start u)) := by
    apply congrArg (PMF.bind _)
    funext u
    exact idealWithNK π e (Deferred.oracle (U x) start u) (t x)
  simp_rw [hreal, ← hideal]
  apply Secret.mix
  intro x
  apply Secret.mix
  intro u
  have size : 0 + Online.charge n r + (n - 1) * internal ≤ Strict.limit n q k p := by
    unfold Strict.limit Online.charge
    rw [count.1]
    unfold internal
    omega
  have z := Secret.erase [] (compileWithNK π e (t x))
    (emptyHistory (Deferred.oracle (U x) start u)) _ size
  rw [countGroups] at z
  exact z

end Reorder

#print axioms stopTestNK
#print axioms visitEqNK
#print axioms fixedWithNK
#print axioms idealWithNK
#print axioms reorderDistanceNK
end V2.NKWallet.Join.ReorderNK
