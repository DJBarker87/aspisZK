import nkwallet.join.ReorderNK
import B12P12Join
import B12P14Clock
import nkwallet.mask.B12P14InjectNK

/-!
# Split-Key Deferred Replay, Payment Execution, and Clock Activity (`ReplayJoinNK`)

Ports the `verdict`-dependent layer of `B12P12Replay.lean`, `B12P12Join.lean`, and
`B12P14Clock.lean` onto `OnlineNK` (`verdict12 := GuardSZ.check12NK`, `neededNK`, `nextNK`,
`fillNK`, `finish12`, `issueNK`, `compileNK`), and proves `integratedNK_eq_bind` equating
`integratedNK` to `(uniformOfFintype (CoinsForNK n r)).bind (execRealNK ...)`.
-/

noncomputable section
namespace V2.NKWallet.Join.ReplayJoinNK

open PMF
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Mask.InjectNK
open V2.NKWallet.Join.OnlineNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-! ## 1. Deferred slot replay (`replaySlotsNK`, `wholeAtNK`, `wholeNK`, `deferredIssueNK`) -/

section Replay
variable {V : Type} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)

def replaySlotsNK : (m : ℕ) → (Fin m → Event) → Log → Store → Words m → Log × Store
  | 0, _, l, h, _ => (l, h)
  | m + 1, p, l, h, y =>
    let u := nextNK e c w l (p 0)
    let k := askKey c u
    replaySlotsNK m (Fin.tail p) (record l (p 0) u (response R h k (y 0)))
      (if u.isSome then save R h k (y 0) else h) (Fin.tail y)

attribute [local irreducible] nextNK

theorem deferNK (k : Log → (Bytes → Digest) → PMF V)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) :
    ((uniformOfFintype (Table R)).bind fun t =>
      k (fillNK e c w (Deferred.oracle R h t) m p l) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words m)).bind fun y =>
      let z := replaySlotsNK R e c w m p l h y
      (uniformOfFintype (Table R)).bind fun t => k z.1 (Deferred.oracle R z.2 t) := by
  induction m generalizing l h with
  | zero => simp only [fillNK, replaySlotsNK, bind_const]
  | succ m ih =>
    let u := nextNK e c w l (p 0)
    simp only [fillNK]
    have advance (v : Option Bytes) :
        ((uniformOfFintype (Table R)).bind fun t =>
          k (fillNK e c w (Deferred.oracle R h t) m (Fin.tail p)
            (record l (p 0) v (Deferred.oracle R h t (askKey c v)))) (Deferred.oracle R h t)) =
        (uniformOfFintype Digest).bind fun z =>
          (uniformOfFintype (Table R)).bind fun t =>
            let f := Deferred.oracle R (if v.isSome then save R h (askKey c v) z else h) t
            k (fillNK e c w f m (Fin.tail p)
              (record l (p 0) v (response R h (askKey c v) z))) f := by
      cases v with
      | none => simp only [record, Option.map_none, Option.isSome_none, Bool.false_eq_true,
          ite_false, bind_const]
      | some key =>
        exact Deferred.read R h (askKey c (some key))
          (fun z f => k (fillNK e c w f m (Fin.tail p) (record l (p 0) (some key) z)) f)
    refine (advance u).trans ?_
    rw [split (Fin.consEquiv (fun _ : Fin (m + 1) => Digest)).symm]
    apply congrArg (PMF.bind _)
    funext z
    simp only [Equiv.symm_symm, Fin.consEquiv, Equiv.coe_fn_mk, replaySlotsNK,
      Fin.cons_zero, Fin.tail_cons]
    exact ih _ _ _

variable {n r : ℕ}
theorem dryDriveNK_pointwise (k : Log → Game V n r) (m : ℕ) (p : Fin m → Event)
    (l : Log) (x : Fin n → AllWords) (f : Bytes → Digest) :
    Secret.dry (driveNK e c w k m p l) x f =
      Secret.dry (k (fillNK e c w f m p l)) x f := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [driveNK, Secret.dry, fillNK]
    exact ih _ _

attribute [local irreducible] driveNK fillNK replaySlotsNK

def wholeAtNK (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) : Outcome × Store :=
  let z := replaySlotsNK R e c w m p l h y
  (finish12 e w z.1, z.2)

theorem deferredDriveNK (k : Outcome → Game V n r) (h : Store)
    (m : ℕ) (p : Fin m → Event) (l : Log) :
    ((uniformOfFintype (Table R)).bind fun t =>
      Secret.ideal (driveNK e c w (fun z => k (finish12 e w z)) m p l) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words m)).bind fun y =>
      let z := wholeAtNK R e c w m p l h y
      (uniformOfFintype (Table R)).bind fun t => Secret.ideal (k z.1) (Deferred.oracle R z.2 t) := by
  simp only [Secret.ideal, dryDriveNK_pointwise]
  exact deferNK R e c w (fun z f => Secret.ideal (k (finish12 e w z)) f) m p l h

def wholeNK (h : Store) (y : Words (8 * widthAttempt)) : Outcome × Store :=
  wholeAtNK R e c w _ order.symm (fun _ => none) h y

theorem deferredIssueNK (k : Outcome → Game V n r) (h : Store) :
    ((uniformOfFintype (Table R)).bind fun t =>
      Secret.ideal (issueNK e w c k) (Deferred.oracle R h t)) =
    (uniformOfFintype (Words (8 * widthAttempt))).bind fun y =>
      let z := wholeNK R e c w h y
      (uniformOfFintype (Table R)).bind fun t => Secret.ideal (k z.1) (Deferred.oracle R z.2 t) :=
  deferredDriveNK R e c w k h _ order.symm (fun _ => none)

end Replay

/-! ## 2. Integrated ideal game and `execRealNK` on `CoinsForNK n r` -/

section Join
variable {V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)

def integratedNK (t : Calls V n r) (h : Store) : PMF V :=
  (uniformOfFintype (Table R)).bind fun a => Secret.ideal (compileNK e t) (Deferred.oracle R h a)

theorem askIdealNK (b : Bytes) (t : Digest → Calls V n r) (f : Bytes → Digest) :
    Secret.ideal (compileNK e (.ask b t)) f = Secret.ideal (compileNK e (t (f b))) f := by
  rw [compileNK]
  exact castIdeal (show Online.charge n (r + 1) = Online.charge n r + 1 by unfold Online.charge; omega)
    (.ask b fun z => compileNK e (t z)) f

theorem payIdealNK (c : Request) (t : Outcome → Calls V n r) (f : Bytes → Digest) :
    Secret.ideal (compileNK e (.pay c t)) f =
    (uniformOfFintype AllWords).bind fun x =>
      Secret.ideal (issueNK e (coinsAt e x) c (fun y => compileNK e (t y))) f := by
  rw [compileNK]
  refine (castIdeal (single n r) _ f).trans ?_
  rw [stepAsk, Secret.payIdeal]
  simp only [experiment, emit]

theorem askNK (b : Bytes) (t : Digest → Calls V n r) (h : Store) :
    integratedNK R e (.ask b t) h =
      (uniformOfFintype Digest).bind fun z =>
        integratedNK R e (t (response R h b z)) (save R h b z) := by
  simp only [integratedNK, askIdealNK]
  exact Deferred.read R h b (fun z f => Secret.ideal (compileNK e (t z)) f)

def runPaymentNK (c : Request) (h : Store) (x : AllWords) : Outcome × Store :=
  wholeNK R e c (coinsAt e x) h (x ∘ reserve)

theorem payNK (c : Request) (t : Outcome → Calls V n r) (h : Store) :
    integratedNK R e (.pay c t) h =
    (uniformOfFintype AllWords).bind fun x =>
      let a := runPaymentNK R e c h x
      integratedNK R e (t a.1) a.2 := by
  simp only [integratedNK, payIdealNK, runPaymentNK]
  rw [bind_comm]
  refine Eq.trans ?_ (allocate e c.publicInput 0 (fun w y =>
    let a := wholeNK R e c w h y
    (uniformOfFintype (Table R)).bind fun u =>
      Secret.ideal (compileNK e (t a.1)) (Deferred.oracle R a.2 u)))
  apply congrArg (PMF.bind _)
  funext x
  exact deferredIssueNK R e c (coinsAt e x) (fun y => compileNK e (t y)) h

abbrev CoinsForNK (n r : ℕ) := (Fin n → AllWords) × (Fin r → Digest)

def execRealNK : {n r : ℕ} → Calls V n r → Store → CoinsForNK n r → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask b k, h, y =>
    execRealNK (k (response R h b (y.2 0))) (save R h b (y.2 0)) (y.1, Fin.tail y.2)
  | _, _, .pay c k, h, y =>
    let res := runPaymentNK R e c h (y.1 0)
    execRealNK (k res.1) res.2 (Fin.tail y.1, y.2)

theorem integratedNK_eq_bind :
    ∀ {n r : ℕ} (t : Calls V n r) (h : Store),
      integratedNK R e t h =
        (uniformOfFintype (CoinsForNK n r)).bind (execRealNK R e t h)
  | 0, 0, .done v, h => by
    simp only [integratedNK, compileNK, Secret.ideal, Secret.dry, execRealNK, bind_const]
  | n, r + 1, .ask b k, h => by
    rw [askNK R e b k h]
    let e1 : Digest × CoinsForNK n r ≃ CoinsForNK n (r + 1) :=
      { toFun := fun p => (p.2.1, Fin.cons p.1 p.2.2)
        invFun := fun y => (y.2 0, (y.1, Fin.tail y.2))
        left_inv := fun ⟨d, a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (Fin.cons_self_tail b) }
    rw [Hybrid.Lazy.split e1.symm]
    apply congrArg (PMF.bind _)
    funext d
    rw [integratedNK_eq_bind (k (response R h b d)) (save R h b d)]
    apply congrArg (PMF.bind _)
    funext y
    simp only [e1, Equiv.symm_symm, Equiv.coe_fn_mk, execRealNK, Fin.cons_zero, Fin.tail_cons]
  | n + 1, r, .pay c k, h => by
    rw [payNK R e c k h]
    let e1 : AllWords × CoinsForNK n r ≃ CoinsForNK (n + 1) r :=
      { toFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
        invFun := fun y => (y.1 0, (Fin.tail y.1, y.2))
        left_inv := fun ⟨w, a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.cons_self_tail a) rfl }
    rw [Hybrid.Lazy.split e1.symm]
    apply congrArg (PMF.bind _)
    funext w
    rw [integratedNK_eq_bind (k (runPaymentNK R e c h w).1) (runPaymentNK R e c h w).2]
    apply congrArg (PMF.bind _)
    funext y
    simp only [e1, Equiv.symm_symm, Equiv.coe_fn_mk, execRealNK, Fin.cons_zero, Fin.tail_cons]

end Join

/-! ## 3. Clock activity predicate for `neededNK` / `verdict12` -/

section ClockNK
open TrialHash
variable (e : Fin orderF ≃ Sound.F) (w : Coins)

def activeNK (l : Log) (b : Event) : Prop :=
  neededNK e w l (attemptOf b) (step b) ∧
  (b.isRight = true → openSlot e (replies l (attemptOf b)) (step b))

theorem earlierNK (l : Log) (i : Fin 8) (m n : ℕ) (h : m ≤ n)
    (a : neededNK e w l i n) : neededNK e w l i m :=
  ⟨a.1, fun j z => a.2.1 j (z.trans h), fun z => a.2.2.1 (z.trans h),
    fun z => a.2.2.2.1 (z.trans h), fun z => a.2.2.2.2 (z.trans h)⟩

theorem stableNK (l s : Log) (b : Event) (same : ∀ j, time j < time b → l j = s j)
    (a : activeNK e w s b) : activeNK e w l b := by
  have old (i : Fin 8) (k : Fin 245)
      (h : i < attemptOf b ∨ (i = attemptOf b ∧ k.val < step b)) :
      replies l i k = replies s i k :=
    congrArg (fun v : Option (Bytes × Digest) => (v.map Prod.snd).getD 0)
      (same _ (priorRead i k b h))
  have eq : agreeTo (replies l (attemptOf b)) (replies s (attemptOf b)) (step b) :=
    fun k h => old _ k (.inr ⟨rfl, h⟩)
  have ready := enabledPast e _ _ _ _ le_rfl eq ⟨a.1.2.1, a.1.2.2.1⟩
  have late (h : 221 ≤ step b) := challengePast _ _ (fun k hk => eq k (hk.trans_le h))
  refine ⟨⟨⟨a.1.1.1, ?_⟩, ready.1, ready.2, ?_, ?_⟩, fun h => openPast e _ _ _ eq (a.2 h)⟩
  · intro j hj
    rw [verdict12, show replies l j = replies s j from funext fun k => old j k (.inl hj)]
    exact a.1.1.2 j hj
  · intro h; rw [late h]; exact a.1.2.2.2.1 h
  · intro h; rw [verdict12, late (by omega)]; exact a.1.2.2.2.2 h

end ClockNK

#print axioms deferNK
#print axioms deferredIssueNK
#print axioms askNK
#print axioms payNK
#print axioms integratedNK_eq_bind
#print axioms stableNK
end V2.NKWallet.Join.ReplayJoinNK
