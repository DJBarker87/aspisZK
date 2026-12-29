import nkwallet.join.Stop12NK
import B12P11Online
import B12LazyCoinsAndSetup

/-!
# Split-Key Online Schedule, Caching, Compilation, and Stopping Invariance (`OnlineNK`)

Ports the `verdict`-dependent slice of `B12P11{PublicReads,Cache,Paths,Online}` and
`B12LazyCoinsAndSetup` to the certified `V2-PIN-8` / `NKSPLIT` rank guard
`verdict12 := GuardSZ.check12NK` (reusing all `verdict`-independent types and helpers from
`V2.ZK3.Campaign.Seeded.Online` and `V2.Coupling.NK.R3.Stop12` verbatim).
-/

noncomputable section
namespace V2.NKWallet.Join.OnlineNK

open PMF
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Hybrid.Lazy.Forest V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask.GuardSZ
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ## 1. NK public-read schedule (`neededNK`, `nextNK`, `driveNK`, `fillNK`, `issueNK`, `compileNK`) -/

def neededNK (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (i : Fin 8) (t : ℕ) : Prop :=
  live12 e w l i ∧
    (∀ j : Fin 3, 99 + 16 * j.val ≤ t → ∃ k : Fin 16,
      reduce e (replies l i (number (.inl (j, k)))) ∉ Record.excluded) ∧
    (131 ≤ t → circles e (challenges (replies l i)).1.1 ≠ none) ∧
    (221 ≤ t → chooseSet (challenges (replies l i)).1.2 ≠ none) ∧
    (224 ≤ t → verdict12 e l i = .inr (some (challenges (replies l i))))

def nextNK (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins) (l : Log) : Event → Option Bytes
  | .inl (t, v) => if neededNK e w l t.1 (if t.2 = 2 then 200 else 0)
      then some (treeKey c w l t v) else none
  | .inr (i, j) => if neededNK e w l i j.val then transcript e c w l i j else none

def driveNK {View : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)
    (cont : Log → Game View n r) :
    (m : ℕ) → (Fin m → Event) → Log → Game View n (r + m)
  | 0, _, l => cont l
  | m + 1, p, l =>
    let u := nextNK e c w l (p 0)
    .ask (askKey c u) fun z => driveNK e c w cont m (Fin.tail p) (record l (p 0) u z)

def fillNK (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins) (f : Bytes → Digest) :
    (m : ℕ) → (Fin m → Event) → Log → Log
  | 0, _, l => l
  | m + 1, p, l =>
    let u := nextNK e c w l (p 0)
    fillNK e c w f m (Fin.tail p) (record l (p 0) u (f (askKey c u)))

attribute [local irreducible] nextNK

theorem recordedNK {a n r : ℕ} {View : Type} (h : CacheAt a)
    (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)
    (cont : Log → Game View n r) (m : ℕ) (p : Fin m → Event)
    (l : Log) (hl : Retains h l) :
    ∃ (a' : ℕ) (h' : CacheAt a'), Retains h' (fillNK e c w h.base m p l) ∧
      (∀ u z, Kept h u z → Kept h' u z) ∧
      Secret.real [] (driveNK e c w cont m p l) h =
        Secret.real [] (cont (fillNK e c w h.base m p l)) h' := by
  induction m generalizing a l with
  | zero => exact ⟨_, h, hl, fun _ _ x => x, rfl⟩
  | succ m ih =>
    let u := nextNK e c w l (p 0)
    obtain ⟨a', h', saved, old, eq⟩ := ih (add h (askKey c u)) (Fin.tail p) _
      (retainStep h c l hl (p 0) u)
    refine ⟨a', h', saved, fun b z t => old b z (laterRead _ _ _ t _), ?_⟩
    rw [driveNK, Secret.real, fillNK]
    exact eq

theorem published12 {a : ℕ} {h : CacheAt a} (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log)
    (hl : Retains h l) : Consistent h (finish12 e w l) := by
  unfold finish12
  split
  · unfold conclude
    split
    · trivial
    · constructor
      · intro j k v hj
        unfold release at hj
        split at hj
        · exact hl _ _ _ hj
        · contradiction
      · intro j hj
        exact ite_eq_right hj
  · split_ifs <;> trivial

def issueNK {View : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F) (w : Coins)
    (c : Request) (t : Outcome → Game View n r) : Game View n (r + 8 * widthAttempt) :=
  driveNK e c w (fun log => t (finish12 e w log)) _ order.symm (fun _ => none)

theorem retainedNK {a n r : ℕ} {View : Type} (h : CacheAt a)
    (e : Fin orderF ≃ Sound.F) (w : Coins) (c : Request) (t : Outcome → Game View n r) :
    ∃ (a' : ℕ) (h' : CacheAt a') (y : Outcome),
      Consistent h' y ∧ (∀ u z, Kept h u z → Kept h' u z) ∧
      Secret.real [] (issueNK e w c t) h = Secret.real [] (t y) h' := by
  obtain ⟨b, h', ok, past, eq⟩ := recordedNK h e c w (fun log => t (finish12 e w log))
    _ order.symm (fun _ => none) (by intro _ _ _ hh; contradiction)
  exact ⟨b, h', _, published12 e w _ ok, past, eq⟩

def compileNK {View : Type} (e : Fin orderF ≃ Sound.F) :
    {n r : ℕ} → Calls View n r → Game View n (Online.charge n r)
  | _, _, .done v => .done v
  | n, _, .ask k t => by
    rw [show ∀ r, Online.charge n (r + 1) = Online.charge n r + 1 by intro; unfold Online.charge; omega]
    exact .ask k fun z => compileNK e (t z)
  | _, _, .pay c t => by
    rw [single]
    exact .ask (List.ofFn c.publicInput.bytes) fun d =>
      .pay (draw e c.publicInput d) (freshCoins e)
        (by rw [drawLaw]; exact (Close.same _).mono (by rw [Strict.floorValue]; positivity))
        fun w => issueNK e w c fun y => compileNK e (t y)

def actualNK {View A : Type} {n r : ℕ} [Fintype A] (e : Fin orderF ≃ Sound.F)
    (μ : PMF A) (t : A → Calls View n r) (base : A → Bytes → Digest) : PMF View :=
  μ.bind fun x => Secret.real [] (compileNK e (t x)) (emptyHistory (base x))

def freshNK {View A : Type} {n r : ℕ} [Fintype A] (e : Fin orderF ≃ Sound.F)
    (μ : PMF A) (t : A → Calls View n r) (base : A → Bytes → Digest) : PMF View :=
  μ.bind fun x => Secret.ideal (compileNK e (t x)) (base x)

theorem manyNK {View A : Type} {n r : ℕ} [Fintype A] (e : Fin orderF ≃ Sound.F)
    (μ : PMF A) (t : A → Calls View n r) (base : A → Bytes → Digest)
    (q k p : ℕ) (budget : r ≤ q + 1369 * k + 2 ^ 28 * p) :
    Close (actualNK e μ t base) (freshNK e μ t base)
      (n * Secret.cost internal 200 (Strict.limit n q k p) radix) := by
  apply Secret.mix
  intro x
  have size : 0 + Online.charge n r + (n - 1) * internal ≤ Strict.limit n q k p := by
    unfold Strict.limit Online.charge
    rw [count.1]
    unfold internal
    omega
  have z := Secret.erase [] (compileNK e (t x)) (emptyHistory (base x)) _ size
  rw [countGroups] at z
  exact z

/-! ## 2. Exact stopping-prefix invariance for `fillNK` and `finish12` -/

open V2.Stopping3 (eventAttempt CoinsAgreeUpto LogsAgreeUpto order_symm_attempt)

def StopsAtNK (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (a : Fin 8) : Prop :=
  (∀ j : Fin 8, j < a → w.ok j = true ∧ (verdict12 e l j).isLeft) ∧
  (w.ok a = false ∨ ¬ (verdict12 e l a).isLeft)

theorem live12_false_of_gt_stop (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (a j : Fin 8)
    (hstop : StopsAtNK e w l a) (hlt : a < j) : ¬ live12 e w l j := by
  intro hlive
  have ⟨hok, hleft⟩ := hlive.2 a hlt
  rcases hstop.2 with hfalse | hnotleft
  · rw [hfalse] at hok; exact Bool.false_ne_true hok
  · exact hnotleft hleft

theorem neededNK_false_of_gt_stop (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (a j : Fin 8) (t : ℕ)
    (hstop : StopsAtNK e w l a) (hlt : a < j) : ¬ neededNK e w l j t :=
  fun h => live12_false_of_gt_stop e w l a j hstop hlt h.1

theorem nextNK_none_of_gt_stop (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins) (l : Log)
    (a : Fin 8) (hstop : StopsAtNK e w l a) (ev : Event) (hlt : a < eventAttempt ev) :
    nextNK e c w l ev = none := by
  cases ev with
  | inl tv =>
    rcases tv with ⟨⟨i, t⟩, v⟩
    change a < i at hlt
    unfold nextNK; dsimp only; rw [ite_eq_right (neededNK_false_of_gt_stop e w l a i _ hstop hlt)]
  | inr ik =>
    rcases ik with ⟨i, k⟩
    change a < i at hlt
    unfold nextNK; dsimp only; rw [ite_eq_right (neededNK_false_of_gt_stop e w l a i _ hstop hlt)]

private theorem replies_eq_of_agree (l1 l2 : Log) (k : ℕ) (h : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (hi : i.val ≤ k) : replies l1 i = replies l2 i := by
  funext j; unfold replies answer
  rw [h (.inr (i, j)) hi]

private theorem root_eq_of_agree (l1 l2 : Log) (k : ℕ) (h : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (t : Fin 3) (hi : i.val ≤ k) : root l1 i t = root l2 i t := by
  unfold root answer; rw [h (.inl ((i, t), ⟨0, by decide⟩)) hi]

private theorem verdict12_eq_of_agree (e : Fin orderF ≃ Sound.F) (l1 l2 : Log) (k : ℕ)
    (h : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) :
    verdict12 e l1 i = verdict12 e l2 i := by
  unfold verdict12; rw [replies_eq_of_agree l1 l2 k h i hi]

private theorem live12_iff_of_agree (e : Fin orderF ≃ Sound.F) (w1 w2 : Coins) (l1 l2 : Log) (k : ℕ)
    (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) :
    live12 e w1 l1 i ↔ live12 e w2 l2 i := by
  unfold live12
  have h1 := (hw.1 i hi).2
  constructor <;> intro ⟨hok, hprev⟩
  · refine ⟨h1 ▸ hok, fun j hj => ?_⟩
    have hjk : j.val ≤ k := le_trans (Nat.le_of_lt hj) hi
    have ⟨hjok, hjv⟩ := hprev j hj
    exact ⟨(hw.1 j hjk).2 ▸ hjok, verdict12_eq_of_agree e l1 l2 k hl j hjk ▸ hjv⟩
  · refine ⟨h1.symm ▸ hok, fun j hj => ?_⟩
    have hjk : j.val ≤ k := le_trans (Nat.le_of_lt hj) hi
    have ⟨hjok, hjv⟩ := hprev j hj
    exact ⟨(hw.1 j hjk).2.symm ▸ hjok, (verdict12_eq_of_agree e l1 l2 k hl j hjk).symm ▸ hjv⟩

private theorem neededNK_iff_of_agree (e : Fin orderF ≃ Sound.F) (w1 w2 : Coins) (l1 l2 : Log) (k : ℕ)
    (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k) (i : Fin 8) (hi : i.val ≤ k) (t : ℕ) :
    neededNK e w1 l1 i t ↔ neededNK e w2 l2 i t := by
  unfold neededNK
  rw [live12_iff_of_agree e w1 w2 l1 l2 k hw hl i hi,
      replies_eq_of_agree l1 l2 k hl i hi,
      verdict12_eq_of_agree e l1 l2 k hl i hi]

private theorem treeKey_eq_of_agree (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (t : Fin 3) (hi : i.val ≤ k) (v : Vertex) :
    treeKey c w1 l1 (i, t) v = treeKey c w2 l2 (i, t) v := by
  unfold treeKey
  cases hv : Forest.Derivation.Extended.vertex.symm v with
  | inl u =>
    dsimp only
    rw [(hw.1 i hi).1, replies_eq_of_agree l1 l2 k hl i hi, hw.2 (i, t) u hi]
  | inr p =>
    dsimp only; unfold answer
    rw [hl (.inl ((i, t), Forest.left p)) hi, hl (.inl ((i, t), Forest.right p)) hi]

private theorem transcript_eq_of_agree (e : Fin orderF ≃ Sound.F) (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (i : Fin 8) (hi : i.val ≤ k) (j : Fin 245) :
    Online.transcript e c w1 l1 i j = Online.transcript e c w2 l2 i j := by
  unfold Online.transcript
  have hr : replies l1 i = replies l2 i := replies_eq_of_agree l1 l2 k hl i hi
  have hrt0 : root l1 i 0 = root l2 i 0 := root_eq_of_agree l1 l2 k hl i 0 hi
  have hbody (r n : ℕ) : body c w1 l1 i r n = body c w2 l2 i r n := by
    unfold body words
    rw [root_eq_of_agree l1 l2 k hl i 1 hi, root_eq_of_agree l1 l2 k hl i 2 hi, (hw.1 i hi).1, hr]
  simp only [hr, hrt0, hbody]

private theorem nextNK_eq_of_agree (e : Fin orderF ≃ Sound.F) (c : Request) (w1 w2 : Coins)
    (l1 l2 : Log) (k : ℕ) (hw : CoinsAgreeUpto w1 w2 k) (hl : LogsAgreeUpto l1 l2 k)
    (ev : Event) (hev : (eventAttempt ev).val ≤ k) :
    nextNK e c w1 l1 ev = nextNK e c w2 l2 ev := by
  cases ev with
  | inl tv =>
    rcases tv with ⟨⟨i, t⟩, v⟩
    change i.val ≤ k at hev
    unfold nextNK; dsimp only
    have hiff := neededNK_iff_of_agree e w1 w2 l1 l2 k hw hl i hev (if t = 2 then 200 else 0)
    by_cases hn : neededNK e w1 l1 i (if t = 2 then 200 else 0)
    · rw [ite_eq_left hn, ite_eq_left (hiff.mp hn), treeKey_eq_of_agree c w1 w2 l1 l2 k hw hl i t hev v]
    · rw [ite_eq_right hn, ite_eq_right (mt hiff.mpr hn)]
  | inr ik =>
    rcases ik with ⟨i, j⟩
    change i.val ≤ k at hev
    unfold nextNK; dsimp only
    have hiff := neededNK_iff_of_agree e w1 w2 l1 l2 k hw hl i hev j.val
    by_cases hn : neededNK e w1 l1 i j.val
    · rw [ite_eq_left hn, ite_eq_left (hiff.mp hn), transcript_eq_of_agree e c w1 w2 l1 l2 k hw hl i hev j]
    · rw [ite_eq_right hn, ite_eq_right (mt hiff.mpr hn)]

private theorem fillNK_preserves_le (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)
    (f : Bytes → Digest) (a : ℕ) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      (∀ i : Fin m, a < (eventAttempt (p i)).val) →
      LogsAgreeUpto (fillNK e c w f m p l) l a := by
  intro m; induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro p l hgt ev hev
    unfold fillNK
    have hrec : LogsAgreeUpto (record l (p 0) (nextNK e c w l (p 0)) (f (askKey c (nextNK e c w l (p 0))))) l a := by
      intro ev' hev'; unfold record
      have hne : ev' ≠ p 0 := by intro h; subst h; have := hgt 0; omega
      exact Function.update_of_ne hne _ _
    exact (ih (Fin.tail p) _ (fun i => hgt i.succ) ev hev).trans (hrec ev hev)

private theorem fillNK_stopped_tail (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins)
    (f : Bytes → Digest) (a : Fin 8) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      StopsAtNK e w l a →
      (∀ i : Fin m, a < eventAttempt (p i)) →
      (∀ i : Fin m, l (p i) = none) →
      fillNK e c w f m p l = l := by
  intro m; induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro p l hstop hgt hnone
    unfold fillNK; dsimp only
    have hn : nextNK e c w l (p 0) = none := nextNK_none_of_gt_stop e c w l a hstop (p 0) (hgt 0)
    have hupd : record l (p 0) (nextNK e c w l (p 0)) (f (askKey c (nextNK e c w l (p 0)))) = l := by
      rw [hn]; unfold record; funext ev
      by_cases h : ev = p 0
      · subst h; rw [Function.update_self]; exact (hnone 0).symm
      · exact Function.update_of_ne h _ _
    rw [hupd]
    exact ih (Fin.tail p) l hstop (fun i => hgt i.succ) (fun i => hnone i.succ)

private theorem fillNK_congr (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins) (f : Bytes → Digest)
    (m1 m2 : ℕ) (hm : m1 = m2) (p1 : Fin m1 → Event) (p2 : Fin m2 → Event)
    (hp : ∀ i : Fin m1, p1 i = p2 ⟨i.val, hm ▸ i.isLt⟩) (l0 : Log) :
    fillNK e c w f m1 p1 l0 = fillNK e c w f m2 p2 l0 := by
  subst hm; rw [funext hp]

private theorem fillNK_split (e : Fin orderF ≃ Sound.F) (c : Request) (w : Coins) (f : Bytes → Digest) :
    ∀ (n1 n2 : ℕ) (p : Fin (n1 + n2) → Event) (l0 : Log),
      fillNK e c w f (n1 + n2) p l0 =
        fillNK e c w f n2 (fun j => p ⟨n1 + j.val, by omega⟩)
          (fillNK e c w f n1 (fun i => p ⟨i.val, by omega⟩) l0) := by
  intro n1; induction n1 with
  | zero =>
    intro n2 p l0
    exact fillNK_congr e c w f (0 + n2) n2 (Nat.zero_add n2) p _ (fun i => by congr 1; apply Fin.ext; simp) l0
  | succ n1 ih =>
    intro n2 p l0
    let p' : Fin ((n1 + n2) + 1) → Event := fun j => p ⟨j.val, by omega⟩
    rw [fillNK_congr e c w f (n1 + 1 + n2) ((n1 + n2) + 1) (by omega) p p' (fun _ => rfl) l0]
    conv_lhs => unfold fillNK
    dsimp only
    rw [ih n2 (Fin.tail p') _]
    have h1 : (fun j : Fin n2 => Fin.tail p' ⟨n1 + j.val, by omega⟩) = (fun j : Fin n2 => p ⟨n1 + 1 + j.val, by omega⟩) := by
      funext j; dsimp only [Fin.tail, Fin.succ, p']; congr 1; apply Fin.ext; dsimp only; omega
    have h2 : (fun i : Fin n1 => Fin.tail p' ⟨i.val, by omega⟩) = Fin.tail (fun k : Fin (n1 + 1) => p ⟨k.val, by omega⟩) := by
      funext i; rfl
    rw [h1, h2]; rfl

theorem fill_and_finish_indep_after_stopNK (e : Fin orderF ≃ Sound.F) (c : Request)
    (w1 w2 : Coins) (f : Bytes → Digest) (a : Fin 8)
    (hw : CoinsAgreeUpto w1 w2 a.val)
    (hstop : StopsAtNK e w1 (fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none)) a) :
    let l1 := fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none)
    let l2 := fillNK e c w2 f (8 * widthAttempt) order.symm (fun _ => none)
    l1 = l2 ∧
    finish12 e w1 l1 = finish12 e w2 l2 ∧
    Wire.serialise (finish12 e w1 l1) = Wire.serialise (finish12 e w2 l2) := by
  let cut : ℕ := (a.val + 1) * widthAttempt
  have hcut_le : cut ≤ 8 * widthAttempt := by
    have ha := a.isLt; exact Nat.mul_le_mul_right widthAttempt (by omega)
  let p_all : Fin (cut + (8 * widthAttempt - cut)) → Event :=
    fun idx => order.symm ⟨idx.val, by omega⟩
  have hfill_rew (w : Coins) :
      fillNK e c w f (8 * widthAttempt) order.symm (fun _ => none) =
        fillNK e c w f (cut + (8 * widthAttempt - cut)) p_all (fun _ => none) :=
    fillNK_congr e c w f (8 * widthAttempt) (cut + (8 * widthAttempt - cut)) (Nat.add_sub_of_le hcut_le).symm
      order.symm p_all (fun _ => rfl) (fun _ => none)
  let p_pre : Fin cut → Event := fun i => order.symm ⟨i.val, by omega⟩
  let p_suf : Fin (8 * widthAttempt - cut) → Event := fun j => order.symm ⟨cut + j.val, by omega⟩
  have hpre_le (i : Fin cut) : (eventAttempt (p_pre i)).val ≤ a.val := by
    rw [order_symm_attempt]
    have hi : i.val < (a.val + 1) * widthAttempt := i.isLt
    have hpos : 0 < widthAttempt := by unfold widthAttempt widthTree N; decide
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hi)
  have hsuf_gt (j : Fin (8 * widthAttempt - cut)) : a < eventAttempt (p_suf j) := by
    change a.val < (eventAttempt (p_suf j)).val
    rw [order_symm_attempt]
    have hpos : 0 < widthAttempt := by unfold widthAttempt widthTree N; decide
    have hge : (a.val + 1) * widthAttempt ≤ cut + j.val := Nat.le_add_right _ _
    have hdiv := Nat.div_le_div_right (c := widthAttempt) hge
    rw [Nat.mul_div_cancel _ hpos] at hdiv
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a.val) hdiv
  have hpre_eq : ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      (∀ i : Fin m, (eventAttempt (p i)).val ≤ a.val) →
      fillNK e c w1 f m p l = fillNK e c w2 f m p l := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro p l hle
      unfold fillNK
      rw [nextNK_eq_of_agree e c w1 w2 l l a.val hw (fun _ _ => rfl) (p 0) (hle 0)]
      exact ih (Fin.tail p) _ (fun i => hle i.succ)
  let l_pre := fillNK e c w1 f cut p_pre (fun _ => none)
  have hl_pre_eq : fillNK e c w2 f cut p_pre (fun _ => none) = l_pre :=
    (hpre_eq cut p_pre (fun _ => none) hpre_le).symm
  have hpre_none_suf : ∀ (m : ℕ) (p : Fin m → Event) (l : Log) (ev : Event),
      (∀ i : Fin m, p i ≠ ev) → l ev = none → fillNK e c w1 f m p l ev = none := by
    intro m; induction m with
    | zero => intro _ _ _ _ h; exact h
    | succ m ih =>
      intro p l ev hne hl0
      unfold fillNK
      apply ih (Fin.tail p) _ ev (fun i => hne i.succ)
      unfold record; rw [Function.update_of_ne (Ne.symm (hne 0))]; exact hl0
  have hl_pre_suf_none (j : Fin (8 * widthAttempt - cut)) : l_pre (p_suf j) = none := by
    apply hpre_none_suf cut p_pre (fun _ => none) (p_suf j)
    · intro i heq; have h1 := hpre_le i; have h2 := hsuf_gt j
      rw [heq] at h1; exact Nat.not_lt.mpr h1 h2
    · rfl
  have hl1_eq_suf : fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none) =
      fillNK e c w1 f (8 * widthAttempt - cut) p_suf l_pre := by
    rw [hfill_rew w1, fillNK_split e c w1 f cut (8 * widthAttempt - cut) p_all (fun _ => none)]
  have hl2_eq_suf : fillNK e c w2 f (8 * widthAttempt) order.symm (fun _ => none) =
      fillNK e c w2 f (8 * widthAttempt - cut) p_suf l_pre := by
    rw [hfill_rew w2, fillNK_split e c w2 f cut (8 * widthAttempt - cut) p_all (fun _ => none)]
    exact congrArg (fillNK e c w2 f (8 * widthAttempt - cut) p_suf) hl_pre_eq
  have hagree_l1 : LogsAgreeUpto (fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none)) l_pre a.val := by
    rw [hl1_eq_suf]
    exact fillNK_preserves_le e c w1 f a.val _ p_suf l_pre (fun j => hsuf_gt j)
  have hstop_pre1 : StopsAtNK e w1 l_pre a := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have ⟨hok, hv⟩ := hstop.1 j hj
      exact ⟨hok, verdict12_eq_of_agree e _ l_pre a.val hagree_l1 j (Nat.le_of_lt hj) ▸ hv⟩
    · rcases hstop.2 with hf | hnv
      · exact Or.inl hf
      · exact Or.inr (by rwa [← verdict12_eq_of_agree e _ l_pre a.val hagree_l1 a le_rfl])
  have hstop_pre2 : StopsAtNK e w2 l_pre a := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have ⟨hok, hv⟩ := hstop_pre1.1 j hj
      exact ⟨(hw.1 j (Nat.le_of_lt hj)).2 ▸ hok, hv⟩
    · rcases hstop_pre1.2 with hf | hnv
      · exact Or.inl ((hw.1 a le_rfl).2 ▸ hf)
      · exact Or.inr hnv
  have hl1_eq : fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none) = l_pre := by
    rw [hl1_eq_suf]; exact fillNK_stopped_tail e c w1 f a _ p_suf l_pre hstop_pre1 hsuf_gt hl_pre_suf_none
  have hl2_eq : fillNK e c w2 f (8 * widthAttempt) order.symm (fun _ => none) = l_pre := by
    rw [hl2_eq_suf]; exact fillNK_stopped_tail e c w2 f a _ p_suf l_pre hstop_pre2 hsuf_gt hl_pre_suf_none
  have hl_eq : fillNK e c w1 f (8 * widthAttempt) order.symm (fun _ => none) =
      fillNK e c w2 f (8 * widthAttempt) order.symm (fun _ => none) := hl1_eq.trans hl2_eq.symm
  have hlive_eq (i : Fin 8) : live12 e w1 l_pre i ↔ live12 e w2 l_pre i := by
    by_cases hi : i.val ≤ a.val
    · exact live12_iff_of_agree e w1 w2 l_pre l_pre a.val hw (fun _ _ => rfl) i hi
    · have hgt : a < i := by change a.val < i.val; omega
      exact ⟨fun h => absurd h (live12_false_of_gt_stop e w1 l_pre a i hstop_pre1 hgt),
             fun h => absurd h (live12_false_of_gt_stop e w2 l_pre a i hstop_pre2 hgt)⟩
  have hfin_eq : finish12 e w1 l_pre = finish12 e w2 l_pre := by
    unfold finish12
    have hiff1 : (∃ i, live12 e w1 l_pre i ∧ verdict12 e l_pre i = .inr (some (challenges (replies l_pre i)))) ↔
        (∃ i, live12 e w2 l_pre i ∧ verdict12 e l_pre i = .inr (some (challenges (replies l_pre i)))) := by
      simp_rw [hlive_eq]
    have hiff2 : (∃ i, live12 e w1 l_pre i ∧ verdict12 e l_pre i = .inr none) ↔
        (∃ i, live12 e w2 l_pre i ∧ verdict12 e l_pre i = .inr none) := by
      simp_rw [hlive_eq]
    by_cases h1 : ∃ i, live12 e w1 l_pre i ∧ verdict12 e l_pre i = .inr (some (challenges (replies l_pre i)))
    · have h1' := hiff1.mp h1
      rw [dite_eq_left h1, dite_eq_left h1']
      have huniq (w : Coins) (hs : StopsAtNK e w l_pre a) (i : Fin 8)
          (hli : live12 e w l_pre i) (hvi : verdict12 e l_pre i = .inr (some (challenges (replies l_pre i)))) :
          i = a := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hl := (hs.1 i hlt).2; rw [hvi] at hl; simp at hl
        · exact live12_false_of_gt_stop e w l_pre a i hs hgt hli
      rw [huniq w1 hstop_pre1 _ h1.choose_spec.1 h1.choose_spec.2,
          huniq w2 hstop_pre2 _ h1'.choose_spec.1 h1'.choose_spec.2]
    · have h1' : ¬ ∃ i, live12 e w2 l_pre i ∧ verdict12 e l_pre i = .inr (some (challenges (replies l_pre i))) :=
        mt hiff1.mpr h1
      rw [dite_eq_right h1, dite_eq_right h1']
      by_cases h2 : ∃ i, live12 e w1 l_pre i ∧ verdict12 e l_pre i = .inr none
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hiff2.mpr h2)]
        have hok_false1 : w1.ok a = false := by
          rcases hstop_pre1.2 with hf | hnv
          · exact hf
          · by_contra hne
            have htrue : w1.ok a = true := Bool.eq_true_of_not_eq_false hne
            have hlive_a : live12 e w1 l_pre a := ⟨htrue, hstop_pre1.1⟩
            cases hv : verdict12 e l_pre a with
            | inl _ => rw [hv] at hnv; exact hnv rfl
            | inr opt =>
              cases opt with
              | none => exact h2 ⟨a, hlive_a, hv⟩
              | some ch =>
                have hch : ch = challenges (replies l_pre a) :=
                  ((publishes12NK e V2.ZK5.Honest.Trial.Domain.node _ _).mp hv).2.2.2.symm
                exact h1 ⟨a, hlive_a, hch ▸ hv⟩
        have hok_false2 : w2.ok a = false := (hw.1 a le_rfl).2 ▸ hok_false1
        have hnot1 : ¬ ∀ i, w1.ok i = true := fun hall => by have := hall a; rw [hok_false1] at this; exact Bool.false_ne_true this
        have hnot2 : ¬ ∀ i, w2.ok i = true := fun hall => by have := hall a; rw [hok_false2] at this; exact Bool.false_ne_true this
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
  dsimp only
  refine ⟨hl_eq, ?_, ?_⟩
  · rw [hl1_eq, hl2_eq]; exact hfin_eq
  · rw [hl1_eq, hl2_eq, hfin_eq]

#print axioms recordedNK
#print axioms published12
#print axioms retainedNK
#print axioms manyNK
#print axioms fill_and_finish_indep_after_stopNK
end V2.NKWallet.Join.OnlineNK
