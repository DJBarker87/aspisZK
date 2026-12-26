import unlink.Campaign

/-!
# Regularity (`Single`) of Multi-Account / Single-Key D1 Private Calls

Proves `sparse`: for ANY `a ≥ 1` accounts (including the single-key wallet
`a = 1`) and ANY UTXO-valid `Plan c`, for every fixed `(v, o, mv)`, the active
private permutation calls `actCall P v o mv` and answers `actAnswer v mv`
satisfy `Capacity.Regular` over `Tail = Fin 6 → M` (`p^6`).

Even when two spends `i ≠ j` of the same account share a 4-limb input-salt
prefix (`midRep r v i = midRep r v j = k`), their `(i, serial)` and
`(j, serial)` calls collide on at most one `Tail` value (`Single`), with zero
`1 / p^4` prefix-collision loss, using only `Routing.distinctPublicSalt` and
`Routing.noDoubleChange`.

-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {n a : ℕ} {O : Type} {c : Reader n a O}
variable (P : Plan c) (v : PubView n a) (o : O)
variable (mv : MidVis (P.route v o) v)

/-- Whether the hidden `Tail` coordinate enters the capacity (`true`) or rate
(`false`) of an active private call. -/
def actBack {r : Routing n a} : ActIdx r v → Bool
  | .inl (.inr (_, .serial)) => true
  | .inl (.inr (_, .change)) => true
  | .inl (.inr (_, .recipient)) => true
  | _ => false

/-- Primary hidden `Tail` coordinate controlling each active private call. -/
def coordinate : ActIdx (P.route v o) v → ActSlot (P.route v o) v
  | .inl (.inl u) => .inl u
  | .inr k => .inl ((P.route v o).ownerAt k.val)
  | .inl (.inr (i, .serial)) =>
      .inr (.inr ⟨midRep (P.route v o) v i, midRep_isCanon (P.route v o) v i⟩)
  | .inl (.inr (i, .change)) => .inr (.inl (.inr (i, .serial)))
  | .inl (.inr (i, .recipient)) => .inr (.inl (.inr (i, .serial)))
  | .inl (.inr (i, .commit)) => .inr (.inl (.inr (i, .change)))

def shift : ActIdx (P.route v o) v → Tail
  | .inl (.inr (i, .commit)) => (P.base v o i).1
  | _ => 0

local notation "RT" => P.route v o
local notation "X" => actCall P v o mv
local notation "C" => coordinate P v o

theorem projection (h : ActTape RT v) (idx : ActIdx RT v) :
    select (actBack v idx) (X h idx) = shift P v o idx + h (C idx) := by
  rcases idx with (u | ⟨i, s⟩) | k
  · simp [select, actBack, actCall, shift, coordinate, actKeys]
  · cases s <;> simp [select, actBack, actCall, shift, coordinate]
  · simp [select, actBack, actCall, shift, coordinate, actKeys]

theorem capacity (x y : ActTape RT v) (idx : ActIdx RT v) (f : actBack v idx = false) :
    (X x idx).2.1 = (X y idx).2.1 := by
  rcases idx with (u | ⟨i, s⟩) | k
  · rfl
  · cases s <;> first | rfl | cases f
  · rfl

private theorem singleRead {q : ActTape RT v → Prop} (u : ActSlot RT v)
    (test : ∀ x y, (∀ j, j ≠ u → x j = y j) → q x → q y → x u = y u) : Single q := by
  refine ⟨u, fun x y e hx hy => funext fun i => ?_⟩
  by_cases hi : i = u
  · subst i; exact test x y e hx hy
  · exact e _ hi

/-- Two distinct active calls sharing the same primary coordinate `C p = C q`
can only be a `(serial i, serial j)` pair with `midRep i = midRep j`. All other
same-coordinate pairs are separated unconditionally by domain tags or canonical
`mid` distinctness. -/
theorem sameOrSerial (h : ActTape RT v) (p q : ActIdx RT v)
    (eq : C p = C q) (e : X h p = X h q) :
    p = q ∨ ∃ i j : Fin n, i ≠ j ∧
      p = .inl (.inr (i, .serial)) ∧ q = .inl (.inr (j, .serial)) ∧
      midRep RT v i = midRep RT v j := by
  have d := congrFun (congrArg (fun w : W => w.2.1) e) 0
  have b := congrFun (congrArg (fun w : W => w.1) e) 0
  have nd : (0x41530001 : M) ≠ 0x41530002 := by decide
  have nd' : domain false ≠ domain true := tags.1
  rcases p with (u₁ | ⟨i, s₁⟩) | k₁ <;> rcases q with (u₂ | ⟨j, s₂⟩) | k₂
  · simp only [coordinate, Sum.inl.injEq] at eq
    left; subst eq; rfl
  · cases s₂ <;> simp [coordinate] at eq
  · simp only [coordinate, Sum.inl.injEq] at eq
    exact (nd d).elim
  · cases s₁ <;> simp [coordinate] at eq
  · cases s₁ <;> cases s₂ <;> simp only [coordinate, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq, Subtype.mk.injEq, and_true, and_false, reduceCtorEq] at eq
    · by_cases hij : i = j
      · left; subst hij; rfl
      · right; exact ⟨i, j, hij, rfl, rfl, eq⟩
    · left; subst eq; rfl
    · subst eq
      exact (nd' (add_left_cancel (a := (v (.inr (i, .serial))).1 0) b)).elim
    · subst eq
      exact (nd' (add_left_cancel (a := (v (.inr (i, .serial))).1 0) b.symm)).elim
    · left; subst eq; rfl
    · left; subst eq; rfl
  · cases s₁ <;> simp [coordinate] at eq
  · simp only [coordinate, Sum.inl.injEq] at eq
    exact (nd d.symm).elim
  · cases s₂ <;> simp [coordinate] at eq
  · simp only [coordinate, Sum.inl.injEq] at eq
    have hhead : inputHead v ((P.route v o).source k₁.val) = inputHead v ((P.route v o).source k₂.val) :=
      congrArg (fun w : W => w.2.2.2.1) e
    have hsame : sameMid RT v k₁.val k₂.val := ⟨eq, hhead⟩
    have hrep := midRep_eq_of_same RT v hsame
    rw [k₁.property, k₂.property] at hrep
    left
    exact congrArg Sum.inr (Subtype.ext hrep)

/-- Direct `Single` proof for two distinct `serial` calls sharing the same
canonical `mid` representative: because `(P.route v o).distinctPublicSalt` and
`(P.route v o).noDoubleChange` guarantee distinct input salts, their rate words differ
either unconditionally (two public salts) or in at most one `change`-tail
coordinate. -/
theorem serialSameMid [NeZero a] (i j : Fin n) (hij : i ≠ j)
    (hrep : midRep RT v i = midRep RT v j) :
    Single fun h : ActTape RT v =>
      (Sum.inl (Sum.inr (i, PubStage.serial)) : ActIdx RT v) ≠ .inl (.inr (j, .serial)) ∧
      X h (.inl (.inr (i, .serial))) = X h (.inl (.inr (j, .serial))) := by
  have hsame : sameMid RT v i j := (midRep_eq_iff RT v i j).mp hrep
  have extract (h : ActTape RT v)
      (he : X h (.inl (.inr (i, .serial))) = X h (.inl (.inr (j, .serial)))) :
      inputTail h ((P.route v o).source i) = inputTail h ((P.route v o).source j) := by
    have h1 := congrArg (fun w : W => w.1) he
    simp only [actCall] at h1
    have hk : (⟨midRep RT v i, midRep_isCanon RT v i⟩ : Canon RT v) =
              ⟨midRep RT v j, midRep_isCanon RT v j⟩ := Subtype.ext hrep
    rw [hk] at h1
    exact add_left_cancel h1
  cases hsi : (P.route v o).source i with
  | inl s₁ =>
    cases hsj : (P.route v o).source j with
    | inl s₂ =>
      apply singleRead P v o (.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne a)⟩)
      intro x _ _ hx _
      have ht := extract x hx.2
      rw [hsi, hsj, inputTail, inputTail] at ht
      have hh : s₁.1 = s₂.1 := by simpa [hsi, hsj, inputHead] using hsame.2
      have hseq : s₁ = s₂ := Prod.ext hh ht
      exact (hij ((P.route v o).distinctPublicSalt i j s₁ s₂ hsame.1 hsi hsj hseq)).elim
    | inr l =>
      apply singleRead P v o (.inr (.inl (.inr (l, .change))))
      intro x y _ hx hy
      have htx := extract x hx.2
      have hty := extract y hy.2
      rw [hsi, hsj, inputTail, inputTail] at htx hty
      exact htx.symm.trans hty
  | inr l₁ =>
    cases hsj : (P.route v o).source j with
    | inl s₂ =>
      apply singleRead P v o (.inr (.inl (.inr (l₁, .change))))
      intro x y _ hx hy
      have htx := extract x hx.2
      have hty := extract y hy.2
      rw [hsi, hsj, inputTail, inputTail] at htx hty
      exact htx.trans hty.symm
    | inr l₂ =>
      have hne : l₁ ≠ l₂ := fun heq => hij ((P.route v o).noDoubleChange i j l₁ hsi (heq ▸ hsj))
      apply singleRead P v o (.inr (.inl (.inr (l₁, .change))))
      intro x y rest hx hy
      have htx := extract x hx.2
      have hty := extract y hy.2
      rw [hsi, hsj, inputTail, inputTail] at htx hty
      have hrest : x (.inr (.inl (.inr (l₂, .change)))) = y (.inr (.inl (.inr (l₂, .change)))) :=
        rest _ (fun heq => hne (by
          have := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj heq)))
          exact this.1.symm))
      exact htx.trans (hrest.trans hty.symm)

theorem horizontal [NeZero a] (p q : ActIdx RT v)
    (le : actBack v q = true → actBack v p = true) :
    Single fun h : ActTape RT v => p ≠ q ∧ X h p = X h q := by
  by_cases hC : C p = C q
  · rcases Classical.em (∃ h : ActTape RT v, p ≠ q ∧ X h p = X h q) with ⟨h₀, hne, he₀⟩ | hnone
    · rcases sameOrSerial P v o mv h₀ p q hC he₀ with rfl | ⟨i, j, hij, rfl, rfl, hrep⟩
      · exact (hne rfl).elim
      · exact serialSameMid P v o mv i j hij hrep
    · apply singleRead P v o (.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne a)⟩)
      intro x _ _ hx _
      exact (hnone ⟨x, hx⟩).elim
  · apply singleRead P v o (C p)
    intro x y rest hx hy
    have ne : C q ≠ C p := fun e => hC e.symm
    have keep : select (actBack v p) (X x q) = select (actBack v p) (X y q) := by
      by_cases eq : actBack v p = actBack v q
      · rw [eq, projection, projection, rest _ ne]
      · have t : actBack v p = true := by
          cases hp : actBack v p <;> cases hq : actBack v q <;> simp_all
        have f : actBack v q = false := by
          cases hq : actBack v q <;> simp_all
        rw [t]
        exact capacity P v o mv x y q f
    rw [← hx.2, ← hy.2, projection, projection] at keep
    exact add_left_cancel keep

/-- Full regularity of the multi-account (including single-key `a = 1`) D1
private permutation calls over `Tail = Fin 6 → M` (`p^6`). -/
theorem sparse [NeZero a] : Regular X (actAnswer v mv) (fun _ => False) where
  input p w := by
    apply singleRead P v o (C p)
    intro x y _ hx hy
    have r := congrArg (select (actBack v p)) (hx.trans hy.symm)
    rw [projection, projection] at r
    exact add_left_cancel r
  output p w := by
    apply singleRead P v o (.inr p)
    intro x y _ hx hy
    have r := congrArg (actRecover p) (hx.trans hy.symm)
    rw [actRead, actRead] at r
    exact (Prod.mk.inj r).1
  inputs p q := by
    by_cases l : actBack v q = true → actBack v p = true
    · exact horizontal P v o mv p q l
    · have r := horizontal P v o mv q p (fun hp => (l (fun _ => hp)).elim)
      simpa only [ne_comm, eq_comm] using r
  outputs p q := by
    apply singleRead P v o (.inr p)
    intro x y rest hx hy
    have e : actAnswer v mv x q = actAnswer v mv y q := by
      have ne : (Sum.inr q : ActSlot RT v) ≠ .inr p := fun e => hx.1 (Sum.inr.inj e).symm
      rcases q with u | k
      · simp only [actAnswer, rest _ ne]
      · simp only [actAnswer, rest _ ne]
    have r := congrArg (actRecover p) (hx.2.trans (e.trans hy.2.symm))
    rw [actRead, actRead] at r
    exact (Prod.mk.inj r).1
  guess := singleRead P v o (.inl ⟨0, Nat.pos_of_ne_zero (NeZero.ne a)⟩) (fun _ _ _ h => h.elim)

#print axioms sameOrSerial
#print axioms serialSameMid
#print axioms sparse
end V2Model.FG.Unlink
