import Sound.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Explicit operational cost monad (`CostM`) for Aspis V2 extraction

Every arithmetic operation in `M = ZMod (2^31 - 1)`, comparison, memory read,
and binary-trie edge step is metered through `CostM`. Dimension-derived
combinators (`tabM`, `gridM`, `foldListM`, `findM`, `filterTakeM`) accumulate
exact costs from `Fin n` and `List` structure without caller-supplied bounds.
-/

namespace V2.Cost

open V2.Sound

/-- Elementary operation counts tracked by the cost-instrumented extractor. -/
structure OpCost where
  fieldAdd : ℕ := 0
  fieldMul : ℕ := 0
  fieldInv : ℕ := 0
  cmp      : ℕ := 0
  memRead  : ℕ := 0
  trieStep : ℕ := 0
  deriving DecidableEq, Repr

namespace OpCost

def zero : OpCost := ⟨0, 0, 0, 0, 0, 0⟩

def add (a b : OpCost) : OpCost :=
  ⟨a.fieldAdd + b.fieldAdd, a.fieldMul + b.fieldMul, a.fieldInv + b.fieldInv,
   a.cmp + b.cmp, a.memRead + b.memRead, a.trieStep + b.trieStep⟩

def scale (n : ℕ) (a : OpCost) : OpCost :=
  ⟨n * a.fieldAdd, n * a.fieldMul, n * a.fieldInv,
   n * a.cmp, n * a.memRead, n * a.trieStep⟩

def le (a b : OpCost) : Prop :=
  a.fieldAdd ≤ b.fieldAdd ∧ a.fieldMul ≤ b.fieldMul ∧ a.fieldInv ≤ b.fieldInv ∧
  a.cmp ≤ b.cmp ∧ a.memRead ≤ b.memRead ∧ a.trieStep ≤ b.trieStep

instance : Zero OpCost := ⟨zero⟩
instance : Add OpCost := ⟨add⟩
instance : SMul ℕ OpCost := ⟨scale⟩
instance : LE OpCost := ⟨le⟩

/-- Total base-field `M` arithmetic operations (`add/sub + mul + inv`). -/
def fieldOps (c : OpCost) : ℕ := c.fieldAdd + c.fieldMul + c.fieldInv

/-- Unified elementary step count charging 1 per field op, comparison,
memory read, and binary-trie edge step. -/
def total (c : OpCost) : ℕ :=
  c.fieldAdd + c.fieldMul + c.fieldInv + c.cmp + c.memRead + c.trieStep

@[ext]
theorem ext {a b : OpCost}
    (h1 : a.fieldAdd = b.fieldAdd) (h2 : a.fieldMul = b.fieldMul)
    (h3 : a.fieldInv = b.fieldInv) (h4 : a.cmp = b.cmp)
    (h5 : a.memRead = b.memRead) (h6 : a.trieStep = b.trieStep) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem zero_fieldAdd : (0 : OpCost).fieldAdd = 0 := rfl
@[simp] theorem zero_fieldMul : (0 : OpCost).fieldMul = 0 := rfl
@[simp] theorem zero_fieldInv : (0 : OpCost).fieldInv = 0 := rfl
@[simp] theorem zero_cmp      : (0 : OpCost).cmp = 0 := rfl
@[simp] theorem zero_memRead  : (0 : OpCost).memRead = 0 := rfl
@[simp] theorem zero_trieStep : (0 : OpCost).trieStep = 0 := rfl

@[simp] theorem add_fieldAdd (a b : OpCost) : (a + b).fieldAdd = a.fieldAdd + b.fieldAdd := rfl
@[simp] theorem add_fieldMul (a b : OpCost) : (a + b).fieldMul = a.fieldMul + b.fieldMul := rfl
@[simp] theorem add_fieldInv (a b : OpCost) : (a + b).fieldInv = a.fieldInv + b.fieldInv := rfl
@[simp] theorem add_cmp      (a b : OpCost) : (a + b).cmp = a.cmp + b.cmp := rfl
@[simp] theorem add_memRead  (a b : OpCost) : (a + b).memRead = a.memRead + b.memRead := rfl
@[simp] theorem add_trieStep (a b : OpCost) : (a + b).trieStep = a.trieStep + b.trieStep := rfl

@[simp] theorem smul_fieldAdd (n : ℕ) (a : OpCost) : (n • a).fieldAdd = n * a.fieldAdd := rfl
@[simp] theorem smul_fieldMul (n : ℕ) (a : OpCost) : (n • a).fieldMul = n * a.fieldMul := rfl
@[simp] theorem smul_fieldInv (n : ℕ) (a : OpCost) : (n • a).fieldInv = n * a.fieldInv := rfl
@[simp] theorem smul_cmp      (n : ℕ) (a : OpCost) : (n • a).cmp = n * a.cmp := rfl
@[simp] theorem smul_memRead  (n : ℕ) (a : OpCost) : (n • a).memRead = n * a.memRead := rfl
@[simp] theorem smul_trieStep (n : ℕ) (a : OpCost) : (n • a).trieStep = n * a.trieStep := rfl

theorem add_zero (a : OpCost) : a + 0 = a := by ext <;> simp
theorem zero_add (a : OpCost) : 0 + a = a := by ext <;> simp
theorem add_assoc (a b c : OpCost) : a + b + c = a + (b + c) := by
  ext <;> simp [Nat.add_assoc]
theorem add_comm (a b : OpCost) : a + b = b + a := by
  ext <;> simp [Nat.add_comm]

theorem zero_smul (a : OpCost) : (0 : ℕ) • a = 0 := by ext <;> simp
theorem one_smul (a : OpCost) : (1 : ℕ) • a = a := by ext <;> simp
theorem smul_zero (n : ℕ) : n • (0 : OpCost) = 0 := by ext <;> simp
theorem succ_smul (n : ℕ) (a : OpCost) : (n + 1) • a = n • a + a := by
  ext <;> simp [Nat.succ_mul]
theorem add_smul (m n : ℕ) (a : OpCost) : (m + n) • a = m • a + n • a := by
  ext <;> simp [Nat.add_mul]
theorem smul_add (n : ℕ) (a b : OpCost) : n • (a + b) = n • a + n • b := by
  ext <;> simp [Nat.mul_add]
theorem mul_smul (m n : ℕ) (a : OpCost) : (m * n) • a = m • (n • a) := by
  ext <;> simp [Nat.mul_assoc]

theorem le_refl (a : OpCost) : a ≤ a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : OpCost} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

theorem zero_le (a : OpCost) : (0 : OpCost) ≤ a :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem add_le_add {a b c d : OpCost} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2.1 h2.2.1,
   Nat.add_le_add h1.2.2.1 h2.2.2.1, Nat.add_le_add h1.2.2.2.1 h2.2.2.2.1,
   Nat.add_le_add h1.2.2.2.2.1 h2.2.2.2.2.1, Nat.add_le_add h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem smul_le_smul_left {n : ℕ} {a b : OpCost} (h : a ≤ b) : n • a ≤ n • b :=
  ⟨Nat.mul_le_mul_left n h.1, Nat.mul_le_mul_left n h.2.1,
   Nat.mul_le_mul_left n h.2.2.1, Nat.mul_le_mul_left n h.2.2.2.1,
   Nat.mul_le_mul_left n h.2.2.2.2.1, Nat.mul_le_mul_left n h.2.2.2.2.2⟩

theorem smul_le_smul_right {m n : ℕ} (h : m ≤ n) (a : OpCost) : m • a ≤ n • a :=
  ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h,
   Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h,
   Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h⟩

@[simp] theorem total_zero : (0 : OpCost).total = 0 := rfl

theorem total_add (a b : OpCost) : (a + b).total = a.total + b.total := by
  unfold total; simp; omega

theorem total_smul (n : ℕ) (a : OpCost) : (n • a).total = n * a.total := by
  unfold total; simp [Nat.mul_add]

theorem total_le_of_le {a b : OpCost} (h : a ≤ b) : a.total ≤ b.total := by
  unfold total
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  omega

theorem fieldOps_add (a b : OpCost) : (a + b).fieldOps = a.fieldOps + b.fieldOps := by
  unfold fieldOps; simp; omega

theorem fieldOps_smul (n : ℕ) (a : OpCost) : (n • a).fieldOps = n * a.fieldOps := by
  unfold fieldOps; simp [Nat.mul_add]

theorem fieldOps_le_of_le {a b : OpCost} (h : a ≤ b) : a.fieldOps ≤ b.fieldOps := by
  unfold fieldOps
  have ⟨h1, h2, h3, _, _, _⟩ := h
  omega

def ofAdd (n : ℕ := 1) : OpCost := { fieldAdd := n }
def ofMul (n : ℕ := 1) : OpCost := { fieldMul := n }
def ofInv (n : ℕ := 1) : OpCost := { fieldInv := n }
def ofCmp (n : ℕ := 1) : OpCost := { cmp := n }
def ofRead (n : ℕ := 1) : OpCost := { memRead := n }
def ofTrie (n : ℕ := 1) : OpCost := { trieStep := n }

end OpCost

/-- Computable writer monad pairing a value with its exact `OpCost`. -/
structure CostM (α : Type) where
  val  : α
  cost : OpCost
  deriving DecidableEq, Repr

namespace CostM

def pure {α : Type} (a : α) : CostM α := ⟨a, 0⟩

def bind {α β : Type} (m : CostM α) (f : α → CostM β) : CostM β :=
  let r := f m.val
  ⟨r.val, m.cost + r.cost⟩

instance : Monad CostM where
  pure := CostM.pure
  bind := CostM.bind

instance : LawfulMonad CostM := LawfulMonad.mk'
  (id_map := fun x => by cases x; rfl)
  (pure_bind := fun x f => by
    show (⟨(f x).val, 0 + (f x).cost⟩ : CostM _) = f x
    cases f x; simp [OpCost.zero_add])
  (bind_assoc := fun x f g => by
    show (⟨(g (f x.val).val).val, x.cost + (f x.val).cost + (g (f x.val).val).cost⟩ : CostM _) =
      ⟨(g (f x.val).val).val, x.cost + ((f x.val).cost + (g (f x.val).val).cost)⟩
    simp [OpCost.add_assoc])

@[simp] theorem pure_val {α : Type} (a : α) : (Pure.pure a : CostM α).val = a := rfl
@[simp] theorem pure_cost {α : Type} (a : α) : (Pure.pure a : CostM α).cost = 0 := rfl
@[simp] theorem mk_pure_val {α : Type} (a : α) : (CostM.pure a).val = a := rfl
@[simp] theorem mk_pure_cost {α : Type} (a : α) : (CostM.pure a).cost = 0 := rfl
@[simp] theorem bind_val {α β : Type} (m : CostM α) (f : α → CostM β) :
    (m >>= f).val = (f m.val).val := rfl
@[simp] theorem bind_cost {α β : Type} (m : CostM α) (f : α → CostM β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl
@[simp] theorem map_val {α β : Type} (f : α → β) (m : CostM α) :
    (f <$> m).val = f m.val := rfl
@[simp] theorem map_cost {α β : Type} (f : α → β) (m : CostM α) :
    (f <$> m).cost = m.cost := by
  show m.cost + 0 = m.cost
  exact OpCost.add_zero _

/-- Primitive charging steps. -/
def tick (c : OpCost) : CostM Unit := ⟨(), c⟩
def tickAdd (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofAdd n⟩
def tickMul (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofMul n⟩
def tickInv (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofInv n⟩
def tickCmp (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofCmp n⟩
def tickRead (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofRead n⟩
def tickTrie (n : ℕ := 1) : CostM Unit := ⟨(), OpCost.ofTrie n⟩

/-- Metered base-field `M = ZMod (2^31 - 1)` operations. -/
def mAdd (a b : M) : CostM M := ⟨a + b, OpCost.ofAdd 1⟩
def mSub (a b : M) : CostM M := ⟨a - b, OpCost.ofAdd 1⟩
def mNeg (a : M) : CostM M := ⟨-a, OpCost.ofAdd 1⟩
def mMul (a b : M) : CostM M := ⟨a * b, OpCost.ofMul 1⟩
def mInv (a : M) : CostM M := ⟨a⁻¹, OpCost.ofInv 1⟩
def mEq (a b : M) : CostM Bool := ⟨decide (a = b), OpCost.ofCmp 1⟩
def mNeZero (a : M) : CostM Bool := ⟨decide (a ≠ 0), OpCost.ofCmp 1⟩

/-- Metered memory / table read. -/
def readAt {I α : Type} (f : I → α) (i : I) : CostM α :=
  ⟨f i, OpCost.ofRead 1⟩

/-- Metered `a^5` via square-square-mul (`3` base-field multiplications). -/
def mPow5 (a : M) : CostM M := do
  let a2 ← mMul a a
  let a4 ← mMul a2 a2
  mMul a4 a

theorem mPow5_val (a : M) : (mPow5 a).val = a ^ 5 := by
  simp [mPow5, mMul]; ring

theorem mPow5_cost (a : M) : (mPow5 a).cost = OpCost.ofMul 3 := by
  ext <;> simp [mPow5, mMul, OpCost.ofMul]

/-- Metered circle doubling map `D₂(x) = 2x^2 - 1` (`1` mul + `2` adds/subs). -/
def mDouble (x : M) : CostM M := do
  let x2 ← mMul x x
  let d ← mAdd x2 x2
  mSub d 1

theorem mDouble_val (x : M) : (mDouble x).val = 2 * x ^ 2 - 1 := by
  simp [mDouble, mMul, mAdd, mSub]; ring

theorem mDouble_cost (x : M) :
    (mDouble x).cost = ⟨2, 1, 0, 0, 0, 0⟩ := by
  ext <;> simp [mDouble, mMul, mAdd, mSub, OpCost.ofAdd, OpCost.ofMul]

/-- Exact finite sum of `OpCost` over `Fin n`, tail-recursively executable. -/
def sumFin {n : ℕ} (g : Fin n → OpCost) : OpCost :=
  Fin.foldl n (fun acc i => acc + g i) 0

private theorem sumFin_aux {n : ℕ} (acc : OpCost) (g : Fin n → OpCost) :
    Fin.foldl n (fun a i => a + g i) acc = acc + sumFin g := by
  induction n generalizing acc with
  | zero => simp [sumFin, OpCost.add_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, sumFin, Fin.foldl_succ, ih, ih]
    simp [OpCost.zero_add, OpCost.add_assoc]

theorem sumFin_succ {n : ℕ} (g : Fin (n + 1) → OpCost) :
    sumFin g = g 0 + sumFin (fun i : Fin n => g i.succ) := by
  rw [sumFin, Fin.foldl_succ, OpCost.zero_add, sumFin_aux]

theorem sumFin_zero (g : Fin 0 → OpCost) : sumFin g = 0 := rfl

theorem sumFin_const (n : ℕ) (c : OpCost) :
    sumFin (fun _ : Fin n => c) = n • c := by
  induction n with
  | zero => simp [sumFin_zero, OpCost.zero_smul]
  | succ n ih =>
    rw [sumFin_succ, ih, OpCost.succ_smul, OpCost.add_comm]

theorem sumFin_le {n : ℕ} {g h : Fin n → OpCost} (hle : ∀ i, g i ≤ h i) :
    sumFin g ≤ sumFin h := by
  induction n with
  | zero => exact OpCost.le_refl _
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ]
    exact OpCost.add_le_add (hle 0) (ih fun i => hle i.succ)

theorem sumFin_le_const {n : ℕ} {g : Fin n → OpCost} {c : OpCost}
    (hle : ∀ i, g i ≤ c) : sumFin g ≤ n • c :=
  (sumFin_le hle).trans_eq (sumFin_const n c)

theorem sumFin_add {n : ℕ} (g h : Fin n → OpCost) :
    sumFin (fun i => g i + h i) = sumFin g + sumFin h := by
  induction n with
  | zero => simp [sumFin_zero, OpCost.add_zero]
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]
    ext <;> simp <;> omega

/-- Materialise a `Fin n`-indexed table of `CostM` computations in an `Array`,
accumulating the exact sum of costs across all `n` entries. -/
def tabM {n : ℕ} {α : Type} (f : Fin n → CostM α) : CostM (Fin n → α) :=
  let arr := Array.ofFn f
  ⟨fun i : Fin n => (arr[i.val]'(by simp [arr])).val,
   sumFin (fun i : Fin n => (arr[i.val]'(by simp [arr])).cost)⟩

theorem tabM_val {n : ℕ} {α : Type} (f : Fin n → CostM α) :
    (tabM f).val = fun i => (f i).val := by
  funext i; simp [tabM]

theorem tabM_cost {n : ℕ} {α : Type} (f : Fin n → CostM α) :
    (tabM f).cost = sumFin (fun i => (f i).cost) := by
  simp [tabM]

/-- Materialise a 2D `Fin n × Fin m` grid in nested arrays and sum all costs. -/
def gridM {n m : ℕ} {α : Type} (f : Fin n × Fin m → CostM α) :
    CostM (Fin n × Fin m → α) := do
  let rows ← tabM fun i : Fin n => tabM fun j : Fin m => f (i, j)
  return fun ij => rows ij.1 ij.2

theorem gridM_val {n m : ℕ} {α : Type} (f : Fin n × Fin m → CostM α) :
    (gridM f).val = fun ij => (f ij).val := by
  funext ⟨i, j⟩
  simp [gridM, tabM_val]

theorem gridM_cost {n m : ℕ} {α : Type} (f : Fin n × Fin m → CostM α) :
    (gridM f).cost = sumFin (fun i : Fin n => sumFin (fun j : Fin m => (f (i, j)).cost)) := by
  simp [gridM, tabM_cost]

theorem gridM_cost_le_const {n m : ℕ} {α : Type} (f : Fin n × Fin m → CostM α)
    {c : OpCost} (hle : ∀ ij, (f ij).cost ≤ c) :
    (gridM f).cost ≤ (n * m) • c := by
  rw [gridM_cost, OpCost.mul_smul]
  exact sumFin_le_const fun i => sumFin_le_const fun j => hle (i, j)

/-- Metered fold over a `List`. -/
def foldListM {α β : Type} (f : β → α → CostM β) (init : β) : List α → CostM β
  | [] => CostM.pure init
  | x :: xs => do
    let acc ← f init x
    foldListM f acc xs

theorem foldListM_cost_le {α β : Type} (f : β → α → CostM β) (init : β) (l : List α)
    {c : OpCost} (hle : ∀ b x, (f b x).cost ≤ c) :
    (foldListM f init l).cost ≤ l.length • c := by
  induction l generalizing init with
  | nil => simp [foldListM, OpCost.zero_smul]; exact OpCost.le_refl _
  | cons x xs ih =>
    simp only [foldListM, bind_cost, List.length_cons, OpCost.succ_smul]
    rw [OpCost.add_comm (xs.length • c) c]
    exact OpCost.add_le_add (hle init x) (ih (f init x).val)

/-- Metered linear search on a list, matching `List.find?` and charging every
predicate evaluation. -/
def findM {α : Type} (p : α → CostM Bool) : List α → CostM (Option α)
  | [] => CostM.pure none
  | x :: xs => do
    let b ← p x
    if b then CostM.pure (some x) else findM p xs

theorem findM_val {α : Type} (p : α → CostM Bool) (l : List α) :
    (findM p l).val = l.find? (fun x => (p x).val) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [findM, bind_val, List.find?_cons]
    cases (p x).val <;> simp [ih]

theorem findM_cost_le {α : Type} (p : α → CostM Bool) (l : List α)
    {c : OpCost} (hle : ∀ x, (p x).cost ≤ c) :
    (findM p l).cost ≤ l.length • c := by
  induction l with
  | nil => simp [findM, OpCost.zero_smul]; exact OpCost.le_refl _
  | cons x xs ih =>
    simp only [findM, bind_cost, List.length_cons, OpCost.succ_smul]
    rw [OpCost.add_comm (xs.length • c) c]
    cases (p x).val
    · exact OpCost.add_le_add (hle x) ih
    · exact OpCost.add_le_add (hle x) (OpCost.zero_le _)

/-- Metered filter-and-take with early stop once `k` items are collected.
Charges every predicate evaluation and each remaining-quota comparison (`cmp`). -/
def filterTakeAux {α : Type} (p : α → CostM Bool) :
    ℕ → List α → List α → CostM (List α)
  | 0, _, acc => do
    tickCmp 1
    CostM.pure acc.reverse
  | _ + 1, [], acc => do
    tickCmp 1
    CostM.pure acc.reverse
  | k + 1, x :: xs, acc => do
    tickCmp 1
    let ok ← p x
    if ok then
      filterTakeAux p k xs (x :: acc)
    else
      filterTakeAux p (k + 1) xs acc

def filterTakeM {α : Type} (p : α → CostM Bool) (k : ℕ) (l : List α) : CostM (List α) :=
  filterTakeAux p k l []

private theorem filterTakeAux_val {α : Type} (p : α → CostM Bool)
    (k : ℕ) (l acc : List α) :
    (filterTakeAux p k l acc).val =
      acc.reverse ++ (l.filter (fun x => (p x).val)).take k := by
  induction l generalizing k acc with
  | nil =>
    cases k <;> simp [filterTakeAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [filterTakeAux]
    | succ k =>
      simp only [filterTakeAux, bind_val, List.filter_cons]
      cases (p x).val
      · simp [ih]
      · simp [ih, List.append_assoc]

theorem filterTakeM_val {α : Type} (p : α → CostM Bool) (k : ℕ) (l : List α) :
    (filterTakeM p k l).val = (l.filter (fun x => (p x).val)).take k := by
  simp [filterTakeM, filterTakeAux_val]

private theorem filterTakeAux_cost_le {α : Type} (p : α → CostM Bool)
    (k : ℕ) (l acc : List α) {c : OpCost} (hle : ∀ x, (p x).cost ≤ c) :
    (filterTakeAux p k l acc).cost ≤ l.length • (OpCost.ofCmp 1 + c) + OpCost.ofCmp 1 := by
  induction l generalizing k acc with
  | nil =>
    cases k <;> simp [filterTakeAux, tickCmp, OpCost.zero_smul, OpCost.zero_add, OpCost.add_zero] <;>
      exact OpCost.le_refl _
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [filterTakeAux, tickCmp, bind_cost, mk_pure_cost, OpCost.add_zero, List.length_cons]
      have h0 : (0 : OpCost) ≤ (xs.length + 1) • (OpCost.ofCmp 1 + c) := OpCost.zero_le _
      simpa [OpCost.zero_add] using OpCost.add_le_add h0 (OpCost.le_refl (OpCost.ofCmp 1))
    | succ k =>
      simp only [filterTakeAux, tickCmp, bind_cost, List.length_cons, OpCost.succ_smul]
      have hstep :
          OpCost.ofCmp 1 + ((p x).cost +
            (if (p x).val = true then filterTakeAux p k xs (x :: acc)
             else filterTakeAux p (k + 1) xs acc).cost) ≤
          (OpCost.ofCmp 1 + c) + (xs.length • (OpCost.ofCmp 1 + c) + OpCost.ofCmp 1) := by
        rw [← OpCost.add_assoc]
        apply OpCost.add_le_add (OpCost.add_le_add (OpCost.le_refl _) (hle x))
        split
        · exact ih k (x :: acc)
        · exact ih (k + 1) acc
      refine OpCost.le_trans hstep (OpCost.le_refl _ |>.trans_eq ?_)
      ext <;> simp <;> omega

theorem filterTakeM_cost_le {α : Type} (p : α → CostM Bool) (k : ℕ) (l : List α)
    {c : OpCost} (hle : ∀ x, (p x).cost ≤ c) :
    (filterTakeM p k l).cost ≤ l.length • (OpCost.ofCmp 1 + c) + OpCost.ofCmp 1 :=
  filterTakeAux_cost_le p k l [] hle

end CostM

#print axioms CostM.mPow5_val
#print axioms CostM.mDouble_val
#print axioms CostM.tabM_val
#print axioms CostM.tabM_cost
#print axioms CostM.gridM_val
#print axioms CostM.gridM_cost_le_const
#print axioms CostM.findM_val
#print axioms CostM.findM_cost_le
#print axioms CostM.filterTakeM_val
#print axioms CostM.filterTakeM_cost_le
end V2.Cost
