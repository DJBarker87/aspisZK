import P6.Payment

noncomputable section
namespace V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

abbrev Address := Fin 32 → Fin 256

/-- Public values after canonical field decoding. The live and candidate
tree indices have separate representations before validation. -/
structure Public extends Statement where
  pool : Address
  domain : Address
  payout : Address
  destination : Address
  livePool : Address
  liveDomain : Address
  sequenceNumber : ℕ
  next : ℕ
  current : Digest

def emptyAt (j : ℕ) : Digest :=
  fun k => (((emptyRoots[j]?.getD [])[k.val]?.getD 0 : ℕ) : M)

def canonicalTree (n : ℕ) (root : Digest) (front : ℕ → Digest) :=
  n ≤ 2^20 ∧ (n = 0 → root = emptyAt 20) ∧
  ∀ j < 20, n.testBit j = false → front j = emptyAt j

variable (u : Public)

def paymentValid : Prop :=
  u.pool ≠ 0 ∧ u.domain ≠ 0 ∧ u.fee.val < 2^30 ∧ (u.fee = 0 ↔ u.payout = 0) ∧
  (u.transfer = false → 0 < u.amount.val ∧ u.amount.val < 2^30 ∧ u.destination ≠ 0)

def transitionValid : Prop :=
  u.livePool = u.pool ∧ u.liveDomain = u.domain ∧ u.sequenceNumber = u.appendIndex ∧
  u.appendIndex < 2^20 ∧ u.next = u.appendIndex + 1 ∧
  ∀ j < 20, j ≠ carry u.toStatement →
    u.after j = if j < carry u.toStatement ∨ u.appendIndex.testBit j = false
      then emptyAt j else u.frontier j

def validPublic : Prop :=
  paymentValid u ∧ transitionValid u ∧ canonicalTree u.appendIndex u.current u.frontier ∧
  canonicalTree u.next u.nextRoot u.after

def validate : Option Statement := if validPublic u then some u.toStatement else none

theorem validated (s : Statement) :
    validate u = some s ↔ validPublic u ∧ u.toStatement = s := by
  unfold validate
  split <;> simp_all only [Option.some.injEq, true_and, false_and, reduceCtorEq]

theorem withdrawal {s : Statement} (h : validate u = some s) (hw : s.transfer = false) :
    0 < s.amount.val ∧ s.amount.val < 2^30 ∧ u.destination ≠ 0 ∧
    s.appendIndex < 2^20 ∧ u.next = s.appendIndex+1 := by
  obtain ⟨⟨pay,step,_⟩,rfl⟩ := (validated u s).mp h
  obtain ⟨a,b,c⟩ := pay.2.2.2.2 hw
  exact ⟨a,b,c,step.2.2.2.1,step.2.2.2.2.1⟩

theorem frontier {s : Statement} (h : validate u = some s) (digest : Digest)
    (atCarry : carry s < 20 → s.after (carry s) = digest) (j : ℕ) (lt : j < 20) :
    s.after j = if j = carry s then digest else
      if j < carry s ∨ s.appendIndex.testBit j = false then emptyAt j else s.frontier j := by
  obtain ⟨⟨_,step,_⟩,rfl⟩ := (validated u s).mp h
  split
  · subst j
    exact atCarry lt
  · exact step.2.2.2.2.2 j lt (by assumption)

theorem noWrap {a b d : M} (ha : a.val < 2^30) (hb : b.val < 2^30)
    (eq : algebraMap M F d - algebraMap M F a - algebraMap M F b = 0) :
    d.val = a.val + b.val := by
  have e : d = a + b := (algebraMap M F).injective (by
    rw [map_add]; linear_combination eq)
  rw [e,ZMod.val_add,Nat.mod_eq_of_lt (by unfold p at *; omega)]

/-- The two intermediate sums fit separately even at maximal fees. -/
theorem conservationNat {s : Statement} (h : validate u = some s)
    {input paid change rest : M} (hp : paid.val < 2^30)
    (hc : change.val < 2^30) (hr : rest.val < 2^30)
    (row : conservation s
      (fun i => algebraMap M F (if i = 0 then input else if i = 1 then paid else rest))
      (fun i => algebraMap M F (if i = 0 then rest else change)) 33 = 0)
    (next : conservation s
      (fun i => algebraMap M F (if i = 0 then input else if i = 1 then paid else rest))
      (fun i => algebraMap M F (if i = 0 then rest else change)) 34 = 0) :
    input.val = paid.val + change.val + s.fee.val := by
  obtain ⟨hv,rfl⟩ := (validated u s).mp h
  rw [noWrap (d := input) hp hr row, noWrap (d := rest) hc hv.1.2.2.1 next, add_assoc]

#print axioms validated
#print axioms withdrawal
#print axioms frontier
#print axioms noWrap
#print axioms conservationNat
end V2.Sound.IOP.Payment
