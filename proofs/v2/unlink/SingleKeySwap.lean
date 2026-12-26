import unlink.Bound

/-!
# Single-Key Three-Transfer Swap Example (`a = 1`, `n = 3`)

Instantiates the unified D1 unlinkability theorem directly for the **real V2
single-key wallet** (`a = 1`, one static `nk` and public `owner_key = v (.inl 0)`
reused on both `AS2D` v2 deposits, all three spends, and all three change notes,
matching `note_format_v2.rs`, `browser_flow_v2.rs`, and `flow-worker.js`).

Setup:
* One single account (`0 : Fin 1`, static public `owner_key = v (.inl 0)`) makes
  two `AS2D` v2 deposits of `5` units (`dep 0` and `dep 1`).
* Three transfers each pay the same adversarial recipient `pk` `1` unit with
  fee `0`, returning all positive change back to the same static `owner_key`.
* Spend `0` consumes `dep 0` (`5 → 1 + 4`).
* On all non-colliding deposit salts (`depositSalt o.left ≠ depositSalt o.right`):
  - World `false`: Spend `1` consumes `dep 1` (`5 → 1 + 4`) and Spend `2`
    consumes Spend `0`'s change (`4 → 1 + 3`).
  - World `true`: Spend `1` consumes Spend `0`'s change (`4 → 1 + 3`) and
    Spend `2` consumes `dep 1` (`5 → 1 + 4`).
* On the `1 / p^10` degenerate event where `depositSalt o.left = depositSalt o.right`,
  both worlds follow the identical valid chain `(dep 0, chg 0, chg 1)` so
  `Routing.distinctPublicSalt` holds unconditionally on every `(v, o)`.

Even though the recipient knows the sender's static `owner_key` (visible on
both `AS2D` deposits), sees both deposit commitments, all three recipient
commitments, all three recipient salts, and makes `q` further adaptive oracle
queries, `singleKeySwapBound` proves distinguishing gap at most
`singleKeyLoss 3 (q + 31) = (32 * q + 993) / p^6` under D1.
-/

noncomputable section
namespace V2Model.FG.Unlink.SingleKeySwap
open V2.Sound Chain Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Two `AS2D` v2 deposits of five units at leaf indices `0` and `1` of lane `0`,
both owned by the SAME single static account `0 : Fin 1`. -/
def dep (i : Fin (2 ^ 20)) : W := as2d (n := 3) ⟨0, i, 1, fun _ => 0, 0⟩

/-- Every change note returns to the account's SAME static `owner_key = v (.inl 0)`. -/
def first (v : PubView 3 1) (i : Fin 3) : W :=
  note (v (.inl 0)) (v (.inr (i, .change))).2.2.1

structure Report where
  left : W
  right : W
  bases : Fin 3 → W
  decision : Fin 3 × Tail
  rows : List (Row W)

abbrev Observer := PubView 3 1 → W → W → W → W → W → Dialog 3

variable (pk : Visible) (see : Observer)

/-- Log both `AS2D` deposits (both under the same static `owner_key = v (.inl 0)`)
and all three recipient commitments. -/
def publicCalls (v : PubView 3 1) (π : Oracle) : Dialog 3 :=
  publish (v (.inl 0)) (depositSalt (π (dep 0))) 5 1 fun a =>
  publish (v (.inl 0)) (depositSalt (π (dep 1))) 5 1 fun b =>
  publish pk (receivedSalt v 0) 1 1 fun x =>
  publish pk (receivedSalt v 1) 1 1 fun y =>
  publish pk (receivedSalt v 2) 1 1 fun z => see v a b x y z

def report (v : PubView 3 1) (π : Oracle) : Report :=
  let d := exchange π (publicCalls pk see v π)
  ⟨π (dep 0), π (dep 1), fun i => π (first v i), d.1,
    (dep 0, π (dep 0)) :: (dep 1, π (dep 1)) ::
    ((List.finRange 3).map (fun i => (first v i, π (first v i))) ++ d.2)⟩

def reader : Reader 3 1 Report where
  play := report pk see
  log := Report.rows
  recorded v π e he := by
    rcases List.mem_cons.mp he with rfl | hm
    · rfl
    rcases List.mem_cons.mp hm with rfl | hs
    · rfl
    rcases List.mem_append.mp hs with base | tail
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp base
      rfl
    · exact recorded π _ e tail
  stable v π ρ h := by
    have l : ρ (dep 0) = π (dep 0) := h _ List.mem_cons_self
    have r : ρ (dep 1) = π (dep 1) := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have b (i) : ρ (first v i) = π (first v i) :=
      h (first v i, π (first v i)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, by simp, rfl⟩)))))
    have e : publicCalls pk see v ρ = publicCalls pk see v π := by
      unfold publicCalls
      rw [l, r]
    have ok := stable π ρ (publicCalls pk see v π) (fun z hz => h z
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hz)))))
    simp only [report, e, ok, b, l, r]

private def finVal (k : ℕ) (hk : k < 2 ^ 30) : Fin (2 ^ 30) := ⟨k, hk⟩

/-- Distinct-salt branch (`depositSalt o.left ≠ depositSalt o.right`):
World `false` spends `(dep 0, dep 1, chg 0)`; World `true` spends `(dep 0, chg 0, dep 1)`.
ALL three spends and ALL three change notes reuse account `0 : Fin 1`! -/
def swapRouting (swap : Bool) (o : Report)
    (hne : depositSalt o.left ≠ depositSalt o.right) : Routing 3 1 where
  ownerAt _ := 0
  changeOwner _ := 0
  source i :=
    if i = 0 then .inl (depositSalt o.left)
    else if (i = 1) ≠ swap then .inl (depositSalt o.right)
    else .inr 0
  past i j h := by
    fin_cases i <;> cases swap <;> simp at h
    all_goals (subst h; decide)
  inVal i :=
    if i = 0 then finVal 5 (by norm_num)
    else if (i = 1) ≠ swap then finVal 5 (by norm_num)
    else finVal 4 (by norm_num)
  outVal _ := finVal 1 (by norm_num)
  chgVal i :=
    if i = 0 then finVal 4 (by norm_num)
    else if (i = 1) ≠ swap then finVal 4 (by norm_num)
    else finVal 3 (by norm_num)
  feeVal _ := finVal 0 (by norm_num)
  posInput i := by fin_cases i <;> cases swap <;> simp [finVal]
  balanceEq i := by fin_cases i <;> cases swap <;> simp [finVal]
  valueHop i j h := by
    fin_cases i <;> cases swap <;> simp at h
    all_goals cases h; rfl
  ownerHop _ _ _ := rfl
  noDoubleChange i j k hi hj := by
    fin_cases i <;> fin_cases j <;> cases swap <;> simp at hi hj ⊢
  distinctPublicSalt i j s₁ s₂ _ hi hj heq := by
    fin_cases i <;> fin_cases j <;> cases swap <;> simp at hi hj
    all_goals first | rfl | exact (hne (hi.trans (heq.trans hj.symm))).elim
                    | exact (hne (hj.trans (heq.symm.trans hi.symm))).elim

/-- Fallback UTXO-valid single-key chain on the `1 / p^10` colliding-deposit edge case. -/
def chainRouting (o : Report) : Routing 3 1 where
  ownerAt _ := 0
  changeOwner _ := 0
  source i := if i = 0 then .inl (depositSalt o.left) else if i = 1 then .inr 0 else .inr 1
  past i j h := by fin_cases i <;> simp at h <;> (subst h; decide)
  inVal i := if i = 0 then finVal 5 (by norm_num) else if i = 1 then finVal 4 (by norm_num) else finVal 3 (by norm_num)
  outVal _ := finVal 1 (by norm_num)
  chgVal i := if i = 0 then finVal 4 (by norm_num) else if i = 1 then finVal 3 (by norm_num) else finVal 2 (by norm_num)
  feeVal _ := finVal 0 (by norm_num)
  posInput i := by fin_cases i <;> simp [finVal]
  balanceEq i := by fin_cases i <;> simp [finVal]
  valueHop i j h := by fin_cases i <;> simp at h <;> cases h <;> rfl
  ownerHop _ _ _ := rfl
  noDoubleChange i j k hi hj := by
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    all_goals (subst hi; cases hj)
  distinctPublicSalt i j _ _ _ hi hj _ := by
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

def routing (swap : Bool) (o : Report) : Routing 3 1 :=
  if h : depositSalt o.left ≠ depositSalt o.right then swapRouting swap o h else chainRouting o

def plan (swap : Bool) : Plan (reader pk see) where
  suffix _ := 0
  route _ := routing swap
  base _ o := o.bases
  asset _ _ _ := 1
  before v w π i _ := by
    change (routing swap (report pk see v π)).ownerAt i =
             (routing swap (report pk see w π)).ownerAt i ∧
           (routing swap (report pk see v π)).source i =
             (routing swap (report pk see w π)).source i
    by_cases h : depositSalt (π (dep 0)) ≠ depositSalt (π (dep 1))
    · simp [routing, report, h, swapRouting]
    · simp [routing, report, h, chainRouting]
  output v w π i prev := by
    refine ⟨?_, rfl, ?_⟩
    · change π (first v i) = π (first w i)
      rw [first, first, prev (.inr (i, .change)) (by simp [pubOrder]),
        prev (.inl 0) (by simp [pubOrder])]
    · change (routing swap (report pk see v π)).amount i =
             (routing swap (report pk see w π)).amount i
      by_cases h : depositSalt (π (dep 0)) ≠ depositSalt (π (dep 1))
      · simp [routing, report, h, swapRouting, Routing.amount]
      · simp [routing, report, h, chainRouting, Routing.amount]

/-- On every non-colliding deposit pair, the two single-key worlds genuinely
swap which spend consumes `dep 1` vs Spend `0`'s change and swap the hidden
change values (`4` vs `3`), while every spend uses account `0`. -/
theorem different (o : Report) (hne : depositSalt o.left ≠ depositSalt o.right) :
    (routing false o).ownerAt 0 = 0 ∧
    (routing false o).ownerAt 1 = 0 ∧
    (routing false o).ownerAt 2 = 0 ∧
    (routing false o).source 1 = .inl (depositSalt o.right) ∧
    (routing true o).source 1 = .inr 0 ∧
    (routing false o).amount 1 = 4 ∧
    (routing true o).amount 1 = 3 := by
  simp [routing, hne, swapRouting, Routing.amount, finVal]

/-- Single-key three-transfer D1 unlinkability bound:
`16` private calls (`1 + 5*3`) + `15` fixed public calls + `q` adaptive queries
= `q + 31` units, yielding `singleKeyLoss 3 (q + 31) = (32 * q + 993) / p^6`. -/
theorem singleKeySwapBound (q : ℕ) (small : q + 31 < 2 ^ 128)
    (limit : ∀ v a b x y z π, (exchange π (see v a b x y z)).2.length ≤ q)
    (E : PubView 3 1 → Report → Prop) :
    |accept (plan pk see false) E - accept (plan pk see true) E| ≤
      singleKeyLoss 3 (q + 31) := by
  apply singleKeyMatching (k := 0)
  refine ⟨fun _ _ => ⟨[], [], []⟩, ?_, small⟩
  intro v π
  have count : (exchange π (publicCalls pk see v π)).2.length ≤ q + 10 := by
    simp only [publicCalls, publish, exchange, List.length_cons]
    exact Nat.add_le_add_right (limit _ _ _ _ _ _ _) 10
  have length : (report pk see v π).rows.length =
      (exchange π (publicCalls pk see v π)).2.length + 5 := by
    simp [report]
    omega
  change cost (reader pk see) (report pk see v π) _ ≤ _
  simp [cost, reader, Work.Receipt.total, Work.charge, Work.price, List.map_const', length]
  omega

#print axioms reader
#print axioms different
#print axioms singleKeySwapBound
end V2Model.FG.Unlink.SingleKeySwap
