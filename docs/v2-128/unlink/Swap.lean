import unlink.Bound

/-!
# Three-Transfer Fresh-Key Swap Example (Full UTXO-Valid `Plan`)

Upgrades the original `Swap.lean` three-transfer example (`n = 3`, `a = 3`
fresh key slots) to satisfy every UTXO validity invariant of `Routing 3 3`
(value conservation `5 = 1 + 4 + 0` and `4 = 1 + 3 + 0`, positive inputs,
hop value/owner consistency, no double-spends, and distinct public salts).

-/

noncomputable section
namespace V2Model.FG.Unlink.Swap
open V2.Sound Chain Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Two deposits of five units at leaf indices `0` and `1` of lane `0`. -/
def dep (i : Fin (2 ^ 20)) : W := as2d (n := 3) ⟨0, i, 1, fun _ => 0, 0⟩

def first (v : PubView 3 3) (i : Fin 3) : W :=
  note (if i = 0 then v (.inl 2) else 0) (v (.inr (i, .change))).2.2.1

structure Report where
  left : W
  right : W
  bases : Fin 3 → W
  decision : Fin 3 × Tail
  rows : List (Row W)

abbrev Observer := PubView 3 3 → W → W → W → W → W → Dialog 3

variable (pk : Visible) (see : Observer)

/-- Log both deposit commitments and all three recipient commitments.
The reader sees all recipient salts before choosing further requests. -/
def publicCalls (v : PubView 3 3) (π : Oracle) : Dialog 3 :=
  publish (v (.inl 0)) (depositSalt (π (dep 0))) 5 1 fun a =>
  publish (v (.inl 1)) (depositSalt (π (dep 1))) 5 1 fun b =>
  publish pk (receivedSalt v 0) 1 1 fun x =>
  publish pk (receivedSalt v 1) 1 1 fun y =>
  publish pk (receivedSalt v 2) 1 1 fun z => see v a b x y z

def report (v : PubView 3 3) (π : Oracle) : Report :=
  let d := exchange π (publicCalls pk see v π)
  ⟨π (dep 0), π (dep 1), fun i => π (first v i), d.1,
    (dep 0, π (dep 0)) :: (dep 1, π (dep 1)) ::
    ((List.finRange 3).map (fun i => (first v i, π (first v i))) ++ d.2)⟩

def reader : Reader 3 3 Report where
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

def keyOrder (swap : Bool) : Equiv.Perm (Fin 3) :=
  if swap then Equiv.swap 1 2 else Equiv.refl _

private def finVal (k : ℕ) (hk : k < 2 ^ 30) : Fin (2 ^ 30) := ⟨k, hk⟩

/-- UTXO-valid routing for the three-transfer fresh-key swap. -/
def routing (swap : Bool) (o : Report) : Routing 3 3 where
  ownerAt := keyOrder swap
  changeOwner i := if i = 0 then 2 else keyOrder swap i
  source i := if i = 0 then .inl (depositSalt o.left)
    else if keyOrder swap i = 1 then .inl (depositSalt o.right) else .inr 0
  past i j h := by
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases h; omega
  inVal i := if keyOrder swap i = 2 then finVal 4 (by norm_num) else finVal 5 (by norm_num)
  outVal _ := finVal 1 (by norm_num)
  chgVal i := if keyOrder swap i = 2 then finVal 3 (by norm_num) else finVal 4 (by norm_num)
  feeVal _ := finVal 0 (by norm_num)
  posInput i := by
    split <;> simp [finVal]
  balanceEq i := by
    split <;> simp [finVal]
  valueHop i j h := by
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        have h0 : keyOrder swap 0 = 0 := by cases swap <;> decide
        have hne0 : keyOrder swap i ≠ 0 := by
          intro heq
          have hi0 : i = 0 := (keyOrder swap).injective (heq.trans h0.symm)
          contradiction
        have hi2 : keyOrder swap i = 2 := by
          have : (keyOrder swap i).val < 3 := (keyOrder swap i).isLt
          have h1 : (keyOrder swap i).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have h2 : (keyOrder swap i).val ≠ 1 := fun hv => by
            have : keyOrder swap i = 1 := Fin.ext hv
            contradiction
          exact Fin.ext (by omega)
        simp [hi2, h0]
  ownerHop i j h := by
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        have h0 : keyOrder swap 0 = 0 := by cases swap <;> decide
        have hne0 : keyOrder swap i ≠ 0 := by
          intro heq
          have hi0 : i = 0 := (keyOrder swap).injective (heq.trans h0.symm)
          contradiction
        have hi2 : keyOrder swap i = 2 := by
          have : (keyOrder swap i).val < 3 := (keyOrder swap i).isLt
          have h1 : (keyOrder swap i).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have h2 : (keyOrder swap i).val ≠ 1 := fun hv => by
            have : keyOrder swap i = 1 := Fin.ext hv
            contradiction
          exact Fin.ext (by omega)
        simp [hi2]
  noDoubleChange i j k hi hj := by
    cases swap <;> fin_cases i <;> fin_cases j <;> simp [keyOrder] at hi hj ⊢
  distinctPublicSalt i j _ _ hown _ _ _ :=
    (keyOrder swap).injective hown

def plan (swap : Bool) : Plan (reader pk see) where
  suffix _ := 0
  route _ := routing swap
  base _ o := o.bases
  asset _ _ _ := 1
  before _ _ _ _ _ := ⟨rfl, rfl⟩
  output v w π i prev := by
    refine ⟨?_, rfl, rfl⟩
    change π (first v i) = π (first w i)
    rw [first, first, prev (.inr (i, .change)) (by simp [pubOrder]),
      prev (.inl 2) (by simp [pubOrder])]

theorem different (o : Report) :
    (routing false o).source 1 = .inl (depositSalt o.right) ∧
    (routing true o).source 1 = .inr 0 ∧
    (routing false o).amount 1 = 4 ∧ (routing true o).amount 1 = 3 := by
  simp [routing, Routing.amount, keyOrder, finVal]

theorem swapBound (q : ℕ) (small : q + 33 < 2 ^ 128)
    (limit : ∀ v a b x y z π, (exchange π (see v a b x y z)).2.length ≤ q)
    (E : PubView 3 3 → Report → Prop) :
    |accept (plan pk see false) E - accept (plan pk see true) E| ≤ loss 3 (q + 33) := by
  apply matching (k := 0)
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
#print axioms swapBound
end V2Model.FG.Unlink.Swap
