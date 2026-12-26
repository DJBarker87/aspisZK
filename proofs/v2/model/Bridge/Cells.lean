import model.NoDuplicateNotes
import P7.Spend

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


/- Pure model version of the cell and pinning lemmas in funds3/AirToSpend24.
The translated pool and prover are separate Lean environments. -/
abbrev State24 := Fin 24 → M
abbrev liftM24Hom := algebraMap M F
def liftM24 (x : M24) := liftM24Hom x
theorem liftM24_injective : Function.Injective liftM24 := (algebraMap M F).injective

/-- Base-field cell value `M24` at logical row `r` and column `j` of a witness `a : Witness M`. -/
noncomputable def cellM (a : Witness M) (r j : Nat) : M24 :=
  a ⟨j % 27, by omega⟩ (number.symm ⟨r % 1024, by omega⟩)

/-- 24-lane state over `M24` read from row `r` of witness `a`. -/
noncomputable def rowState (a : Witness M) (r : Nat) : State24 :=
  fun i => cellM a r i.val

/-- 10-limb digest over `M24` read from row `r` starting at column `start`. -/
noncomputable def rowDigest (a : Witness M) (r start : Nat) : Digest24 :=
  fun i => cellM a r (start + i.val)

theorem geom_b_eq_algebraMap (D : Geometry M F G) :
    D.b = algebraMap M F := by
  apply RingHom.ext
  intro x
  conv => lhs; rw [← ZMod.natCast_zmod_val x, map_natCast]
  conv => rhs; rw [← ZMod.natCast_zmod_val x, map_natCast]

/-- Every cell of `ordered D a` equals `liftM24 (cellM a r j)`. -/
theorem cell_ordered_eq_lift (D : Geometry M F G) (a : Witness M) (r j : Nat) :
    cell (ordered D a) r j = liftM24 (cellM a r j) := by
  unfold cell ordered cellM liftM24 liftM24Hom
  rw [Equiv.symm_apply_apply, geom_b_eq_algebraMap]


theorem connectedM {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (i : Link) (on : enabled s i = true)
    (k : Nat) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :
    cellM a (edge i).src.r ((edge i).src.start + k) =
    cellM a (edge i).dst.r ((edge i).dst.start + k) := by
  have hF := connected s (ordered D a) i (h.2 i) on k hs hd
  rw [cell_ordered_eq_lift, cell_ordered_eq_lift] at hF
  exact liftM24_injective hF

theorem liftM24_natCast (n : Nat) : liftM24 (n : M24) = (n : F) := by
  unfold liftM24
  exact map_natCast liftM24Hom n

theorem nat_mem_small (n : Nat) : (n : F) ∈ small :=
  ⟨(n : M), by simp⟩

theorem alg_mem_small (x : M) : algebraMap M F x ∈ small :=
  ⟨x, rfl⟩

theorem occupancy_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
    occupancy s r (cell (ordered D a) r) i ∈ small := by
  have hc := fun col => smallCells D a r col
  unfold occupancy; dsimp only
  split_ifs
  · exact small.mul_mem (hc _) (small.sub_mem (hc _) small.one_mem)
  · exact small.sub_mem (small.mul_mem (hc _) (hc _)) (hc _)
  · exact small.mul_mem (small.sub_mem small.one_mem (hc _)) (hc _)
  · exact small.mul_mem (hc _) (small.sub_mem small.one_mem (hc _))
  · exact small.sub_mem (hc _) small.one_mem
  · exact small.sub_mem (hc _) small.zero_mem
  · exact small.zero_mem

theorem initial_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
    initial s (r / 16) (cell (ordered D a) r) i ∈ small := by
  have hc := fun col => smallCells D a r col
  unfold initial
  by_cases hn : node (r / 16)
  · simp only [hn, ↓reduceIte]
    by_cases h1020 : 10 ≤ i ∧ i < 20
    · simp only [h1020]; exact small.zero_mem
    · simp only [h1020, ↓reduceIte]
      apply small.sub_mem (hc _)
      by_cases h23 : i = 23
      · simp only [h23, ↓reduceIte]; exact nat_mem_small 0x41531005
      · simp only [h23, ↓reduceIte]; exact small.zero_mem
  · simp only [hn, ↓reduceIte]
    by_cases hAct : fixed s (r / 16) ∨ note s (r / 16) ∨ r / 16 = 0 ∨ r / 16 = 25
    · simp only [hAct, ↓reduceIte]
      apply small.sub_mem (hc _)
      by_cases h14 : i = 14
      · simp only [h14, ↓reduceIte]
        split_ifs <;> first | exact nat_mem_small _ | exact small.zero_mem
      · by_cases h15 : i = 15
        · simp only [h15, ↓reduceIte]
          split_ifs <;> first | exact nat_mem_small _ | exact small.zero_mem
        · simp only [h14, h15, ↓reduceIte]; exact small.zero_mem
    · simp only [hAct, ↓reduceIte]; exact small.zero_mem

theorem digests_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r : Nat) (k : Fin 10) :
    digests s r (cell (ordered D a) r) k ∈ small := by
  have hc := fun col => smallCells D a r col
  have hIfDiff : ∀ (P : Prop) [Decidable P] (d : Digest),
      (if P then cell (ordered D a) r k.val - algebraMap M F (d k) else 0) ∈ small := by
    intro P _ d; split_ifs
    · exact small.sub_mem (hc _) (alg_mem_small _)
    · exact small.zero_mem
  unfold digests; dsimp only
  by_cases hl11 : r % 16 = 11
  · simp only [hl11, ↓reduceIte]
    exact small.add_mem (small.add_mem (small.add_mem (small.add_mem (small.add_mem
      (hIfDiff _ _) (hIfDiff _ _)) (hIfDiff _ _)) (hIfDiff _ _)) (hIfDiff _ _)) (hIfDiff _ _)
  · simp only [hl11, ↓reduceIte]
    by_cases hRng : 34 ≤ r / 16 ∧ r / 16 < 54
    · simp only [hRng, and_self, ↓reduceIte]
      by_cases hBit : s.appendIndex.testBit (r / 16 - 34) = true
      · simp only [hBit, ↓reduceIte]; exact hIfDiff _ _
      · simp only [hBit];
        by_cases hl0 : r % 16 = 0
        · simp only [hl0, ↓reduceIte]; exact small.sub_mem (hc _) (nat_mem_small _)
        · simp only [hl0, ↓reduceIte]; exact small.zero_mem
    · simp only [hRng, ↓reduceIte]; exact small.zero_mem

theorem scalar_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
    scalar s r (cell (ordered D a) r) i ∈ small := by
  have hc := fun col => smallCells D a r col
  unfold scalar
  split_ifs <;> first | exact small.sub_mem (hc _) (alg_mem_small _) | exact small.zero_mem

/-- Every lane `i < 96` of `payment s r (v r) (v (r+1)) (v (r ^^^ 12))` lies in `small`. -/
theorem payment_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
    payment s r (cell (ordered D a) r) (cell (ordered D a) (r + 1)) (cell (ordered D a) (r ^^^ 12)) i ∈ small := by
  have hc : ∀ row col, cell (ordered D a) row col ∈ small := fun row col => smallCells D a row col
  unfold payment
  split_ifs
  · exact occupancy_low D a r i
  · exact initial_low D a r i
  · exact small.zero_mem
  · exact hc _ _
  · unfold path
    split_ifs
    · exact small.mul_mem (hc _ _) (small.sub_mem (hc _ _) small.one_mem)
    · exact small.mul_mem (small.sub_mem small.one_mem (hc _ _)) (small.sub_mem (hc _ _) (hc _ _))
    · exact small.mul_mem (hc _ _) (small.sub_mem (hc _ _) (hc _ _))
    · exact small.zero_mem
  · exact small.zero_mem
  · exact amountLow (smallCells D a _) (smallCells D a _) (smallCells D a _) _
  · exact consLow (smallCells D a _) (smallCells D a _) _
  · exact small.zero_mem
  · exact digests_low D a r _
  · exact scalar_low D a r i

/-- Universal unpacker for ANY `payment` constraint lane `i < 96` on ANY row `r < 1024`. -/
theorem payment_zero {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (r : Nat) (hr : r < 1024) (i : Nat) (hi : i < 96) :
    payment s r (cell (ordered D a) r) (cell (ordered D a) (r + 1)) (cell (ordered D a) (r ^^^ 12)) i = 0 := by
  let g := i / 4
  have hg : g < 24 := by omega
  have hPack := packed D a h r hr g hg
  have hUnp := V2.Sound.IOP.Payment.unpack _ g (fun k => payment_low D a r (4 * g + k.val)) hPack ⟨i % 4, by omega⟩
  rwa [show 4 * g + i % 4 = i by omega] at hUnp
theorem xor12_mul16 (b : Nat) : (16 * b) ^^^ 12 = 16 * b + 12 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 4
  · have hDivMod : ∀ (x m : Nat), m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 →
        (16 * b + x) / m % 2 = (x / m) % 2 ∧ (16 * b) / m % 2 = 0 := by
      intro x m hm
      rcases hm with rfl | rfl | rfl | rfl <;> constructor <;> omega
    have hAnd1 : ∀ n : Nat, 1 &&& n = n % 2 := fun n => by rw [Nat.and_comm, Nat.and_one_is_mod]
    have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hiCases with rfl | rfl | rfl | rfl
    · have ⟨h1, h2⟩ := hDivMod 12 1 (Or.inl rfl)
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hAnd1, show (2 : Nat) ^ 0 = 1 by decide, h1, h2]; decide
    · have ⟨h1, h2⟩ := hDivMod 12 2 (Or.inr (Or.inl rfl))
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hAnd1, show (2 : Nat) ^ 1 = 2 by decide, h1, h2]; decide
    · have ⟨h1, h2⟩ := hDivMod 12 4 (Or.inr (Or.inr (Or.inl rfl)))
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hAnd1, show (2 : Nat) ^ 2 = 4 by decide, h1, h2]; decide
    · have ⟨h1, h2⟩ := hDivMod 12 8 (Or.inr (Or.inr (Or.inr rfl)))
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hAnd1, show (2 : Nat) ^ 3 = 8 by decide, h1, h2]; decide
  · have hDiv : ∀ x : Nat, x < 16 → (16 * b + x) / 2 ^ i = (16 * b) / 2 ^ i := by
      intro x hx
      have hi4 : i = 4 + (i - 4) := by omega
      rw [hi4, Nat.pow_add, show 2 ^ 4 = 16 by decide, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_add_div (by decide : 0 < 16), Nat.div_eq_of_lt hx, Nat.add_zero,
          Nat.mul_div_right _ (by decide : 0 < 16)]
    have h12 : (12 : Nat).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hPow : 16 ≤ 2 ^ i := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [h12, Bool.xor_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv 12 (by decide)]

theorem chunk_zero_tail {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (j : Nat)
    (hjLo : chunk s b ≤ j) (hjHi : j < 24) :
    cellM a (16 * b + 12) j = 0 := by
  have hz := payment_zero D a h (16 * b + 12) (by omega) (24 + j) (by omega)
  simp only [payment, show ¬ (24 + j < 24) by omega, show 24 + j < 48 by omega,
    show (16 * b + 12) % 16 = 12 by omega,
    show (16 * b + 12) / 16 = b by omega, show 24 + j - 24 = j by omega,
    hb, hjLo, ↓reduceIte, and_self] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (by rw [hz]; exact (map_zero _).symm)

theorem initial_zero_eq {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (i : Nat) (hi : i < 24) :
    initial s b (cell (ordered D a) (16 * b)) i = 0 := by
  have hz := payment_zero D a h (16 * b) (by omega) i (by omega)
  simp only [payment, hi, show ¬ (16 * b = 1017 ∨ 16 * b = 1018) by omega,
    show (16 * b) % 16 = 0 by omega, show (16 * b) / 16 = b by omega, ↓reduceIte] at hz
  exact hz

theorem digest_pin_11 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (k : Fin 10) :
    let d := fun x : Digest => cell (ordered D a) (16 * b + 11) k.val - algebraMap M F (x k)
    (if b = 56 then d s.anchor else 0) +
    (if b = 26 then d s.nullifier else 0) +
    (if b = 28 ∧ s.transfer = true then d s.recipient else 0) +
    (if b = 31 then d s.change else 0) +
    (if b = 53 then d s.nextRoot else 0) +
    (if carry s < 20 ∧ b = 33 + carry s then d (s.after (carry s)) else 0) = 0 := by
  have hz := payment_zero D a h (16 * b + 11) (by omega) (84 + k.val) (by omega)
  simp only [payment, show ¬ (84 + k.val < 24) by omega, show ¬ (84 + k.val < 48) by omega,
    show ¬ (84 + k.val < 84) by omega, show 84 + k.val < 94 by omega, ↓reduceDIte, ↓reduceIte,
    digests, show (16 * b + 11) / 16 = b by omega, show (16 * b + 11) % 16 = 11 by omega,
    show 84 + k.val - 84 = k.val by omega] at hz
  exact hz

theorem pin_anchor {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a (16 * 56 + 11) 0 = s.anchor := by
  funext k
  have h1 := digest_pin_11 D a h 56 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 56 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (56 : Nat) ≠ 26 by decide, show (56 : Nat) ≠ 28 by decide,
    show (56 : Nat) ≠ 31 by decide, show (56 : Nat) ≠ 53 by decide, false_and, add_zero] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_nullifier {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a 427 0 = s.nullifier := by
  funext k
  have h1 := digest_pin_11 D a h 26 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 26 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (26 : Nat) ≠ 56 by decide, show (26 : Nat) ≠ 28 by decide,
    show (26 : Nat) ≠ 31 by decide, show (26 : Nat) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_recipient {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (ht : s.transfer = true) : rowDigest a 459 0 = s.recipient := by
  funext k
  have h1 := digest_pin_11 D a h 28 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 28 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, ht, and_self, show (28 : Nat) ≠ 56 by decide,
    show (28 : Nat) ≠ 26 by decide, show (28 : Nat) ≠ 31 by decide,
    show (28 : Nat) ≠ 53 by decide, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_change {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a 507 0 = s.change := by
  funext k
  have h1 := digest_pin_11 D a h 31 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 31 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (31 : Nat) ≠ 56 by decide, show (31 : Nat) ≠ 26 by decide,
    show (31 : Nat) ≠ 28 by decide, show (31 : Nat) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_asset_44 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : cellM a 44 7 = s.asset := by
  have hz := payment_zero D a h 44 (by decide) 94 (by decide)
  simp only [payment, scalar, show ¬ (94 < 24) by decide, show ¬ (94 < 48) by decide,
    show ¬ (94 < 84) by decide, show ¬ (94 < 94) by decide, ↓reduceIte, ↓reduceDIte] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

theorem pin_asset_508 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : cellM a 508 7 = s.asset := by
  have hz := payment_zero D a h 508 (by decide) 95 (by decide)
  simp only [payment, scalar, show ¬ (95 < 24) by decide, show ¬ (95 < 48) by decide,
    show ¬ (95 < 84) by decide, show ¬ (95 < 94) by decide, show (95 : Nat) ≠ 94 by decide,
    ↓reduceIte, ↓reduceDIte, true_or] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

theorem pin_asset_460 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (ht : s.transfer = true) : cellM a 460 7 = s.asset := by
  have hz := payment_zero D a h 460 (by decide) 95 (by decide)
  simp only [payment, scalar, show ¬ (95 < 24) by decide, show ¬ (95 < 48) by decide,
    show ¬ (95 < 84) by decide, show ¬ (95 < 94) by decide, show (95 : Nat) ≠ 94 by decide,
    ht, and_self, or_true, ↓reduceIte, ↓reduceDIte] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

/-! ## 5. `PublicPayment24` Projection and Main Extraction Theorems -/

/-- Canonical `PublicPayment24` constructed from any validated `V2.Sound.IOP.Payment.Public`. -/
noncomputable def publicPaymentOfValidated (u : Public) (s : Statement)
    (hVal : validate u = some s) : PublicPayment24 where
  kind := if s.transfer then .privateTransfer else .withdrawal
  assetId := s.asset
  anchorRoot := s.anchor
  nullifier := s.nullifier
  recipientCommitment := if s.transfer then some s.recipient else none
  changeCommitment := s.change
  withdrawnAmount := if hw : s.transfer = false then
      ⟨s.amount.val, (withdrawal u hVal hw).2.1⟩
    else ⟨0, by decide⟩
  feeAmount := ⟨s.fee.val, by
    obtain ⟨⟨hPay, _⟩, rfl⟩ := (validated u s).mp hVal
    exact hPay.2.2.1⟩
  kindShape := by
    by_cases ht : s.transfer = true
    · simp only [ht, ↓reduceIte]; exact ⟨rfl, rfl⟩
    · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, true_and]
      exact (withdrawal u hVal hf).1

/-- Block index `4..24` (levels `0..20`) and `54..56` (levels `21..23`) for the 24-level Merkle path. -/
def pathBlock (l : Nat) : Nat :=
  if l < 21 then 4 + l else 33 + l

theorem path_edges_match (l : Fin 24) :
    let eCur := edge ⟨61 + 3 * l.val, by omega⟩
    let eL := edge ⟨62 + 3 * l.val, by omega⟩
    let eR := edge ⟨63 + 3 * l.val, by omega⟩
    let b := pathBlock l.val
    let prevRow := if l.val = 0 then 43 else 16 * pathBlock (l.val - 1) + 11
    eCur = ⟨0, 0, ⟨prevRow, 0, 0, 10⟩, ⟨913 + 4 * l.val, 0, 1, 10⟩⟩ ∧
    eL = ⟨0, 0, ⟨914 + 4 * l.val, 0, 0, 10⟩, ⟨16 * b + 12, 0, 0, 10⟩⟩ ∧
    eR = ⟨0, 0, ⟨914 + 4 * l.val, 1, 10, 10⟩, ⟨16 * b, 0, 10, 10⟩⟩ := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl⟩


#print axioms payment_zero
end V2Model.Bridge
