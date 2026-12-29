import nkmodel.Degree
import b3model.Cells
import Reference
import P7.Values

/-!
# Witness Extraction for the Split-Key Payment AIR (`V2-PIN-8` / `NKSPLIT`)

Proves that any valid split-key AIR trace `Valid (baseNK s D) a` (or any
`CheckedNK s D a` outside the copy exception) yields a `SpendWitnessNK` with
separate authentication secret `sk = rowDigest a 60 0` and nullifier key
`nk = rowDigest a 12 0` satisfying `SpendNK (publicPaymentOfValidated u s hVal) w`:
- `block3_authDigest`: Block 3 computes `ak = authDigest sk` (`AUTH_DOMAIN = 0x41530009`);
- `block0_splitOwner`: Block 0 with link 138 (`row 59[0..9] = row 0[10..19]`) computes
  `owner = splitOwner ak nk` (`OWNER_TWEAK = 0x41531007`);
- `nullifierFinalRow_nk` and `derivedSalts_nk`: Blocks 25–26 compute `nullifierNK nk salt`,
  and Blocks 29 and 32 compute the D1 change and recipient output salts from `nk`;
- `spendOfAirNK` and `spendOfCheckedNK`: complete extraction of `SpendNK`.
-/

noncomputable section
namespace V2Model.NK

open Finset V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy V2.ZK.P15
open V2.Redirect V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model V2Model.FG V2Model.B3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. Cell unpacking and Poseidon2 block specification for `baseNK` -/

theorem connectedMNK {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (i : LinkNK) (on : enabledNK s i = true)
    (k : ℕ) (hs : k < (edgeNK i).src.width) (hd : k < (edgeNK i).dst.width) :
    cellM a (edgeNK i).src.r ((edgeNK i).src.start + k) =
    cellM a (edgeNK i).dst.r ((edgeNK i).dst.start + k) := by
  have hF := connectedNK s (ordered D a) i (h.2 0) on k hs hd
  rw [cell_ordered_eq_lift, cell_ordered_eq_lift] at hF
  exact liftM24_injective hF

theorem packedNK {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (r : ℕ) (hr : r < 1024) (g : ℕ) (hg : g < 24) :
    pack (paymentNK s r (cell (ordered D a) r) (cell (ordered D a) (r + 1))
      (cell (ordered D a) (r ^^^ 12))) g = 0 := by
  have z := h.1 (number.symm ⟨r, hr⟩) ⟨7 + g, by omega⟩
  simp only [baseNK, lanesNK, Equiv.apply_symm_apply,
    show ¬(7 + g < 7) by omega, ↓reduceIte, show 7 + g - 7 = g by omega] at z
  exact z

theorem initialNK_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : ℕ) :
    initialNK s (r / 16) (cell (ordered D a) r) i ∈ small := by
  have hc := fun col => smallCells D a r col
  unfold initialNK
  split_ifs
  all_goals first
    | exact small.zero_mem
    | exact small.sub_mem (hc _) (alg_mem_small _)
    | exact small.sub_mem (hc _) small.zero_mem

theorem paymentNK_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : ℕ) :
    paymentNK s r (cell (ordered D a) r) (cell (ordered D a) (r + 1))
      (cell (ordered D a) (r ^^^ 12)) i ∈ small := by
  have hc : ∀ row col, cell (ordered D a) row col ∈ small := fun row col => smallCells D a row col
  unfold paymentNK
  split_ifs
  · exact occupancy_low D a r i
  · exact initialNK_low D a r i
  · exact small.zero_mem
  · exact small.sub_mem (hc _ _) (alg_mem_small _)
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

theorem payment_zero_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 96) :
    paymentNK s r (cell (ordered D a) r) (cell (ordered D a) (r + 1))
      (cell (ordered D a) (r ^^^ 12)) i = 0 := by
  let g := i / 4
  have hg : g < 24 := by omega
  have hPack := packedNK D a h r hr g hg
  have hUnp := Payment.unpack _ g (fun k => paymentNK_low D a r (4 * g + k.val)) hPack ⟨i % 4, by omega⟩
  rwa [show 4 * g + i % 4 = i by omega] at hUnp

theorem initial_zero_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57) (i : ℕ) (hi : i < 24) :
    initialNK s b (cell (ordered D a) (16 * b)) i = 0 := by
  have hz := payment_zero_nk D a h (16 * b) (by omega) i (by omega)
  simp only [paymentNK, hi, show ¬(16 * b = 1017) by omega,
    show (16 * b) % 16 = 0 by omega, show (16 * b) / 16 = b by omega, ↓reduceIte] at hz
  exact hz

theorem chunk_zero_tail_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57) (j : ℕ)
    (hjLo : chunkNK s b ≤ j) (hjHi : j < 24) :
    cellM a (16 * b + 12) j = domainWordB3 s b j := by
  have hz := payment_zero_nk D a h (16 * b + 12) (by omega) (24 + j) (by omega)
  simp only [paymentNK, show ¬(24 + j < 24) by omega, show 24 + j < 48 by omega,
    show (16 * b + 12) % 16 = 12 by omega, show (16 * b + 12) / 16 = b by omega,
    show 24 + j - 24 = j by omega, hb, hjLo, ↓reduceIte, and_self] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

section PoseidonBlock
attribute [local irreducible] blockRowM partialRound full external

private theorem roundLowNK (r : ℕ) {st : State} {u : F} (hs : low st) (hu : u ∈ small) :
    low (partialRound r st u) := by
  choose f eq using (show ∀ i, ∃ x : M, algebraMap M F x = st i from hs)
  obtain ⟨v, rfl⟩ := hu
  rw [← show liftState f = st from funext eq]
  exact fun c => ⟨_, partialRoundM_map r f v c⟩

private theorem quadCellsNK (r : ℕ) (z : State) (hz : low z) (ok : pack (quad r z).2 0 = 0) :
    ∀ i : Fin 4, (quad r z).2 i.val = 0 := by
  have u := roundLowNK r hz (hz 0)
  have v := roundLowNK (r + 1) u (hz 24)
  have w := roundLowNK (r + 2) v (hz 25)
  intro j
  simpa only [mul_zero, zero_add] using Payment.unpack _ 0 (by
    intro i
    fin_cases i
    · exact small.sub_mem (hz 24) (u 0)
    · exact small.sub_mem (hz 25) (v 0)
    · exact small.sub_mem (hz 26) (w 0)
    · exact small.zero_mem) ok j

private theorem quadSameNK (r : ℕ) {z y : State} (eq : ∀ i < 24, z i = y i)
    (az : ∀ i : Fin 4, (quad r z).2 i.val = 0)
    (ay : ∀ i : Fin 4, (quad r y).2 i.val = 0) :
    ∀ i < 24, (quad r z).1 i = (quad r y).1 i := by
  have u := pr_congr r eq (eq 0 (by decide))
  have a := (sub_eq_zero.mp (az 0)).trans ((u 0 (by decide)).trans (sub_eq_zero.mp (ay 0)).symm)
  have v := pr_congr (r + 1) u a
  have b := (sub_eq_zero.mp (az 1)).trans ((v 0 (by decide)).trans (sub_eq_zero.mp (ay 1)).symm)
  have w := pr_congr (r + 2) v b
  have c := (sub_eq_zero.mp (az 2)).trans ((w 0 (by decide)).trans (sub_eq_zero.mp (ay 2)).symm)
  exact pr_congr (r + 3) w c

private theorem stepSameNK (r : ℕ) {z y x t : State} (hz : low z)
    (eq : ∀ i < 24, z i = y i) (flip : r = 0 → ∀ i < 14, x i = t i)
    (a : pack (step r z x).2 0 = 0) (b : ∀ i : Fin 4, (step r y t).2 i.val = 0) :
    ∀ i < 24, (step r z x).1 i = (step r y t).1 i := by
  unfold step at *
  split_ifs at * with h0 h1 h5 h8
  · refine fl_congr _ (fl_congr _ (ext_congr fun i hi => ?_))
    split
    · rw [eq _ hi, flip h0 _ (by assumption)]
    · exact eq i hi
  · exact fl_congr _ (fl_congr _ eq)
  · exact quadSameNK _ eq (quadCellsNK _ z hz a) b
  · have u := pr_congr (16 + 2 * (r - 6)) eq (eq 0 (by decide))
    exact pr_congr _ u (u 0 (by decide))
  · exact fl_congr _ (fl_congr _ eq)

theorem blockNK {s : Statement} {D : Geometry M F G} {a : Witness M}
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57)
    (init msg : StateM)
    (hi : ∀ c < 24, cell (ordered D a) (16 * b) c = liftState init c)
    (ha : ∀ c < 14, cell (ordered D a) ((16 * b) ^^^ 12) c = liftState msg c) :
    ∀ j ≤ 11, ∀ c < 24, cell (ordered D a) (16 * b + j) c = liftState (blockState init msg j) c := by
  intro j hj
  induction j with
  | zero => rw [blockState_zero]; exact hi
  | succ j ih =>
    let r := 16 * b + j
    have hr : r < 1024 := by unfold r; omega
    have row (g : ℕ) (hg : g < 7) :
        (if g < 6 then pack (cell (ordered D a) (r + 1)) g -
            pack (step j (cell (ordered D a) r) (cell (ordered D a) (r ^^^ 12))).1 g
          else pack (step j (cell (ordered D a) r) (cell (ordered D a) (r ^^^ 12))).2 0) = 0 := by
      have z := h.1 (number.symm ⟨r, hr⟩) ⟨g, hg.trans (by decide)⟩
      simp only [baseNK, lanesNK, Equiv.apply_symm_apply, ite_eq_left hg, poseidon,
        show r / 16 = b by unfold r; omega, show r % 16 = j by unfold r; omega,
        ite_eq_left (And.intro hb (show j < 11 by omega))] at z
      exact z
    obtain ⟨next, aux⟩ := reference init msg j (by omega)
    have eq := stepSameNK j (smallCells D a r)
      (fun c hc => (ih (by omega) c hc).trans (congrArg (algebraMap M F)
        (blockRowM_lt24 init msg j (by omega) c hc)).symm)
      (x := cell (ordered D a) (r ^^^ 12)) (t := liftState (blockRowM init msg (j ^^^ 12)))
      (by
        intro hj0 c hc
        subst j
        rw [show (0 : ℕ) ^^^ 12 = 12 by decide]
        exact (ha c hc).trans (by simp [liftState, blockRowM, show c < 24 by omega]))
      (row 6 (by decide)) aux
    apply unpackSame (smallCells D a (r + 1)) (fun _ => ⟨_, rfl⟩)
    intro g hg
    have z := row g (by omega)
    rw [ite_eq_left hg] at z
    refine (sub_eq_zero.mp z).trans ?_
    unfold pack
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·)
      ((eq (4 * g + i.val) (by omega)).trans (next _ (by omega)))

end PoseidonBlock

theorem readBlockNK {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57) (init msg : StateM)
    (hi : ∀ i < 24, cellM a (16 * b) i = init i)
    (ha : ∀ i < 14, cellM a (16 * b + 12) i = msg i) :
    ∀ i < 24, cellM a (16 * b + 11) i = blockState init msg 11 i := by
  intro i hi'
  apply liftM24_injective
  rw [← cell_ordered_eq_lift D]
  exact blockNK h b hb init msg
    (fun c hc => by rw [cell_ordered_eq_lift, hi c hc]; rfl)
    (fun c hc => by rw [xor12_mul16, cell_ordered_eq_lift, ha c hc]; rfl)
    11 le_rfl i hi'

/-! ## 2. Block 3 (`authDigest`) and Block 0 (`splitOwner` via link 138) -/

/-- Block 3 computes `ak = authDigest sk = H(0x41530009, sk)` where `sk = rowDigest a 60 0`. -/
theorem block3_authDigest {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) :
    rowDigest a 59 0 = authDigest (rowDigest a 60 0) := by
  funext k
  let msg : StateM := fun i => if hi : i < 10 then rowDigest a 60 0 ⟨i, hi⟩ else 0
  unfold rowDigest authDigest
  rw [Nat.zero_add]
  refine readBlockNK D a h 3 (by decide) authInitState msg ?_ ?_ k.val (by omega)
  · intro i hi
    have hz := initial_zero_nk D a h 3 (by decide) i hi
    simp only [initialNK, show (3 : ℕ) ≠ 0 by decide, node, fixedNK, note,
      show ¬(4 ≤ 3 ∧ 3 < 25 ∨ 33 ≤ 3 ∧ 3 < 57) by decide,
      ↓reduceIte, true_or, or_true] at hz
    rw [cell_ordered_eq_lift] at hz
    apply liftM24_injective
    rw [sub_eq_zero.mp hz]
    unfold authInitState liftM24
    split_ifs <;> first | rfl | exact (map_zero liftM24Hom).symm
  · intro i hi
    by_cases lt : i < 10
    · simp [msg, lt, rowDigest]
    · rw [show msg i = 0 by simp [msg, lt]]
      have htail := chunk_zero_tail_nk D a h 3 (by decide) i
        (by simp [chunkNK, fixedNK, node]; omega) (by omega)
      simpa [domainWordB3] using htail

/-- Link 138 copies `ak = rowDigest a 59 0` to `rowDigest a 0 10`. -/
theorem link138_ak {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) :
    rowDigest a 0 10 = rowDigest a 59 0 := by
  funext k
  have hc := connectedMNK D a h ⟨138, by decide⟩ (enabledNK_138 s) k.val
    (by rw [edgeNK_138]; exact k.isLt) (by rw [edgeNK_138]; exact k.isLt)
  rw [edgeNK_138] at hc
  exact hc.symm

/-- Block 0 with link 138 computes `owner = splitOwner (authDigest sk) nk`, where
`sk = rowDigest a 60 0` and `nk = rowDigest a 12 0`. -/
theorem block0_splitOwner {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) :
    rowDigest a 11 0 = splitOwner (authDigest (rowDigest a 60 0)) (rowDigest a 12 0) := by
  rw [splitOwner_eq_absorbed, ← block3_authDigest D a h, ← link138_ak D a h]
  funext k
  let pre : StateM := fun i =>
    if hi : 10 ≤ i ∧ i < 20 then rowDigest a 0 10 ⟨i - 10, by omega⟩
    else if i = 23 then ownerTweak else 0
  let abs : StateM := fun i => if hi : i < 10 then rowDigest a 12 0 ⟨i, hi⟩ else 0
  unfold rowDigest
  rw [Nat.zero_add]
  refine readBlockNK D a h 0 (by decide) pre abs ?_ ?_ k.val (by omega)
  · intro i hi
    by_cases h1020 : 10 ≤ i ∧ i < 20
    · simp [pre, h1020, rowDigest, show 10 + (i - 10) = i by omega]
    · have hz := initial_zero_nk D a h 0 (by decide) i hi
      simp only [initialNK, ↓reduceIte, h1020] at hz
      rw [cell_ordered_eq_lift] at hz
      have eq := liftM24_injective (sub_eq_zero.mp hz)
      simp only [pre, h1020, ↓reduceDIte]
      exact eq
  · intro i hi
    by_cases lt : i < 10
    · simp [abs, lt, rowDigest]
    · rw [show abs i = 0 by simp [abs, lt]]
      have htail := chunk_zero_tail_nk D a h 0 (by decide) i
        (by simp [chunkNK, fixedNK, node]; omega) (by omega)
      simpa [domainWordB3] using htail

/-! ## 3. Remaining blocks (nodes, notes, nullifier, D1 squeezes, pins, values) -/

theorem node_block_spec_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57) (hNode : node b) :
    rowDigest a (16 * b + 11) 0 =
      B3.compress b (B3.occ s a b) (rowDigest a (16 * b + 12) 0) (rowDigest a (16 * b) 10) := by
  let x : StateM := fun i => if i < 24 then cellM a (16 * b) i else 0
  let y := cellM a (16 * b + 12)
  let z : StateM := fun i =>
    if hi : i < 10 then rowDigest a (16 * b + 12) 0 ⟨i, hi⟩
    else if hj : i < 20 then rowDigest a (16 * b) 10 ⟨i - 10, by omega⟩
    else suffixB3 b (B3.occ s a b) i
  funext k
  change cellM a (16 * b + 11) (0 + k.val) = blockState z (fun _ => 0) 11 k.val
  rw [Nat.zero_add, readBlockNK D a h b hb x y (fun _ hi => ite_eq_left hi |>.symm) (fun _ _ => rfl) _ (by omega)]
  suffices blockState x y 11 = blockState z (fun _ => 0) 11 by rw [this]
  apply B3.absorbed
  funext i
  by_cases hi : i < 24
  · simp only [x, y, z, rowDigest, hi, ↓reduceIte, Nat.zero_add]
    have hInit := initial_zero_nk D a h b hb i hi
    have hNe0 : b ≠ 0 := by unfold node at hNode; omega
    simp only [initialNK, hNe0, hNode, ↓reduceIte] at hInit
    have hChunk : chunkNK s b = 10 := by
      unfold chunkNK fixedNK node at *
      split_ifs <;> omega
    have hDom0 : ∀ j, domainWordB3 s b j = 0 := by
      intro j; unfold domainWordB3 node at *; split_ifs <;> first | rfl | omega
    by_cases h10 : i < 10
    · have hCond : ¬((10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)) := by omega
      rw [ite_eq_right hCond, cell_ordered_eq_lift] at hInit
      simp only [suffixB3, show i ≠ 22 by omega, show i ≠ 23 by omega, ↓reduceIte, map_zero, sub_zero] at hInit
      have h0 : cellM a (16 * b) i = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0]
      exact zero_add _
    · by_cases h20 : i < 20
      · by_cases h14 : i < 14
        · have hT := chunk_zero_tail_nk D a h b hb i (by rw [hChunk]; omega) hi
          rw [hDom0] at hT
          simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte, hT]
          rw [show 10 + (i - 10) = i by omega]
          exact add_zero _
        · simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
      · simp only [show ¬(i < 14) by omega, h10, h20, ↓reduceIte, ↓reduceDIte]
        by_cases free : b = 4 ∧ i = 22
        · obtain ⟨rfl, rfl⟩ := free
          rfl
        have hCond : ¬((10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)) := by
          intro hc; rcases hc with ⟨_, hlt, _⟩ | h422
          · omega
          · exact free h422
        rw [ite_eq_right hCond, cell_ordered_eq_lift] at hInit
        have eq : cellM a (16 * b) i = suffixB3 b (outputBit s b) i :=
          liftM24_injective (sub_eq_zero.mp hInit)
        rw [eq]
        unfold suffixB3 B3.occ
        by_cases h22 : i = 22
        · have ne : b ≠ 4 := fun e => free ⟨e, h22⟩
          simp only [ne, ↓reduceIte]
        · simp only [h22, ↓reduceIte]
  · simp only [x, z, hi, show ¬(i < 14) by omega, show ¬(i < 10) by omega, show ¬(i < 20) by omega,
      suffixB3, show i ≠ 23 by omega, show i ≠ 22 by omega, ↓reduceIte, ↓reduceDIte]

theorem note_pair_spec_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hbNote : note s b)
    (hChain : rowState a (16 * (b + 1)) = rowState a (16 * b + 11)) :
    let own : Digest24 := rowDigest a (16 * b + 12) 0
    let slt : Digest24 := fun i =>
      if i.val < 4 then cellM a (16 * b + 12) (10 + i.val)
      else cellM a (16 * (b + 1) + 12) (i.val - 4)
    let valM : M24 := cellM a (16 * (b + 1) + 12) 6
    let assetM : M24 := cellM a (16 * (b + 1) + 12) 7
    rowDigest a (16 * (b + 1) + 11) 0 =
      modelPoseidon24Ops.noteCommitment own valM assetM slt := by
  intro own slt valM assetM
  have hbCases : b = 1 ∨ b = 30 ∨ (s.transfer = true ∧ b = 27) := hbNote
  have hbLt : b < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  have hb1Lt : b + 1 < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  let init : StateM := fun i =>
    if i = 14 then (0x41530003 : M) else if i = 15 then (22 : M) else 0
  let b1 : StateM := fun i =>
    if hi : i < 10 then own ⟨i, hi⟩
    else if hi2 : i < 14 then slt ⟨i - 10, by omega⟩
    else 0
  let mid := blockState init b1 11
  let b2 : StateM := fun i =>
    if hi : i < 6 then slt ⟨i + 4, by omega⟩
    else if i = 6 then valM
    else if i = 7 then assetM
    else 0
  have h1 : ∀ i < 24, cellM a (16 * b + 11) i = mid i := by
    refine readBlockNK D a h b hbLt init b1 ?_ ?_
    · intro i hi
      have hInit := initial_zero_nk D a h b hbLt i hi
      have hNe0 : b ≠ 0 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      have hNe3 : b ≠ 3 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      have hNe25 : b ≠ 25 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      have hNotNode : ¬ node b := by unfold node; rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
      simp only [initialNK, hNe0, hNotNode, hbNote, hNe3, hNe25, ↓reduceIte, or_true, true_or] at hInit
      rw [cell_ordered_eq_lift] at hInit
      apply liftM24_injective
      rw [sub_eq_zero.mp hInit]
      unfold init liftM24
      split_ifs <;> first | exact (map_ofNat liftM24Hom _).symm | exact (map_zero liftM24Hom).symm
    · intro i hi
      by_cases lt : i < 10
      · simp [b1, lt, own, rowDigest]
      · simp [b1, lt, hi, slt, show i - 10 < 4 by omega, show 10 + (i - 10) = i by omega]
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  refine readBlockNK D a h (b + 1) hb1Lt mid b2 ?_ ?_ k.val (by omega)
  · intro i hi
    exact (congrFun hChain ⟨i, hi⟩).trans (h1 i hi)
  · intro i hi
    by_cases lt : i < 6
    · simp [b2, lt, slt]
    · by_cases h6 : i = 6
      · subst i; rfl
      by_cases h7 : i = 7
      · subst i; rfl
      simp only [b2, lt, h6, h7, ↓reduceIte, ↓reduceDIte]
      have htail := chunk_zero_tail_nk D a h (b + 1) hb1Lt i (by
        rcases hbCases with rfl | rfl | ⟨ht, rfl⟩
        · simp [chunkNK, fixedNK]; omega
        · simp [chunkNK, fixedNK]; omega
        · simp [chunkNK, fixedNK, ht]; omega) (by omega)
      have hDom0 : domainWordB3 s (b + 1) i = 0 := by
        rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> simp [domainWordB3]
      exact htail.trans hDom0

private theorem edgeNK_eq_fixed (i : Fin 139) :
    (edgeNK i).src.width = (edgeNK i).dst.width := by
  fin_cases i <;> rfl

theorem nullifierFinalRow_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (i : ℕ) (hi : i < 24) :
    cellM a 427 i = nullifierFinalState (rowDigest a 12 0) (noteSalt a 28) i := by
  let x := joinInput (rowDigest a 12 0) (noteSalt a 28)
  have h25 : ∀ j < 24, cellM a 411 j = blockState initial25 (first x) 11 j := by
    refine readBlockNK D a h 25 (by decide) initial25 (first x) ?_ ?_
    · intro c hc
      have hz := initial_zero_nk D a h 25 (by decide) c hc
      simp only [initialNK, show (25 : ℕ) ≠ 0 by decide, show (25 : ℕ) ≠ 3 by decide,
        node, fixedNK, note, show ¬(4 ≤ 25 ∧ 25 < 25 ∨ 33 ≤ 25 ∧ 25 < 57) by decide,
        ↓reduceIte, or_true] at hz
      rw [cell_ordered_eq_lift] at hz
      apply liftM24_injective
      rw [sub_eq_zero.mp hz]
      unfold initial25 liftM24
      split_ifs <;> first | exact (map_ofNat liftM24Hom _).symm | exact (map_zero liftM24Hom).symm
    · intro c hc
      by_cases h10 : c < 10
      · have e5 : edgeNK ⟨5, by decide⟩ = ⟨0, 0, ⟨12, 0, 0, 10⟩, ⟨412, 0, 0, 10⟩⟩ := rfl
        have e := connectedMNK D a h ⟨5, by decide⟩ rfl c (by rw [e5]; exact h10) (by rw [e5]; exact h10)
        rw [e5] at e
        simp only [Nat.zero_add] at e
        simp [first, x, joinInput, h10, hc, rowDigest, e]
      · have hc4 : c - 10 < 4 := by omega
        have e6 : edgeNK ⟨6, by decide⟩ = ⟨0, 0, ⟨28, 0, 10, 4⟩, ⟨412, 1, 10, 4⟩⟩ := rfl
        have e := connectedMNK D a h ⟨6, by decide⟩ rfl (c - 10) (by rw [e6]; exact hc4) (by rw [e6]; exact hc4)
        rw [e6] at e
        have heq' : cellM a 412 c = cellM a 28 c := by
          dsimp only at e; rw [show 10 + (c - 10) = c by omega] at e; exact e.symm
        simp [first, x, joinInput, h10, hc, noteSalt, hc4, heq', show 10 + (c - 10) = c by omega]
  refine readBlockNK D a h 26 (by decide) (blockState initial25 (first x) 11) (second x) ?_ ?_ i hi
  · intro c hc
    have e1 : edgeNK ⟨1, by decide⟩ = ⟨0, 0, ⟨411, 0, 0, 24⟩, ⟨416, 0, 0, 24⟩⟩ := rfl
    have e := connectedMNK D a h ⟨1, by decide⟩ rfl c (by rw [e1]; exact hc) (by rw [e1]; exact hc)
    rw [e1] at e; dsimp only at e; simp only [Nat.zero_add] at e
    exact e.symm.trans (h25 c hc)
  · intro c hc
    by_cases h6 : c < 6
    · have e7 : edgeNK ⟨7, by decide⟩ = ⟨0, 0, ⟨44, 0, 0, 6⟩, ⟨428, 0, 0, 6⟩⟩ := rfl
      have e := connectedMNK D a h ⟨7, by decide⟩ rfl c (by rw [e7]; exact h6) (by rw [e7]; exact h6)
      rw [e7] at e; dsimp only at e; simp only [Nat.zero_add] at e
      have hlt : ¬(14 + c < 10) := by omega
      simp [second, x, joinInput, h6, hlt, noteSalt, show 14 + c - 10 = 4 + c by omega,
        show ¬(4 + c < 4) by omega, show 4 + c - 4 = c by omega, e]
    · have htail := chunk_zero_tail_nk D a h 26 (by decide) c
        (by simp [chunkNK, fixedNK]; omega) (by omega)
      simp [second, h6, htail, domainWordB3]
      rfl

theorem derivedSalts_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) :
    noteSalt a 492 = d1NK false (rowDigest a 12 0) (noteSalt a 28) ∧
    (s.transfer = true → noteSalt a 444 = d1NK true (rowDigest a 12 0) (noteSalt a 28)) := by
  have h29 : ∀ i < 24, cellM a 475 i =
      blockState (nullifierFinalState (rowDigest a 12 0) (noteSalt a 28))
        (fun j => if j = 0 then FG.domain false else 0) 11 i := by
    refine readBlockNK D a h 29 (by decide) _ _ ?_ ?_
    · intro c hc
      have e132 : edgeNK ⟨132, by decide⟩ = ⟨0, 0, ⟨427, 0, 0, 24⟩, ⟨464, 0, 0, 24⟩⟩ := rfl
      have e := connectedMNK D a h ⟨132, by decide⟩ rfl c (by rw [e132]; exact hc) (by rw [e132]; exact hc)
      rw [e132] at e; dsimp only at e; simp only [Nat.zero_add] at e
      exact e.symm.trans (nullifierFinalRow_nk D a h c hc)
    · intro c hc
      have htail := chunk_zero_tail_nk D a h 29 (by decide) c (by simp [chunkNK]) (by omega)
      simpa [domainWordB3] using htail
  constructor
  · funext k
    unfold noteSalt d1NK FG.d1 FG.squeeze FG.packed
    by_cases h4 : k.val < 4
    · have e134 : edgeNK ⟨134, by decide⟩ = ⟨0, 0, ⟨475, 0, 10, 4⟩, ⟨492, 0, 10, 4⟩⟩ := rfl
      have e := connectedMNK D a h ⟨134, by decide⟩ rfl k.val (by rw [e134]; exact h4) (by rw [e134]; exact h4)
      rw [e134] at e; dsimp only at e
      simp only [h4, ↓reduceIte]
      exact e.symm.trans (h29 (10 + k.val) (by omega))
    · have h6 : k.val - 4 < 6 := by omega
      have e135 : edgeNK ⟨135, by decide⟩ = ⟨0, 0, ⟨475, 1, 0, 6⟩, ⟨508, 0, 0, 6⟩⟩ := rfl
      have e := connectedMNK D a h ⟨135, by decide⟩ rfl (k.val - 4) (by rw [e135]; exact h6) (by rw [e135]; exact h6)
      rw [e135] at e; dsimp only at e; simp only [Nat.zero_add] at e
      simp only [h4, ↓reduceIte]
      exact e.symm.trans (h29 (k.val - 4) (by omega))
  · intro ht
    have h32 : ∀ i < 24, cellM a 523 i =
        blockState (nullifierFinalState (rowDigest a 12 0) (noteSalt a 28))
          (fun j => if j = 0 then FG.domain true else 0) 11 i := by
      refine readBlockNK D a h 32 (by decide) _ _ ?_ ?_
      · intro c hc
        have e133 : edgeNK ⟨133, by decide⟩ = ⟨1, 0, ⟨427, 1, 0, 24⟩, ⟨512, 0, 0, 24⟩⟩ := rfl
        have e := connectedMNK D a h ⟨133, by decide⟩
          (by unfold enabledNK; rw [e133]; exact ht) c (by rw [e133]; exact hc) (by rw [e133]; exact hc)
        rw [e133] at e; dsimp only at e; simp only [Nat.zero_add] at e
        exact e.symm.trans (nullifierFinalRow_nk D a h c hc)
      · intro c hc
        have htail := chunk_zero_tail_nk D a h 32 (by decide) c (by simp [chunkNK]) (by omega)
        simpa [domainWordB3, ht] using htail
    funext k
    unfold noteSalt d1NK FG.d1 FG.squeeze FG.packed
    by_cases h4 : k.val < 4
    · have e136 : edgeNK ⟨136, by decide⟩ = ⟨1, 0, ⟨523, 0, 10, 4⟩, ⟨444, 0, 10, 4⟩⟩ := rfl
      have e := connectedMNK D a h ⟨136, by decide⟩
        (by unfold enabledNK; rw [e136]; exact ht) k.val (by rw [e136]; exact h4) (by rw [e136]; exact h4)
      rw [e136] at e; dsimp only at e
      simp only [h4, ↓reduceIte]
      exact e.symm.trans (h32 (10 + k.val) (by omega))
    · have h6 : k.val - 4 < 6 := by omega
      have e137 : edgeNK ⟨137, by decide⟩ = ⟨1, 0, ⟨523, 1, 0, 6⟩, ⟨460, 0, 0, 6⟩⟩ := rfl
      have e := connectedMNK D a h ⟨137, by decide⟩
        (by unfold enabledNK; rw [e137]; exact ht) (k.val - 4) (by rw [e137]; exact h6) (by rw [e137]; exact h6)
      rw [e137] at e; dsimp only at e; simp only [Nat.zero_add] at e
      simp only [h4, ↓reduceIte]
      exact e.symm.trans (h32 (k.val - 4) (by omega))

theorem digest_pin_11_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (b : ℕ) (hb : b < 57) (k : Fin 10) :
    let d := fun x : Payment.Digest => cell (ordered D a) (16 * b + 11) k.val - algebraMap M F (x k)
    (if b = 56 then d s.anchor else 0) +
    (if b = 26 then d s.nullifier else 0) +
    (if b = 28 ∧ s.transfer = true then d s.recipient else 0) +
    (if b = 31 then d s.change else 0) +
    (if b = 53 then d s.nextRoot else 0) +
    (if carry s < 20 ∧ b = 33 + carry s then d (s.after (carry s)) else 0) = 0 := by
  have hz := payment_zero_nk D a h (16 * b + 11) (by omega) (84 + k.val) (by omega)
  simp only [paymentNK, show ¬(84 + k.val < 24) by omega, show ¬(84 + k.val < 48) by omega,
    show ¬(84 + k.val < 84) by omega, show 84 + k.val < 94 by omega, ↓reduceDIte, ↓reduceIte,
    digests, show (16 * b + 11) / 16 = b by omega, show (16 * b + 11) % 16 = 11 by omega,
    show 84 + k.val - 84 = k.val by omega] at hz
  exact hz

theorem pin_anchor_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) : rowDigest a (16 * 56 + 11) 0 = s.anchor := by
  funext k
  have h1 := digest_pin_11_nk D a h 56 (by decide) k
  have hNc : ¬(carry s < 20 ∧ 56 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (56 : ℕ) ≠ 26 by decide, show (56 : ℕ) ≠ 28 by decide,
    show (56 : ℕ) ≠ 31 by decide, show (56 : ℕ) ≠ 53 by decide, false_and, add_zero] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_nullifier_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) : rowDigest a 427 0 = s.nullifier := by
  funext k
  have h1 := digest_pin_11_nk D a h 26 (by decide) k
  have hNc : ¬(carry s < 20 ∧ 26 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (26 : ℕ) ≠ 56 by decide, show (26 : ℕ) ≠ 28 by decide,
    show (26 : ℕ) ≠ 31 by decide, show (26 : ℕ) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_recipient_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (ht : s.transfer = true) : rowDigest a 459 0 = s.recipient := by
  funext k
  have h1 := digest_pin_11_nk D a h 28 (by decide) k
  have hNc : ¬(carry s < 20 ∧ 28 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, ht, and_self, show (28 : ℕ) ≠ 56 by decide,
    show (28 : ℕ) ≠ 26 by decide, show (28 : ℕ) ≠ 31 by decide,
    show (28 : ℕ) ≠ 53 by decide, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_change_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) : rowDigest a 507 0 = s.change := by
  funext k
  have h1 := digest_pin_11_nk D a h 31 (by decide) k
  have hNc : ¬(carry s < 20 ∧ 31 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (31 : ℕ) ≠ 56 by decide, show (31 : ℕ) ≠ 26 by decide,
    show (31 : ℕ) ≠ 28 by decide, show (31 : ℕ) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

theorem pin_asset_44_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) : cellM a 44 7 = s.asset := by
  have hz := payment_zero_nk D a h 44 (by decide) 94 (by decide)
  simp only [paymentNK, scalar, show ¬(94 < 24) by decide, show ¬(94 < 48) by decide,
    show ¬(94 < 84) by decide, show ¬(94 < 94) by decide, ↓reduceIte, ↓reduceDIte] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

theorem pin_asset_508_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) : cellM a 508 7 = s.asset := by
  have hz := payment_zero_nk D a h 508 (by decide) 95 (by decide)
  simp only [paymentNK, scalar, show ¬(95 < 24) by decide, show ¬(95 < 48) by decide,
    show ¬(95 < 84) by decide, show ¬(95 < 94) by decide, show (95 : ℕ) ≠ 94 by decide,
    ↓reduceIte, ↓reduceDIte, true_or] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

theorem pin_asset_460_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseNK s D) a) (ht : s.transfer = true) : cellM a 460 7 = s.asset := by
  have hz := payment_zero_nk D a h 460 (by decide) 95 (by decide)
  simp only [paymentNK, scalar, show ¬(95 < 24) by decide, show ¬(95 < 48) by decide,
    show ¬(95 < 84) by decide, show ¬(95 < 94) by decide, show (95 : ℕ) ≠ 94 by decide,
    ht, and_self, or_true, ↓reduceIte, ↓reduceDIte] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

theorem spend_values_nk {s : Statement} (D : Geometry M F G) (a : Witness M)
    (u : Public) (ok : validate u = some s) (h : Valid (baseNK s D) a) :
    ∃ input paid change : M, input.val < 2 ^ 30 ∧ paid.val < 2 ^ 30 ∧ change.val < 2 ^ 30 ∧
      cellM a 44 6 = input ∧ cellM a 508 6 = change ∧
      (s.transfer = true → cellM a 460 6 = paid) ∧
      (s.transfer = false → paid = s.amount ∧ 0 < paid.val) ∧
      input.val = paid.val + change.val + s.fee.val := by
  have valAt (r : ℕ) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) :
      bounded (cell (ordered D a) r 10) := by
    apply amountBound (y := cell (ordered D a) (r + 1)) (x := cell (ordered D a) (r ^^^ 12))
    intro i hi
    have hz := payment_zero_nk D a h r (by omega) (48 + i) (by omega)
    simpa only [paymentNK, show ¬(48 + i < 24) by omega, show ¬(48 + i < 48) by omega,
      show 48 + i < 84 by omega, hr, show 48 + i - 48 = i by omega, ↓reduceIte] using hz
  have heq : ∀ i < 36, conservation s (cell (ordered D a) 1014) (cell (ordered D a) 1015) i = 0 := by
    intro i hi
    have hz := payment_zero_nk D a h 1014 (by decide) (48 + i) (by omega)
    simpa only [paymentNK, show ¬(48 + i < 24) by omega, show ¬(48 + i < 48) by omega,
      show 48 + i < 84 by omega, show ¬(1014 = 1008 ∨ 1014 = 1010 ∨ 1014 = 1012) by decide,
      show 1014 + 1 = 1015 by decide, show 48 + i - 48 = i by omega, ↓reduceIte] using hz
  obtain ⟨input, hi, ei⟩ := valAt 1008 (.inl rfl)
  obtain ⟨paid, hp, ep⟩ := valAt 1010 (.inr (.inl rfl))
  obtain ⟨change, hc, ec⟩ := valAt 1012 (.inr (.inr rfl))
  obtain ⟨rest, hr, er⟩ := restBound heq
  have e8 : cellM a 44 6 = cellM a 1008 10 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨8, by decide⟩ rfl 0 (by decide) (by decide)
  have e9 : s.transfer = true → cellM a 460 6 = cellM a 1010 10 := fun ht => by
    simpa [edgeNK, edgesNK, edgesB3] using
      connectedMNK D a h ⟨9, by decide⟩ (by simp [enabledNK, edgeNK, edgesNK, edgesB3, ht]) 0 (by decide) (by decide)
  have e10 : cellM a 508 6 = cellM a 1012 10 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨10, by decide⟩ rfl 0 (by decide) (by decide)
  have e11 : cellM a 1008 10 = cellM a 1014 0 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨11, by decide⟩ rfl 0 (by decide) (by decide)
  have e12 : cellM a 1010 10 = cellM a 1014 1 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨12, by decide⟩ rfl 0 (by decide) (by decide)
  have e13 : cellM a 1012 10 = cellM a 1015 1 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨13, by decide⟩ rfl 0 (by decide) (by decide)
  have e14 : cellM a 1014 2 = cellM a 1015 0 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a h ⟨14, by decide⟩ rfl 0 (by decide) (by decide)
  have ci : cellM a 1008 10 = input := by rw [cell_ordered_eq_lift] at ei; exact liftM24_injective ei
  have cp : cellM a 1010 10 = paid := by rw [cell_ordered_eq_lift] at ep; exact liftM24_injective ep
  have cc : cellM a 1012 10 = change := by rw [cell_ordered_eq_lift] at ec; exact liftM24_injective ec
  refine ⟨input, paid, change, hi, hp, hc, e8.trans ci, e10.trans cc, fun ht => (e9 ht).trans cp, ?_, ?_⟩
  · intro hw
    have hz := payment_zero_nk D a h 1010 (by decide) 95 (by decide)
    simp only [paymentNK, scalar, hw, show ¬(95 < 24) by decide, show ¬(95 < 48) by decide,
      show ¬(95 < 84) by decide, show ¬(95 < 94) by decide, show (95 : ℕ) ≠ 94 by decide,
      show ¬(1010 = 508 ∨ false = true ∧ 1010 = 460) by decide,
      ↓reduceIte, ↓reduceDIte, and_self] at hz
    rw [cell_ordered_eq_lift] at hz
    have h1010 : cellM a 1010 10 = s.amount := liftM24_injective (sub_eq_zero.mp hz)
    have hpe : paid = s.amount := cp.symm.trans h1010
    exact ⟨hpe, hpe.symm ▸ (withdrawal u ok hw).1⟩
  · have row := heq 33 (by decide)
    have next := heq 34 (by decide)
    simp only [conservation, show (33 : ℕ) ≠ 30 by decide, show (34 : ℕ) ≠ 30 by decide,
      show (34 : ℕ) ≠ 33 by decide, ↓reduceIte] at row next
    have hrow : algebraMap M F input - algebraMap M F paid - algebraMap M F rest = 0 := by
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, ← e11, ← e12, ci, cp] at row
      change liftM24 input - liftM24 paid - cell (ordered D a) 1014 2 = 0 at row
      rw [er] at row; exact row
    have hnext : algebraMap M F rest - algebraMap M F change - algebraMap M F s.fee = 0 := by
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, ← e14, ← e13, cc] at next
      change liftM24 (cellM a 1014 2) - liftM24 change - algebraMap M F s.fee = 0 at next
      rw [← cell_ordered_eq_lift, er] at next; exact next
    exact conservationNat u ok hp hc hr hrow hnext

/-! ## 4. Main extraction theorems (`spendOfAirNK`, `spendOfCheckedNK`) -/

def rowAmountNK (x : M24) : Fin (2 ^ 30) := ⟨x.val % 2 ^ 30, Nat.mod_lt _ (by decide)⟩

def readPairNK (a : Witness M) : PairLeafB3 :=
  ⟨rowDigest a 76 0, rowDigest a 64 10, decide (cellM a 64 22 = 1)⟩

/-- Read the split-key spend witness directly from a witness trace `a`. -/
def readRowsNK (s : Statement) (y : Witness M) : SpendWitnessNK where
  sk := rowDigest y 60 0
  nk := rowDigest y 12 0
  salt := noteSalt y 28
  inputValue := rowAmountNK (cellM y 44 6)
  outputValue := rowAmountNK (if s.transfer then cellM y 460 6 else s.amount)
  changeValue := rowAmountNK (cellM y 508 6)
  recipientOwner := rowDigest y 444 0
  recipientSalt := noteSalt y 444
  changeOwner := rowDigest y 492 0
  changeSalt := noteSalt y 492
  pair := readPairNK y
  path i :=
    let bit := decide (cellM y (913 + 4 * i.val) 0 = 1)
    (bit, if bit then rowDigest y (914 + 4 * i.val) 0 else rowDigest y (914 + 4 * i.val) 10)

theorem path_edges_match_nk (l : Fin 24) :
    let eCur := edgeNK ⟨60 + 3 * l.val, by omega⟩
    let eL := edgeNK ⟨61 + 3 * l.val, by omega⟩
    let eR := edgeNK ⟨62 + 3 * l.val, by omega⟩
    let b := pathBlock l.val
    let prevRow := if l.val = 0 then 43 else 16 * pathBlock (l.val - 1) + 11
    eCur = ⟨0, 0, ⟨prevRow, 0, 0, 10⟩, ⟨913 + 4 * l.val, 0, 1, 10⟩⟩ ∧
    eL = ⟨0, 0, ⟨914 + 4 * l.val, 0, 0, 10⟩, ⟨16 * b + 12, 0, 0, 10⟩⟩ ∧
    eR = ⟨0, 0, ⟨914 + 4 * l.val, 1, 10, 10⟩, ⟨16 * b, 0, 10, 10⟩⟩ := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl⟩

/-- Complete extraction from a valid split-key AIR trace `Valid (baseNK s D) a`. -/
theorem readRowsNK_valid (D : Geometry M F G) (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s) (hValid : Valid (baseNK s D) a) :
    let w := readRowsNK s a
    SpendNK (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 60 0 ∧ w.nk = rowDigest a 12 0 ∧
      w.salt = noteSalt a 28 ∧ w.changeSalt = noteSalt a 492 ∧
      w.recipientSalt = noteSalt a 444 := by
  dsimp only
  obtain ⟨inputM, paidM, changeM, hInLt, hPaidLt, hChgLt, hIn44, hChg508,
      hPaidTrans, hPaidWdr, hBalEq⟩ := spend_values_nk D a u hVal hValid
  -- Input occupancy bit at row 1017
  have copyO : cellM a 64 22 = cellM a 1017 0 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a hValid ⟨15, by decide⟩ rfl 0 (by decide) (by decide)
  have copyS : cellM a 913 0 = cellM a 1017 1 := by
    simpa [edgeNK, edgesNK, edgesB3] using connectedMNK D a hValid ⟨16, by decide⟩ rfl 0 (by decide) (by decide)
  have bit := payment_zero_nk D a hValid 1017 (by decide) 0 (by decide)
  have gate := payment_zero_nk D a hValid 1017 (by decide) 1 (by decide)
  simp [paymentNK, occB3, cell_ordered_eq_lift, ← copyO, ← copyS] at bit gate
  let secondOcc := decide (cellM a 64 22 = 1)
  have bitEq : cellM a 64 22 = B3.bitWord secondOcc := by
    rcases bit with h0 | h1
    · have eq : cellM a 64 22 = 0 := liftM24_injective (h0.trans (map_zero liftM24Hom).symm)
      simp [B3.bitWord, secondOcc, eq, show (0 : M24) ≠ 1 by decide]; rfl
    · have eq : cellM a 64 22 = 1 := liftM24_injective ((sub_eq_zero.mp h1).trans (map_one liftM24Hom).symm)
      simp [B3.bitWord, secondOcc, eq]; rfl
  -- 24-level Merkle path extraction
  have hPathStep : ∀ l : Fin 24,
      (cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 0 →
        rowDigest a (914 + 4 * l.val) 0 = rowDigest a (913 + 4 * l.val) 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 1 →
        rowDigest a (914 + 4 * l.val) 10 = rowDigest a (913 + 4 * l.val) 1) := by
    intro l
    have hPRow : ∀ i < 21, path (cell (ordered D a) (913 + 4 * l.val))
        (cell (ordered D a) (914 + 4 * l.val)) i = 0 := by
      intro i hi
      have hz := payment_zero_nk D a hValid (913 + 4 * l.val) (by omega) (24 + i) (by omega)
      simp only [paymentNK, show ¬(24 + i < 24) by omega, show 24 + i < 48 by omega,
        show ¬((913 + 4 * l.val) / 16 < 57) by omega,
        show 57 ≤ (913 + 4 * l.val) / 16 by omega, show (913 + 4 * l.val) / 16 < 63 by omega,
        show (913 + 4 * l.val) % 4 = 1 by omega, show 913 + 4 * l.val + 1 = 914 + 4 * l.val by omega,
        show 24 + i - 24 = i by omega, ↓reduceIte, false_and, and_self] at hz
      exact hz
    have hBit : cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1 := by
      have h0 := hPRow 0 (by decide)
      simp only [path, ↓reduceIte] at h0
      rw [cell_ordered_eq_lift] at h0
      rcases mul_eq_zero.mp h0 with hZ | hO
      · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
      · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
    refine ⟨hBit, ?_, ?_⟩
    · intro h0; funext k
      have hk := hPRow (k.val + 1) (by omega)
      simp only [path, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ 10 by omega,
        show k.val + 1 - 1 = k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h0,
          show liftM24 0 = 0 from map_zero _, sub_zero, one_mul] at hk
      unfold rowDigest; rw [Nat.zero_add, show 1 + k.val = k.val + 1 by omega]
      exact liftM24_injective (sub_eq_zero.mp hk)
    · intro h1; funext k
      have hk := hPRow (k.val + 11) (by omega)
      simp only [path, show k.val + 11 ≠ 0 by omega, show ¬(k.val + 11 ≤ 10) by omega,
        show k.val + 11 ≤ 20 by omega, show k.val + 11 - 1 = 10 + k.val by omega,
        show k.val + 11 - 10 = 1 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _, one_mul] at hk
      exact liftM24_injective (sub_eq_zero.mp hk)
  let pathW : Fin 24 → Bool × Digest24 := fun l =>
    let bit := decide (cellM a (913 + 4 * l.val) 0 = 1)
    (bit, if bit then rowDigest a (914 + 4 * l.val) 0 else rowDigest a (914 + 4 * l.val) 10)
  have hFold : ∀ d (hd : d ≤ 24),
      B3.fold secondOcc (rowDigest a 43 0) d (fun i => pathW ⟨i.val, by omega⟩) =
        if d = 0 then rowDigest a 43 0 else rowDigest a (16 * pathBlock (d - 1) + 11) 0 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      simp only [B3.fold, show d + 1 ≠ 0 by omega, ↓reduceIte, show d + 1 - 1 = d by omega]
      obtain ⟨heCur, heL, heR⟩ := path_edges_match_nk ⟨d, by omega⟩
      have hCurEq : rowDigest a (913 + 4 * d) 1 =
          (if d = 0 then rowDigest a 43 0 else rowDigest a (16 * pathBlock (d - 1) + 11) 0) := by
        funext k
        have hc := connectedMNK D a hValid ⟨60 + 3 * d, by omega⟩
          (by unfold enabledNK; rw [heCur]; rfl) k.val
          (by rw [heCur]; exact k.isLt) (by rw [heCur]; exact k.isLt)
        rw [heCur] at hc; dsimp only at hc
        split_ifs with hd0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hc; exact hc.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hc; exact hc.symm
      have hLEq : rowDigest a (16 * pathBlock d + 12) 0 = rowDigest a (914 + 4 * d) 0 := by
        funext k
        have hc := connectedMNK D a hValid ⟨61 + 3 * d, by omega⟩
          (by unfold enabledNK; rw [heL]; rfl) k.val
          (by rw [heL]; exact k.isLt) (by rw [heL]; exact k.isLt)
        rw [heL] at hc; exact hc.symm
      have hREq : rowDigest a (16 * pathBlock d) 10 = rowDigest a (914 + 4 * d) 10 := by
        funext k
        have hc := connectedMNK D a hValid ⟨62 + 3 * d, by omega⟩
          (by unfold enabledNK; rw [heR]; rfl) k.val
          (by rw [heR]; exact k.isLt) (by rw [heR]; exact k.isLt)
        rw [heR] at hc; exact hc.symm
      have hBlockOut := node_block_spec_nk D a hValid (pathBlock d)
        (by unfold pathBlock; split_ifs <;> omega) (by unfold node pathBlock; split_ifs <;> omega)
      rw [hBlockOut, hLEq, hREq, B3.pathHash s a secondOcc bitEq]
      obtain ⟨hBitD, hCase0, hCase1⟩ := hPathStep ⟨d, by omega⟩
      have hPrevEq : B3.fold secondOcc (rowDigest a 43 0) d
          (fun i => pathW ⟨i.castSucc.val, by omega⟩) = rowDigest a (913 + 4 * d) 1 := by
        change B3.fold secondOcc (rowDigest a 43 0) d (fun i => pathW ⟨i.val, by omega⟩) = _
        rw [hPrev, hCurEq]
      rw [hPrevEq]
      unfold merkleStep pathW; dsimp only
      have h01 : (0 : M24) ≠ 1 := by decide
      rcases hBitD with h0 | h1
      · have hFalse : decide (cellM a (913 + 4 * d) 0 = 1) = false := by simp [h0, h01]
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hCase0 h0]
      · have hTrue : decide (cellM a (913 + 4 * d) 0 = 1) = true := by simp [h1]
        simp only [hTrue, ↓reduceIte, hCase1 h1]
  -- Nullifier, owner, input/change/recipient notes
  have hNullEq : nullifierNK (rowDigest a 12 0) (noteSalt a 28) = s.nullifier := by
    rw [← pin_nullifier_nk D a hValid]
    funext k
    change nullifierFinalState (rowDigest a 12 0) (noteSalt a 28) k.val = cellM a 427 (0 + k.val)
    rw [Nat.zero_add]
    exact (nullifierFinalRow_nk D a hValid k.val (by omega)).symm
  have hOwnLink : rowDigest a 28 0 = rowDigest a 11 0 := by
    funext k
    have e4 : edgeNK ⟨4, by decide⟩ = ⟨0, 0, ⟨11, 0, 0, 10⟩, ⟨28, 0, 0, 10⟩⟩ := rfl
    have hc := connectedMNK D a hValid ⟨4, by decide⟩ rfl k.val (by rw [e4]; exact k.isLt) (by rw [e4]; exact k.isLt)
    rw [e4] at hc; exact hc.symm
  have hInputNote : rowDigest a 43 0 =
      modelPoseidon24Ops.noteCommitment
        (splitOwner (authDigest (rowDigest a 60 0)) (rowDigest a 12 0))
        inputM s.asset (noteSalt a 28) := by
    have hC0 : rowState a 32 = rowState a 27 := by
      funext i
      have e0 : edgeNK ⟨0, by decide⟩ = ⟨0, 0, ⟨27, 0, 0, 24⟩, ⟨32, 0, 0, 24⟩⟩ := rfl
      have hc := connectedMNK D a hValid ⟨0, by decide⟩ rfl i.val (by rw [e0]; exact i.isLt) (by rw [e0]; exact i.isLt)
      rw [e0] at hc; dsimp only at hc; simp only [Nat.zero_add] at hc; exact hc.symm
    have hNote := note_pair_spec_nk D a hValid 1 (Or.inl rfl) hC0
    dsimp only at hNote
    rw [hNote, hOwnLink, block0_splitOwner D a hValid, hIn44, pin_asset_44_nk D a hValid]
    rfl
  have hChangeNote : s.change =
      modelPoseidon24Ops.noteCommitment (rowDigest a 492 0) changeM s.asset (noteSalt a 492) := by
    have hC3 : rowState a 496 = rowState a 491 := by
      funext i
      have e3 : edgeNK ⟨3, by decide⟩ = ⟨0, 0, ⟨491, 0, 0, 24⟩, ⟨496, 0, 0, 24⟩⟩ := rfl
      have hc := connectedMNK D a hValid ⟨3, by decide⟩ rfl i.val (by rw [e3]; exact i.isLt) (by rw [e3]; exact i.isLt)
      rw [e3] at hc; dsimp only at hc; simp only [Nat.zero_add] at hc; exact hc.symm
    have hNote := note_pair_spec_nk D a hValid 30 (Or.inr (Or.inl rfl)) hC3
    dsimp only at hNote
    rw [← pin_change_nk D a hValid, hNote, hChg508, pin_asset_508_nk D a hValid]
    rfl
  have hRecNote : s.transfer = true → s.recipient =
      modelPoseidon24Ops.noteCommitment (rowDigest a 444 0) paidM s.asset (noteSalt a 444) := by
    intro ht
    have hC2 : rowState a 448 = rowState a 443 := by
      funext i
      have e2 : edgeNK ⟨2, by decide⟩ = ⟨1, 0, ⟨443, 0, 0, 24⟩, ⟨448, 0, 0, 24⟩⟩ := rfl
      have hc := connectedMNK D a hValid ⟨2, by decide⟩
        (by unfold enabledNK; rw [e2]; exact ht) i.val (by rw [e2]; exact i.isLt) (by rw [e2]; exact i.isLt)
      rw [e2] at hc; dsimp only at hc; simp only [Nat.zero_add] at hc; exact hc.symm
    have hNote := note_pair_spec_nk D a hValid 27 (Or.inr (Or.inr ⟨ht, rfl⟩)) hC2
    dsimp only at hNote
    rw [← pin_recipient_nk D a hValid ht, hNote, hPaidTrans ht, pin_asset_460_nk D a hValid ht]
    rfl
  have hPairLeft : rowDigest a 914 0 = rowDigest a 76 0 := by
    funext k
    have e61 : edgeNK ⟨61, by decide⟩ = ⟨0, 0, ⟨914, 0, 0, 10⟩, ⟨76, 0, 0, 10⟩⟩ := rfl
    have hc := connectedMNK D a hValid ⟨61, by decide⟩ rfl k.val (by rw [e61]; exact k.isLt) (by rw [e61]; exact k.isLt)
    rw [e61] at hc; exact hc
  have hPairRight : rowDigest a 914 10 = rowDigest a 64 10 := by
    funext k
    have e62 : edgeNK ⟨62, by decide⟩ = ⟨0, 0, ⟨914, 1, 10, 10⟩, ⟨64, 0, 10, 10⟩⟩ := rfl
    have hc := connectedMNK D a hValid ⟨62, by decide⟩ rfl k.val (by rw [e62]; exact k.isLt) (by rw [e62]; exact k.isLt)
    rw [e62] at hc; exact hc
  have hCur0 : rowDigest a 913 1 = rowDigest a 43 0 := by
    funext k
    have e60 : edgeNK ⟨60, by decide⟩ = ⟨0, 0, ⟨43, 0, 0, 10⟩, ⟨913, 0, 1, 10⟩⟩ := rfl
    have hc := connectedMNK D a hValid ⟨60, by decide⟩ rfl k.val (by rw [e60]; exact k.isLt) (by rw [e60]; exact k.isLt)
    rw [e60] at hc; exact hc.symm
  have hInVal : (readRowsNK s a).inputValue.val = inputM.val := by
    simp only [readRowsNK, rowAmountNK, hIn44]; exact Nat.mod_eq_of_lt hInLt
  have hOutVal : (readRowsNK s a).outputValue.val = paidM.val := by
    cases ht : s.transfer with
    | true => simp only [readRowsNK, rowAmountNK, ht, ↓reduceIte, hPaidTrans ht]; exact Nat.mod_eq_of_lt hPaidLt
    | false =>
      obtain ⟨hpa, _⟩ := hPaidWdr ht
      simp only [readRowsNK, rowAmountNK, ht, Bool.false_eq_true, ↓reduceIte, ← hpa]; exact Nat.mod_eq_of_lt hPaidLt
  have hChgVal : (readRowsNK s a).changeValue.val = changeM.val := by
    simp only [readRowsNK, rowAmountNK, hChg508]; exact Nat.mod_eq_of_lt hChgLt
  have hInCast : ((inputM.val : ℕ) : M24) = inputM := ZMod.natCast_zmod_val inputM
  have hPaidCast : ((paidM.val : ℕ) : M24) = paidM := ZMod.natCast_zmod_val paidM
  have hChgCast : ((changeM.val : ℕ) : M24) = changeM := ZMod.natCast_zmod_val changeM
  have hSalts := derivedSalts_nk D a hValid
  refine ⟨⟨?_, hSalts.1, fun hk => hSalts.2 (by
    unfold publicPaymentOfValidated at hk
    cases ht : s.transfer <;> simp [ht] at hk ⊢)⟩, rfl, rfl, rfl, rfl, rfl⟩
  constructor
  · exact hNullEq
  · rw [hInVal, hOutVal, hChgVal]; exact hBalEq
  · unfold changeCommitmentNK
    rw [hChgVal, hChgCast]
    exact hChangeNote
  · intro hk
    have hf : s.transfer = false := by
      unfold publicPaymentOfValidated at hk
      cases ht : s.transfer <;> simp [ht] at hk ⊢
    simp only [publicPaymentOfValidated, hf, ↓reduceDIte, hOutVal]
    exact congrArg ZMod.val (hPaidWdr hf).1.symm
  · intro hk
    have ht : s.transfer = true := by
      unfold publicPaymentOfValidated at hk
      cases ht : s.transfer <;> simp [ht] at hk ⊢
    simp only [publicPaymentOfValidated, ht, ↓reduceIte, recipientCommitmentNK]
    rw [hOutVal, hPaidCast]
    exact congrArg some (hRecNote ht)
  · intro hsel
    have h913 : cellM a 913 0 = 1 := of_decide_eq_true hsel
    change decide (cellM a 64 22 = 1) = true
    apply decide_eq_true
    apply liftM24_injective
    rw [show liftM24 1 = 1 from map_one _]
    exact (sub_eq_zero.mp (gate.resolve_left (by
      rw [h913, show liftM24 1 = 1 from map_one _]; exact one_ne_zero))).symm
  · unfold inputCommitmentNK SpendWitnessNK.owner
    rw [hInVal, hInCast]
    simp only [readRowsNK, readPairNK, PairLeafB3.selectedCommitment, publicPaymentOfValidated]
    rw [← hInputNote, ← hCur0]
    obtain ⟨hBit0, hCase0, hCase1⟩ := hPathStep 0
    change (if decide (cellM a 913 0 = 1) = true then rowDigest a 64 10 else rowDigest a 76 0) = rowDigest a 913 1
    change cellM a 913 0 = 0 ∨ cellM a 913 0 = 1 at hBit0
    change cellM a 913 0 = 0 → rowDigest a 914 0 = rowDigest a 913 1 at hCase0
    change cellM a 913 0 = 1 → rowDigest a 914 10 = rowDigest a 913 1 at hCase1
    rcases hBit0 with h0 | h1
    · rw [h0, if_neg (by decide : ¬(decide ((0 : M24) = 1) = true))]
      exact hPairLeft.symm.trans (hCase0 h0)
    · rw [h1, if_pos (by decide : decide ((1 : M24) = 1) = true)]
      exact hPairRight.symm.trans (hCase1 h1)
  · unfold inputCommitmentNK SpendWitnessNK.owner
    rw [hInVal, hInCast]
    simp only [readRowsNK, readPairNK, publicPaymentOfValidated]
    rw [← hInputNote]
    have h24 := hFold 24 le_rfl
    simp only [show (24 : ℕ) ≠ 0 by decide, ↓reduceIte] at h24
    have hpb : pathBlock 23 = 56 := rfl
    rw [hpb] at h24
    exact h24.trans (pin_anchor_nk D a hValid)

/-- Existential extraction wrapper matching `V2Model.B3.spendOfAir`. -/
theorem spendOfAirNK (D : Geometry M F G) (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s) (air : Valid (baseNK s D) a) :
    ∃ w : SpendWitnessNK,
      SpendNK (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 60 0 ∧ w.nk = rowDigest a 12 0 ∧
      w.salt = noteSalt a 28 ∧ w.changeSalt = noteSalt a 492 ∧
      w.recipientSalt = noteSalt a 444 :=
  ⟨readRowsNK s a, readRowsNK_valid D u s a hVal air⟩

/-- End-to-end extraction from a listed codeword outside the copy exception (`CheckedNK`). -/
theorem spendOfCheckedNK (D : Geometry M F G) (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s) (c : CheckedNK s D a) :
    ∃ w : SpendWitnessNK, SpendNK (publicPaymentOfValidated u s hVal) w := by
  obtain ⟨w, hw, _⟩ := spendOfAirNK D u s (unpermute perm a) hVal ((exactAirNK s D _).mp (toAirNK s D c))
  exact ⟨w, hw⟩

#print axioms block3_authDigest
#print axioms link138_ak
#print axioms block0_splitOwner
#print axioms derivedSalts_nk
#print axioms spend_values_nk
#print axioms readRowsNK_valid
#print axioms spendOfAirNK
#print axioms spendOfCheckedNK
end V2Model.NK
