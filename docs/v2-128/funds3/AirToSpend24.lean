import P7.Spend
import funds3.AppendInvariant24

/-!
# V2-PIN-2 `f5w24` AIR Witness to `SpendRelation24` and Afterstate Append Correspondence

Closes the AIR-to-spend and verifier-afterstate halves of Items (1) and (3) of
`docs/v2-128/FUNDS2.md`:

From a validated public input `V2.Sound.IOP.Payment.validate u = some s` and a valid
`f5w24` witness `V2.Sound.IOP.Valid (V2.Sound.IOP.Payment.relation s D) a`, proves:

1. **Poseidon2-24 block soundness (`poseidon_block_spec`)**: every active block `b < 57`
   computes `permute24` over `M24` (lifting through `lift_extLinear24`, `lift_fullRound24`,
   `lift_internalRound24` and descending via injectivity of `algebraMap M F`).
2. **Primitive block extraction**:
   - Block `0`: `ownerKey` (`0x41530001`, len `10`);
   - Blocks `1..2`, `27..28` (if transfer), `30..31`: `noteCommitment` (`0x41530003`, len `22`);
   - Blocks `25..26`: `nullifierHash` (`0x41530002`, len `20`);
   - Node blocks `4..24` and `33..56`: `nodeCompress` (`0x41531005`).
3. **Witness extraction (`air_valid_implies_spendRelation24`)**:
   composes `P7/Spend.spend`, copy edges `0..132`, occupancy row `1017`, and 24-level Merkle
   path rows `913, 917, ..., 1005` into an explicit `w : SpendWitness24` satisfying
   `SpendRelation24 poseidon24Ops (publicPaymentOfValidated u s hVal) w`.
4. **Verifier afterstate append correspondence (`air_valid_implies_afterstate_append`)**:
   extracts block `33` (output pair leaf `terminalPairLeaf24 poseidon24Ops pub`) via occupancy
   row `1018` and edges `17..20`, then inducts over blocks `34..53` (edges `21..60`) and
   composes with `verifier_afterstate_preserves_invariant` to prove:
   - `s.nextRoot = appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf 20`,
   - `carry s < 20 → s.after (carry s) = appendChain ... (carry s)`, and
   - `FrontierInv ... leaves u.current u.frontier → FrontierInv ... (leaves ++ [pairLeaf]) s.nextRoot s.after`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds3.AirToSpend24

open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open V2.Funds3.AppendInvariant24

/-! ## 1. Base-Field Cell Extraction and `payment` Unpacking -/

/-- Base-field cell value `M24` at logical row `r` and column `j` of a witness `a : Witness M`. -/
noncomputable def cellM (a : Witness M) (r j : Nat) : M24 :=
  a ⟨j % 27, by omega⟩ (number.symm ⟨r % 1024, by omega⟩)

/-- 24-lane state over `M24` read from row `r` of witness `a`. -/
noncomputable def rowState (a : Witness M) (r : Nat) : State24 :=
  fun i => cellM a r i.val

/-- 10-limb digest over `M24` read from row `r` starting at column `start`. -/
noncomputable def rowDigest (a : Witness M) (r start : Nat) : Digest24 :=
  fun i => cellM a r (start + i.val)

private theorem geom_b_eq_algebraMap (D : Geometry M F G) :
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
  rfl

theorem row_eq_liftState24 (D : Geometry M F G) (a : Witness M) (r : Nat) (k : Nat) (hk : k < 24) :
    cell (ordered D a) r k = liftState24 (rowState a r) k := by
  unfold liftState24 rowState
  simp only [hk, ↓reduceDIte]
  exact cell_ordered_eq_lift D a r k

/-- Any copy link `i : Link` enabled under `s` equates base-field `cellM` values directly. -/
theorem connectedM {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (i : Link) (on : enabled s i = true)
    (k : Nat) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :
    cellM a (edge i).src.r ((edge i).src.start + k) =
    cellM a (edge i).dst.r ((edge i).dst.start + k) := by
  have hF := connected s (ordered D a) i (h.2 i) on k hs hd
  rw [cell_ordered_eq_lift, cell_ordered_eq_lift] at hF
  exact liftM24_injective hF

private theorem liftM24_natCast (n : Nat) : liftM24 (n : M24) = (n : F) := by
  unfold liftM24
  exact map_natCast liftM24Hom n

private theorem nat_mem_small (n : Nat) : (n : F) ∈ small :=
  ⟨(n : M), by simp⟩

private theorem alg_mem_small (x : M) : algebraMap M F x ∈ small :=
  ⟨x, rfl⟩

private theorem occupancy_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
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

private theorem initial_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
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

private theorem digests_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r : Nat) (k : Fin 10) :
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

private theorem scalar_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
    scalar s r (cell (ordered D a) r) i ∈ small := by
  have hc := fun col => smallCells D a r col
  unfold scalar
  split_ifs <;> first | exact small.sub_mem (hc _) (alg_mem_small _) | exact small.zero_mem

/-- Every lane `i < 96` of `payment s r (v r) (v (r+1)) (v (r ^^^ 12))` lies in `small`. -/
private theorem payment_low {s : Statement} (D : Geometry M F G) (a : Witness M) (r i : Nat) :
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

/-! ## 2. Poseidon2-24 Block Soundness (`b < 57`) -/

private theorem pack_sub (f g : State) (k : Nat) :
    pack (fun i => f i - g i) k = pack f k - pack g k := by
  unfold pack
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem poseidon_lane_zero {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (r : Nat) (hr : r < 1024) (hb : r / 16 < 57) (hl : r % 16 < 11)
    (g : Nat) (hg : g < 7) :
    let values := step (r % 16) (cell (ordered D a) r) (cell (ordered D a) (r ^^^ 12))
    if g < 6 then pack (cell (ordered D a) (r + 1)) g - pack values.1 g = 0
    else pack values.2 0 = 0 := by
  have z := h.1 (number.symm ⟨r, hr⟩) ⟨g, by omega⟩
  simp only [relation, lanes, Equiv.apply_symm_apply, hg, ↓reduceIte, poseidon, hb, hl, and_self] at z
  split_ifs at z ⊢ <;> exact z

private theorem unpack_state_eq (D : Geometry M F G) (a : Witness M) (r : Nat) (z : State24)
    (hPack : ∀ g < 6, pack (cell (ordered D a) r) g - pack (liftState24 z) g = 0) :
    rowState a r = z := by
  funext i
  let g := i.val / 4
  have hg : g < 6 := by omega
  have hSub : pack (fun j => cell (ordered D a) r j - liftState24 z j) g = 0 := by
    rw [pack_sub]; exact hPack g hg
  have hLow : ∀ k : Fin 4, cell (ordered D a) r (4 * g + k.val) - liftState24 z (4 * g + k.val) ∈ small := by
    intro k
    have hlt : 4 * g + k.val < 24 := by omega
    refine small.sub_mem (smallCells D a r _) ?_
    unfold liftState24 liftM24 liftM24Hom
    simp only [hlt, ↓reduceDIte]
    exact ⟨z ⟨4 * g + k.val, hlt⟩, rfl⟩
  have h0 := V2.Sound.IOP.Payment.unpack _ g hLow hSub ⟨i.val % 4, by omega⟩
  rw [show 4 * g + i.val % 4 = i.val by omega, sub_eq_zero,
      cell_ordered_eq_lift, liftState24] at h0
  simp only [i.isLt, ↓reduceDIte] at h0
  exact liftM24_injective h0

private theorem partialRound_congr {r : Nat} {z1 z2 : State} {u1 u2 : F}
    (hz : ∀ k < 24, z1 k = z2 k) (hu : u1 = u2) (i : Fin 24) :
    partialRound r z1 u1 i.val = partialRound r z2 u2 i.val := by
  subst hu
  unfold partialRound
  have hY : ∀ j : Fin 24,
      (if j.val = 0 then (u1 + ((partialConstants[r]?.getD 0 : Nat) : F)) ^ 5 else z1 j.val) =
      (if j.val = 0 then (u1 + ((partialConstants[r]?.getD 0 : Nat) : F)) ^ 5 else z2 j.val) := by
    intro j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte, hz j.val j.isLt]
  have hS : (∑ j : Fin 24, if j.val = 0 then (u1 + ((partialConstants[r]?.getD 0 : Nat) : F)) ^ 5 else z1 j.val) =
      (∑ j : Fin 24, if j.val = 0 then (u1 + ((partialConstants[r]?.getD 0 : Nat) : F)) ^ 5 else z2 j.val) :=
    Finset.sum_congr rfl fun j _ => hY j
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, hS]
  · simp only [hi, ↓reduceIte, hS, hz i.val i.isLt]

private theorem full_congr {r : Nat} {z1 z2 : State} (hz : ∀ k < 24, z1 k = z2 k) (i : Fin 24) :
    full r z1 i.val = full r z2 i.val := by
  unfold full
  apply external_congr
  intro k hk
  rw [hz k hk]

private theorem pack_congr {z1 z2 : State} (g : Nat) (hg : g < 6) (h : ∀ k < 24, z1 k = z2 k) :
    pack z1 g = pack z2 g := by
  unfold pack
  apply Finset.sum_congr rfl
  intro i _
  rw [h (4 * g + i.val) (by omega)]

private theorem lift_full_step (r : Nat) (z : State24) (k : Nat) (hk : k < 24) :
    full r (liftState24 z) k = liftState24 (fullRound24 (extRc24 r) z) k := by
  unfold liftState24
  simp only [hk, ↓reduceDIte]
  exact (lift_fullRound24 r z ⟨k, hk⟩).symm

private theorem lift_partial_step (r : Nat) (z : State24) (k : Nat) (hk : k < 24) :
    partialRound r (liftState24 z) (liftState24 z 0) k =
      liftState24 (internalRound24 (intRc24 r) z) k := by
  unfold liftState24
  simp only [hk, ↓reduceDIte]
  exact (lift_internalRound24 r z ⟨k, hk⟩).symm

private theorem step_full2 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (r : Nat) (hr : r < 1024) (hb : r / 16 < 57) (hl : r % 16 < 11)
    (rIdx : Nat)
    (hStep : ∀ g < 6, pack (step (r % 16) (cell (ordered D a) r) (cell (ordered D a) (r ^^^ 12))).1 g =
      pack (full (rIdx + 1) (full rIdx (cell (ordered D a) r))) g) :
    rowState a (r + 1) =
      fullRound24 (extRc24 (rIdx + 1)) (fullRound24 (extRc24 rIdx) (rowState a r)) := by
  apply unpack_state_eq D a (r + 1)
  intro g hg
  have hP := poseidon_lane_zero D a h r hr hb hl g (by omega)
  simp only [hg, ↓reduceIte] at hP
  rw [hStep g hg] at hP
  rw [← hP]
  congr 1
  apply pack_congr g hg
  intro k hk
  have hMid : ∀ j < 24, full rIdx (cell (ordered D a) r) j =
      liftState24 (fullRound24 (extRc24 rIdx) (rowState a r)) j :=
    fun j hj => (full_congr (fun m hm => row_eq_liftState24 D a r m hm) ⟨j, hj⟩).trans
      (lift_full_step rIdx (rowState a r) j hj)
  exact ((full_congr hMid ⟨k, hk⟩).trans
    (lift_full_step (rIdx + 1) (fullRound24 (extRc24 rIdx) (rowState a r)) k hk)).symm

private theorem step_quad4 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b l : Nat) (hb : b < 57) (hl2 : 2 ≤ l) (hl5 : l ≤ 5) :
    let r := 16 * b + l
    let rIdx := 4 * (l - 2)
    rowState a (r + 1) = applyInternalRounds24 rIdx 4 (rowState a r) := by
  intro r rIdx
  have hr : r < 1024 := by omega
  have hdiv : r / 16 = b := by omega
  have hmod : r % 16 = l := by omega
  -- First unpack g = 6 to get the 3 witness equations z 24 = u 0, z 25 = v 0, z 26 = w 0
  set z0 := rowState a r
  set z1 := internalRound24 (intRc24 rIdx) z0
  set z2 := internalRound24 (intRc24 (rIdx + 1)) z1
  set z3 := internalRound24 (intRc24 (rIdx + 2)) z2
  set z4 := internalRound24 (intRc24 (rIdx + 3)) z3
  set u := partialRound rIdx (cell (ordered D a) r) (cell (ordered D a) r 0)
  have huEq : ∀ k < 24, u k = liftState24 z1 k := by
    intro k hk
    unfold u
    exact (partialRound_congr (fun j hj => row_eq_liftState24 D a r j hj)
          (row_eq_liftState24 D a r 0 (by decide)) ⟨k, hk⟩).trans
      (lift_partial_step rIdx z0 k hk)
  have hAux := poseidon_lane_zero D a h r hr (by omega) (by omega) 6 (by decide)
  simp only [show ¬ (6 < 6) by decide, ↓reduceIte, hmod, step,
    show ¬ (l = 0) by omega, show ¬ (l = 1) by omega, hl5] at hAux
  unfold quad at hAux
  dsimp only at hAux
  let auxFn : State := fun k => match k with
      | 0 => cell (ordered D a) r 24 - u 0
      | 1 => cell (ordered D a) r 25 - partialRound (rIdx + 1) u (cell (ordered D a) r 24) 0
      | 2 => cell (ordered D a) r 26 - partialRound (rIdx + 2) (partialRound (rIdx + 1) u (cell (ordered D a) r 24)) (cell (ordered D a) r 25) 0
      | _ => 0
  have hAuxLow : ∀ k : Fin 4, auxFn (4 * 0 + k.val) ∈ small := by
    have hPRSmall : ∀ r' (st : State) (w : F), (∀ j < 24, st j ∈ small) → w ∈ small →
        ∀ j < 24, partialRound r' st w j ∈ small := by
      intro r' st w hst hw j hj
      unfold partialRound
      have hY : ∀ m : Fin 24, (if m.val = 0 then (w + ((partialConstants[r']?.getD 0 : Nat) : F)) ^ 5 else st m.val) ∈ small := by
        intro m
        split_ifs
        · exact small.pow_mem (small.add_mem hw (nat_mem_small _)) 5
        · exact hst m.val m.isLt
      have hS : (∑ m : Fin 24, if m.val = 0 then (w + ((partialConstants[r']?.getD 0 : Nat) : F)) ^ 5 else st m.val) ∈ small :=
        small.sum_mem fun m _ => hY m
      split_ifs
      · exact small.sub_mem hS (small.mul_mem (nat_mem_small 2) (hY ⟨0, by decide⟩))
      · exact small.add_mem hS (small.mul_mem (small.pow_mem (nat_mem_small 2) _) (hY ⟨j, hj⟩))
    have huS : ∀ j < 24, u j ∈ small :=
      hPRSmall rIdx _ _ (fun j _ => smallCells D a r j) (smallCells D a r 0)
    have hvS : ∀ j < 24, partialRound (rIdx + 1) u (cell (ordered D a) r 24) j ∈ small :=
      hPRSmall (rIdx + 1) _ _ huS (smallCells D a r 24)
    have hwS : ∀ j < 24, partialRound (rIdx + 2) (partialRound (rIdx + 1) u (cell (ordered D a) r 24)) (cell (ordered D a) r 25) j ∈ small :=
      hPRSmall (rIdx + 2) _ _ hvS (smallCells D a r 25)
    intro k
    fin_cases k
    · exact small.sub_mem (smallCells D a r 24) (huS 0 (by decide))
    · exact small.sub_mem (smallCells D a r 25) (hvS 0 (by decide))
    · exact small.sub_mem (smallCells D a r 26) (hwS 0 (by decide))
    · exact small.zero_mem
  have hAuxPack : pack auxFn 0 = 0 := hAux
  have hz24 : cell (ordered D a) r 24 = liftState24 z1 0 := by
    have h0 := V2.Sound.IOP.Payment.unpack auxFn 0 hAuxLow hAuxPack ⟨0, by decide⟩
    change cell (ordered D a) r 24 - u 0 = 0 at h0
    rw [sub_eq_zero.mp h0, huEq 0 (by decide)]
  set v := partialRound (rIdx + 1) u (cell (ordered D a) r 24)
  have hvEq : ∀ k < 24, v k = liftState24 z2 k := by
    intro k hk
    unfold v
    exact (partialRound_congr huEq hz24 ⟨k, hk⟩).trans (lift_partial_step (rIdx + 1) z1 k hk)
  have hz25 : cell (ordered D a) r 25 = liftState24 z2 0 := by
    have h1 := V2.Sound.IOP.Payment.unpack auxFn 0 hAuxLow hAuxPack ⟨1, by decide⟩
    change cell (ordered D a) r 25 - v 0 = 0 at h1
    rw [sub_eq_zero.mp h1, hvEq 0 (by decide)]
  set w := partialRound (rIdx + 2) v (cell (ordered D a) r 25)
  have hwEq : ∀ k < 24, w k = liftState24 z3 k := by
    intro k hk
    unfold w
    exact (partialRound_congr hvEq hz25 ⟨k, hk⟩).trans (lift_partial_step (rIdx + 2) z2 k hk)
  have hz26 : cell (ordered D a) r 26 = liftState24 z3 0 := by
    have h2 := V2.Sound.IOP.Payment.unpack auxFn 0 hAuxLow hAuxPack ⟨2, by decide⟩
    change cell (ordered D a) r 26 - w 0 = 0 at h2
    rw [sub_eq_zero.mp h2, hwEq 0 (by decide)]
  -- Now unpack g = 0..5 to get rowState a (r + 1) = z4
  apply unpack_state_eq D a (r + 1)
  intro g hg
  have hP := poseidon_lane_zero D a h r hr (by omega) (by omega) g (by omega)
  simp only [hg, ↓reduceIte, hmod, step, show ¬ (l = 0) by omega, show ¬ (l = 1) by omega, hl5] at hP
  rw [← hP]
  congr 1
  unfold quad
  dsimp only
  apply pack_congr g hg
  intro k hk
  exact ((partialRound_congr hwEq hz26 ⟨k, hk⟩).trans (lift_partial_step (rIdx + 3) z3 k hk)).symm

private theorem step_pair2 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b l : Nat) (hb : b < 57) (hl6 : 6 ≤ l) (hl8 : l ≤ 8) :
    let r := 16 * b + l
    let rIdx := 16 + 2 * (l - 6)
    rowState a (r + 1) = applyInternalRounds24 rIdx 2 (rowState a r) := by
  intro r rIdx
  have hr : r < 1024 := by omega
  have hmod : r % 16 = l := by omega
  set z0 := rowState a r
  set z1 := internalRound24 (intRc24 rIdx) z0
  apply unpack_state_eq D a (r + 1)
  intro g hg
  have hP := poseidon_lane_zero D a h r hr (by omega) (by omega) g (by omega)
  simp only [hg, ↓reduceIte, hmod, step,
    show ¬ (l = 0) by omega, show ¬ (l = 1) by omega, show ¬ (l ≤ 5) by omega, hl8] at hP
  rw [← hP]
  congr 1
  apply pack_congr g hg
  intro k hk
  have huEq : ∀ j < 24, partialRound rIdx (cell (ordered D a) r) (cell (ordered D a) r 0) j = liftState24 z1 j :=
    fun j hj => (partialRound_congr (fun m hm => row_eq_liftState24 D a r m hm)
          (row_eq_liftState24 D a r 0 (by decide)) ⟨j, hj⟩).trans (lift_partial_step rIdx z0 j hj)
  exact ((partialRound_congr huEq (huEq 0 (by decide)) ⟨k, hk⟩).trans (lift_partial_step (rIdx + 1) z1 k hk)).symm

private theorem xor12_mul16 (b : Nat) : (16 * b) ^^^ 12 = 16 * b + 12 := by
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

/-- **Poseidon2-24 block soundness**: for every active block `b < 57`, row `16 * b + 11` holds
the exact 30-round `permute24` output applied to the row-0 state with rate-14 absorption of
row `16 * b + 12`. -/
theorem poseidon_block_spec {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) :
    rowState a (16 * b + 11) =
      permute24 (fun i : Fin 24 =>
        if i.val < 14 then cellM a (16 * b) i.val + cellM a (16 * b + 12) i.val
        else cellM a (16 * b) i.val) := by
  let init : State24 := fun i =>
    if i.val < 14 then cellM a (16 * b) i.val + cellM a (16 * b + 12) i.val
    else cellM a (16 * b) i.val
  have hRow0 : rowState a (16 * b + 1) =
      fullRound24 (extRc24 1) (fullRound24 (extRc24 0) (extLinear24 init)) := by
    apply unpack_state_eq D a (16 * b + 1)
    intro g hg
    have hP := poseidon_lane_zero D a h (16 * b) (by omega) (by omega) (by omega) g (by omega)
    simp only [hg, ↓reduceIte, show (16 * b) % 16 = 0 by omega, step, xor12_mul16] at hP
    rw [← hP]
    congr 1
    apply pack_congr g hg
    intro k hk
    have hExt : ∀ j < 24,
        external (fun i => if i < 14 then cell (ordered D a) (16 * b) i + cell (ordered D a) (16 * b + 12) i
          else cell (ordered D a) (16 * b) i) j = liftState24 (extLinear24 init) j := by
      intro j hj
      have hIn : ∀ m < 24,
          (if m < 14 then cell (ordered D a) (16 * b) m + cell (ordered D a) (16 * b + 12) m
           else cell (ordered D a) (16 * b) m) = liftState24 init m := by
        intro m hm
        unfold liftState24 init liftM24
        simp only [hm, ↓reduceDIte]
        by_cases hm14 : m < 14
        · simp only [hm14, ↓reduceIte, cell_ordered_eq_lift, liftM24, map_add]
        · simp only [hm14, ↓reduceIte, cell_ordered_eq_lift, liftM24]
      rw [external_congr hIn ⟨j, hj⟩]
      unfold liftState24
      simp only [hj, ↓reduceDIte]
      exact (lift_extLinear24 init ⟨j, hj⟩).symm
    have hMid : ∀ j < 24,
        full 0 (external (fun i => if i < 14 then cell (ordered D a) (16 * b) i + cell (ordered D a) (16 * b + 12) i
          else cell (ordered D a) (16 * b) i)) j =
        liftState24 (fullRound24 (extRc24 0) (extLinear24 init)) j :=
      fun j hj => (full_congr hExt ⟨j, hj⟩).trans (lift_full_step 0 (extLinear24 init) j hj)
    exact ((full_congr hMid ⟨k, hk⟩).trans (lift_full_step 1 (fullRound24 (extRc24 0) (extLinear24 init)) k hk)).symm
  have hRow1 : rowState a (16 * b + 2) =
      fullRound24 (extRc24 3) (fullRound24 (extRc24 2) (rowState a (16 * b + 1))) := by
    have := step_full2 D a h (16 * b + 1) (by omega) (by omega) (by omega) 2 (fun g _ => by
      simp [show (16 * b + 1) % 16 = 1 by omega, step])
    simpa [Nat.add_assoc] using this
  have hRow2 := step_quad4 D a h b 2 hb (by decide) (by decide)
  have hRow3 := step_quad4 D a h b 3 hb (by decide) (by decide)
  have hRow4 := step_quad4 D a h b 4 hb (by decide) (by decide)
  have hRow5 := step_quad4 D a h b 5 hb (by decide) (by decide)
  have hRow6 := step_pair2 D a h b 6 hb (by decide) (by decide)
  have hRow7 := step_pair2 D a h b 7 hb (by decide) (by decide)
  have hRow8 := step_pair2 D a h b 8 hb (by decide) (by decide)
  have hRow9 : rowState a (16 * b + 10) =
      fullRound24 (extRc24 5) (fullRound24 (extRc24 4) (rowState a (16 * b + 9))) := by
    have := step_full2 D a h (16 * b + 9) (by omega) (by omega) (by omega) 4 (fun g _ => by
      simp [show (16 * b + 9) % 16 = 9 by omega, step])
    simpa [Nat.add_assoc] using this
  have hRow10 : rowState a (16 * b + 11) =
      fullRound24 (extRc24 7) (fullRound24 (extRc24 6) (rowState a (16 * b + 10))) := by
    have := step_full2 D a h (16 * b + 10) (by omega) (by omega) (by omega) 6 (fun g _ => by
      simp [show (16 * b + 10) % 16 = 10 by omega, step])
    simpa [Nat.add_assoc] using this
  dsimp only at hRow2 hRow3 hRow4 hRow5 hRow6 hRow7 hRow8
  rw [hRow10, hRow9, hRow8, hRow7, hRow6, hRow5, hRow4, hRow3, hRow2, hRow1, hRow0]
  rfl

/-! ## 3. Primitive Block Extraction (`nodeCompress`, `ownerKey`, `nullifierHash`, `noteCommitment`) -/

private theorem chunk_zero_tail {s : Statement} (D : Geometry M F G) (a : Witness M)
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

private theorem initial_zero_eq {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (i : Nat) (hi : i < 24) :
    initial s b (cell (ordered D a) (16 * b)) i = 0 := by
  have hz := payment_zero D a h (16 * b) (by omega) i (by omega)
  simp only [payment, hi, show ¬ (16 * b = 1017 ∨ 16 * b = 1018) by omega,
    show (16 * b) % 16 = 0 by omega, show (16 * b) / 16 = b by omega, ↓reduceIte] at hz
  exact hz

/-- Every node block (`4 ≤ b < 25 ∨ 33 ≤ b < 57`) computes `poseidon24Ops.nodeCompress`. -/
theorem node_block_spec {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hb : b < 57) (hNode : node b) :
    rowDigest a (16 * b + 11) 0 =
      poseidon24Ops.nodeCompress (rowDigest a (16 * b + 12) 0) (rowDigest a (16 * b) 10) := by
  have hPerm := poseidon_block_spec D a h b hb
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  change rowState a (16 * b + 11) ⟨k.val, by omega⟩ = _
  rw [hPerm]
  unfold poseidon24Ops digestOfState24
  dsimp only
  congr 1
  funext i
  have hInit := initial_zero_eq D a h b hb i.val i.isLt
  unfold initial at hInit
  simp only [hNode, ↓reduceIte] at hInit
  have hNotFixed : ¬ fixed s b := by unfold node fixed at *; omega
  have hChunk : chunk s b = 10 := by
    unfold chunk
    simp only [hNotFixed, show ¬ (b = 26) by unfold node at hNode; omega,
      show ¬ (b = 2 ∨ b = 31 ∨ b = 28) by unfold node at hNode; omega,
      show b = 0 ∨ node b from Or.inr hNode, ↓reduceIte]
  by_cases h10 : i.val < 10
  · simp only [show ¬ (10 ≤ i.val ∧ i.val < 20) by omega, show ¬ (i.val = 23) by omega,
      ↓reduceIte, sub_zero] at hInit
    rw [cell_ordered_eq_lift] at hInit
    have h0 : cellM a (16 * b) i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
    simp only [show i.val < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add]
  · by_cases h20 : i.val < 20
    · by_cases h14 : i.val < 14
      · have hT := chunk_zero_tail D a h b hb i.val (by rw [hChunk]; omega) i.isLt
        simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte, hT, add_zero]
        congr 1; omega
      · simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte]
        congr 1; omega
    · simp only [show ¬ (10 ≤ i.val ∧ i.val < 20) by omega, ↓reduceIte] at hInit
      rw [cell_ordered_eq_lift] at hInit
      simp only [show ¬ (i.val < 14) by omega, h10, h20, ↓reduceIte, ↓reduceDIte]
      by_cases h23 : i.val = 23
      · simp only [h23, ↓reduceIte] at hInit ⊢
        exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
      · simp only [h23, ↓reduceIte, sub_zero] at hInit ⊢
        exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)

/-- Block `0` computes `poseidon24Ops.ownerKey (rowDigest a 12 0)`. -/
theorem block0_ownerKey {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) :
    rowDigest a 11 0 = poseidon24Ops.ownerKey (rowDigest a 12 0) := by
  have hPerm := poseidon_block_spec D a h 0 (by decide)
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  change rowState a 11 ⟨k.val, by omega⟩ = _
  rw [show (11 : Nat) = 16 * 0 + 11 by rfl, hPerm]
  unfold poseidon24Ops digestOfState24
  dsimp only
  congr 1
  funext i
  have hInit := initial_zero_eq D a h 0 (by decide) i.val i.isLt
  unfold initial at hInit
  simp only [show ¬ node 0 by unfold node; decide,
    show ¬ fixed s 0 by unfold fixed; simp,
    show ¬ note s 0 by unfold note; simp,
    ↓reduceIte, or_true, true_or] at hInit
  rw [cell_ordered_eq_lift] at hInit
  have hChunk0 : chunk s 0 = 10 := by unfold chunk fixed node; simp
  by_cases h10 : i.val < 10
  · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
    have h0 : cellM a 0 i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
    simp only [show i.val < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add]
  · by_cases h14 : i.val < 14
    · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
      have h0 : cellM a 0 i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      have hT := chunk_zero_tail D a h 0 (by decide) i.val (by rw [hChunk0]; omega) i.isLt
      simp only [h14, h10, show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, ↓reduceDIte, h0, hT, add_zero]
    · simp only [h14, h10, ↓reduceIte, ↓reduceDIte]
      by_cases hi14 : i.val = 14
      · simp only [hi14, ↓reduceIte] at hInit ⊢
        exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
      · by_cases hi15 : i.val = 15
        · simp only [hi15, show (15 : Nat) ≠ 14 by decide, ↓reduceIte] at hInit ⊢
          exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
        · simp only [hi14, hi15, ↓reduceIte, sub_zero] at hInit ⊢
          exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)

/-- Blocks `25..26` compute `poseidon24Ops.nullifierHash`. -/
theorem block25_26_nullifier {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) :
    let sk : Digest24 := rowDigest a 412 0
    let salt : Digest24 := fun i => if i.val < 4 then cellM a 412 (10 + i.val) else cellM a 428 (i.val - 4)
    rowDigest a 427 0 = poseidon24Ops.nullifierHash sk salt := by
  intro sk salt
  have hP1 := poseidon_block_spec D a h 25 (by decide)
  have hP2 := poseidon_block_spec D a h 26 (by decide)
  have hChain : rowState a 416 = rowState a 411 := by
    funext i
    have hc : cellM a 416 (0 + i.val) = cellM a 411 (0 + i.val) :=
      (connectedM D a h 1 rfl i.val i.isLt i.isLt).symm
    rwa [Nat.zero_add] at hc
  have hB1 : (fun i : Fin 24 =>
      if i.val < 14 then cellM a 400 i.val + cellM a 412 i.val else cellM a 400 i.val) =
      (fun i : Fin 24 =>
        if h1 : i.val < 10 then sk ⟨i.val, h1⟩
        else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
        else if i.val = 14 then (0x41530002 : M24)
        else if i.val = 15 then (20 : M24)
        else 0) := by
    funext i
    have hInit := initial_zero_eq D a h 25 (by decide) i.val i.isLt
    unfold initial at hInit
    simp only [show ¬ node 25 by unfold node; decide,
      show ¬ fixed s 25 by unfold fixed; simp,
      show ¬ note s 25 by unfold note; simp,
      show (25 : Nat) ≠ 0 by decide, ↓reduceIte, or_true] at hInit
    rw [cell_ordered_eq_lift] at hInit
    by_cases h10 : i.val < 10
    · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
      have h0 : cellM a 400 i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i.val < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add]
      unfold sk rowDigest; rw [Nat.zero_add]
    · by_cases h14 : i.val < 14
      · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
        have h0 : cellM a 400 i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
        simp only [h14, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add, salt,
          show i.val - 10 < 4 by omega, show 10 + (i.val - 10) = i.val by omega]
      · simp only [h14, h10, ↓reduceIte, ↓reduceDIte]
        by_cases hi14 : i.val = 14
        · simp only [hi14, ↓reduceIte] at hInit ⊢
          exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
        · by_cases hi15 : i.val = 15
          · simp only [hi15, show (15 : Nat) ≠ 14 by decide, ↓reduceIte] at hInit ⊢
            exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
          · simp only [hi14, hi15, ↓reduceIte, sub_zero] at hInit ⊢
            exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
  have hChunk26 : chunk s 26 = 6 := by unfold chunk fixed node; simp
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  change rowState a 427 ⟨k.val, by omega⟩ = _
  rw [show (427 : Nat) = 16 * 26 + 11 by rfl, hP2]
  unfold poseidon24Ops digestOfState24
  dsimp only
  congr 1
  funext i
  have hSt : cellM a 416 i.val = permute24 (fun i : Fin 24 =>
        if h1 : i.val < 10 then sk ⟨i.val, h1⟩
        else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
        else if i.val = 14 then (0x41530002 : M24)
        else if i.val = 15 then (20 : M24)
        else 0) i := by
    have h1 := congrFun hChain i
    change cellM a 416 i.val = rowState a (16 * 25 + 11) i at h1
    rw [h1, hP1, hB1]
  by_cases h6 : i.val < 6
  · simp only [show i.val < 14 by omega, h6, ↓reduceIte, ↓reduceDIte, hSt, salt,
      show ¬ (i.val + 4 < 4) by omega, show i.val + 4 - 4 = i.val by omega]
  · by_cases h14 : i.val < 14
    · have hT := chunk_zero_tail D a h 26 (by decide) i.val (by rw [hChunk26]; omega) i.isLt
      simp only [h14, h6, ↓reduceIte, ↓reduceDIte, hSt, hT, add_zero]
    · simp only [h14, h6, ↓reduceIte, ↓reduceDIte, hSt]

/-- Generic 2-block note commitment extractor for `b ∈ {1, 27 (transfer), 30}`. -/
theorem note_pair_spec {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (b : Nat) (hbNote : note s b)
    (hChain : rowState a (16 * (b + 1)) = rowState a (16 * b + 11)) :
    let owner : Digest24 := rowDigest a (16 * b + 12) 0
    let salt : Digest24 := fun i =>
      if i.val < 4 then cellM a (16 * b + 12) (10 + i.val)
      else cellM a (16 * (b + 1) + 12) (i.val - 4)
    let valM : M24 := cellM a (16 * (b + 1) + 12) 6
    let assetM : M24 := cellM a (16 * (b + 1) + 12) 7
    rowDigest a (16 * (b + 1) + 11) 0 =
      poseidon24Ops.noteCommitment owner valM assetM salt := by
  intro owner salt valM assetM
  have hbCases : b = 1 ∨ b = 30 ∨ (s.transfer = true ∧ b = 27) := hbNote
  have hbLt : b < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  have hb1Lt : b + 1 < 57 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
  have hP1 := poseidon_block_spec D a h b hbLt
  have hP2 := poseidon_block_spec D a h (b + 1) hb1Lt
  have hB1 : (fun i : Fin 24 =>
      if i.val < 14 then cellM a (16 * b) i.val + cellM a (16 * b + 12) i.val else cellM a (16 * b) i.val) =
      (fun i : Fin 24 =>
        if h1 : i.val < 10 then owner ⟨i.val, h1⟩
        else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
        else if i.val = 14 then (0x41530003 : M24)
        else if i.val = 15 then (22 : M24)
        else 0) := by
    funext i
    have hInit := initial_zero_eq D a h b hbLt i.val i.isLt
    unfold initial at hInit
    have hNotNode : ¬ node b := by unfold node; rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
    have hNotFixed : ¬ fixed s b := by
      unfold fixed
      rcases hbCases with rfl | rfl | ⟨ht, rfl⟩
      · simp
      · simp
      · simp [ht]
    have hNe0 : b ≠ 0 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
    have hNe25 : b ≠ 25 := by rcases hbCases with rfl | rfl | ⟨_, rfl⟩ <;> decide
    simp only [hNotNode, hNotFixed, hbNote, hNe0, hNe25, ↓reduceIte, or_true, true_or, false_or] at hInit
    rw [cell_ordered_eq_lift] at hInit
    by_cases h10 : i.val < 10
    · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
      have h0 : cellM a (16 * b) i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i.val < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add]
      unfold owner rowDigest; rw [Nat.zero_add]
    · by_cases h14 : i.val < 14
      · simp only [show i.val ≠ 14 by omega, show i.val ≠ 15 by omega, ↓reduceIte, sub_zero] at hInit
        have h0 : cellM a (16 * b) i.val = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
        simp only [h14, h10, ↓reduceIte, ↓reduceDIte, h0, zero_add, salt,
          show i.val - 10 < 4 by omega, show 10 + (i.val - 10) = i.val by omega]
      · simp only [h14, h10, ↓reduceIte, ↓reduceDIte]
        by_cases hi14 : i.val = 14
        · simp only [hi14, ↓reduceIte] at hInit ⊢
          exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
        · by_cases hi15 : i.val = 15
          · simp only [hi15, show (15 : Nat) ≠ 14 by decide, ↓reduceIte] at hInit ⊢
            exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
          · simp only [hi14, hi15, ↓reduceIte, sub_zero] at hInit ⊢
            exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
  have hChunk2 : chunk s (b + 1) = 8 := by
    unfold chunk fixed
    rcases hbCases with rfl | rfl | ⟨ht, rfl⟩
    · simp
    · simp
    · simp [ht]
  funext k
  unfold rowDigest
  rw [Nat.zero_add]
  change rowState a (16 * (b + 1) + 11) ⟨k.val, by omega⟩ = _
  rw [hP2]
  unfold poseidon24Ops digestOfState24
  dsimp only
  congr 1
  funext i
  have hSt : cellM a (16 * (b + 1)) i.val = permute24 (fun i : Fin 24 =>
        if h1 : i.val < 10 then owner ⟨i.val, h1⟩
        else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
        else if i.val = 14 then (0x41530003 : M24)
        else if i.val = 15 then (22 : M24)
        else 0) i := by
    have h1 := congrFun hChain i
    change cellM a (16 * (b + 1)) i.val = rowState a (16 * b + 11) i at h1
    rw [h1, hP1, hB1]
  by_cases h6 : i.val < 6
  · simp only [show i.val < 14 by omega, h6, ↓reduceIte, ↓reduceDIte, hSt, salt,
      show ¬ (i.val + 4 < 4) by omega, show i.val + 4 - 4 = i.val by omega]
  · by_cases hEq6 : i.val = 6
    · rw [hSt]
      simp only [hEq6, show (6 : Nat) < 14 by decide, show ¬ (6 < 6) by decide, ↓reduceIte, ↓reduceDIte, valM]
    · by_cases hEq7 : i.val = 7
      · rw [hSt]
        simp only [hEq7, show (7 : Nat) < 14 by decide, show ¬ (7 < 6) by decide, show (7 : Nat) ≠ 6 by decide, ↓reduceIte, ↓reduceDIte, assetM]
      · by_cases h14 : i.val < 14
        · have hT := chunk_zero_tail D a h (b + 1) hb1Lt i.val (by rw [hChunk2]; omega) i.isLt
          simp only [h14, h6, hEq6, hEq7, ↓reduceIte, ↓reduceDIte, hSt, hT, add_zero]
        · simp only [h14, h6, hEq6, hEq7, ↓reduceIte, ↓reduceDIte, hSt]

/-! ## 4. Digest and Scalar Pinning Helpers -/

private theorem digest_pin_11 {s : Statement} (D : Geometry M F G) (a : Witness M)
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

private theorem pin_anchor {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a (16 * 56 + 11) 0 = s.anchor := by
  funext k
  have h1 := digest_pin_11 D a h 56 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 56 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (56 : Nat) ≠ 26 by decide, show (56 : Nat) ≠ 28 by decide,
    show (56 : Nat) ≠ 31 by decide, show (56 : Nat) ≠ 53 by decide, false_and, add_zero] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

private theorem pin_nullifier {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a 427 0 = s.nullifier := by
  funext k
  have h1 := digest_pin_11 D a h 26 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 26 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (26 : Nat) ≠ 56 by decide, show (26 : Nat) ≠ 28 by decide,
    show (26 : Nat) ≠ 31 by decide, show (26 : Nat) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

private theorem pin_recipient {s : Statement} (D : Geometry M F G) (a : Witness M)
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

private theorem pin_change {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a 507 0 = s.change := by
  funext k
  have h1 := digest_pin_11 D a h 31 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 31 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (31 : Nat) ≠ 56 by decide, show (31 : Nat) ≠ 26 by decide,
    show (31 : Nat) ≠ 28 by decide, show (31 : Nat) ≠ 53 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

private theorem pin_nextRoot {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : rowDigest a (16 * 53 + 11) 0 = s.nextRoot := by
  funext k
  have h1 := digest_pin_11 D a h 53 (by decide) k
  have hNc : ¬ (carry s < 20 ∧ 53 = 33 + carry s) := by omega
  simp only [↓reduceIte, hNc, show (53 : Nat) ≠ 56 by decide, show (53 : Nat) ≠ 26 by decide,
    show (53 : Nat) ≠ 28 by decide, show (53 : Nat) ≠ 31 by decide, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

private theorem pin_after_carry {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) (hc : carry s < 20) :
    rowDigest a (16 * (33 + carry s) + 11) 0 = s.after (carry s) := by
  funext k
  have h1 := digest_pin_11 D a h (33 + carry s) (by omega) k
  simp only [↓reduceIte, hc, and_self,
    show 33 + carry s ≠ 56 by omega, show 33 + carry s ≠ 26 by omega,
    show 33 + carry s ≠ 28 by omega, show 33 + carry s ≠ 31 by omega,
    show 33 + carry s ≠ 53 by omega, false_and, add_zero, zero_add] at h1
  rw [cell_ordered_eq_lift] at h1
  unfold rowDigest; rw [Nat.zero_add]
  exact liftM24_injective (sub_eq_zero.mp h1)

private theorem pin_asset_44 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : cellM a 44 7 = s.asset := by
  have hz := payment_zero D a h 44 (by decide) 94 (by decide)
  simp only [payment, scalar, show ¬ (94 < 24) by decide, show ¬ (94 < 48) by decide,
    show ¬ (94 < 84) by decide, show ¬ (94 < 94) by decide, ↓reduceIte, ↓reduceDIte] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

private theorem pin_asset_508 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (relation s D) a) : cellM a 508 7 = s.asset := by
  have hz := payment_zero D a h 508 (by decide) 95 (by decide)
  simp only [payment, scalar, show ¬ (95 < 24) by decide, show ¬ (95 < 48) by decide,
    show ¬ (95 < 84) by decide, show ¬ (95 < 94) by decide, show (95 : Nat) ≠ 94 by decide,
    ↓reduceIte, ↓reduceDIte, true_or] at hz
  rw [cell_ordered_eq_lift] at hz
  exact liftM24_injective (sub_eq_zero.mp hz)

private theorem pin_asset_460 {s : Statement} (D : Geometry M F G) (a : Witness M)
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
private def pathBlock (l : Nat) : Nat :=
  if l < 21 then 4 + l else 33 + l

private theorem path_edges_match (l : Fin 24) :
    let eCur := edge ⟨61 + 3 * l.val, by omega⟩
    let eL := edge ⟨62 + 3 * l.val, by omega⟩
    let eR := edge ⟨63 + 3 * l.val, by omega⟩
    let b := pathBlock l.val
    let prevRow := if l.val = 0 then 43 else 16 * pathBlock (l.val - 1) + 11
    eCur = ⟨0, 0, ⟨prevRow, 0, 0, 10⟩, ⟨913 + 4 * l.val, 0, 1, 10⟩⟩ ∧
    eL = ⟨0, 0, ⟨914 + 4 * l.val, 0, 0, 10⟩, ⟨16 * b + 12, 0, 0, 10⟩⟩ ∧
    eR = ⟨0, 0, ⟨914 + 4 * l.val, 1, 10, 10⟩, ⟨16 * b, 0, 10, 10⟩⟩ := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl⟩

private theorem append_edges_match (l : Fin 20) :
    let e0 := edge ⟨21 + 2 * l.val, by omega⟩
    let e1 := edge ⟨22 + 2 * l.val, by omega⟩
    e0 = ⟨3, l.val, ⟨539 + 16 * l.val, 0, 0, 10⟩, ⟨556 + 16 * l.val, 0, 0, 10⟩⟩ ∧
    e1 = ⟨4, l.val, ⟨539 + 16 * l.val, 1, 0, 10⟩, ⟨544 + 16 * l.val, 0, 10, 10⟩⟩ := by
  fin_cases l <;> exact ⟨rfl, rfl⟩

/-- **Headline Item (1b)**: Every valid `f5w24` AIR witness for a validated statement `u`
yields an explicit `w : SpendWitness24` satisfying `SpendRelation24 poseidon24Ops`. -/
theorem air_valid_implies_spendRelation24 (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)
    (hValid : Valid (relation s D) a) :
    ∃ w : SpendWitness24,
      SpendRelation24 poseidon24Ops (publicPaymentOfValidated u s hVal) w := by
  -- 1. Value conservation and range bounds from `P7/Spend.spend`
  obtain ⟨inputM, paidM, changeM, hInLt, hPaidLt, hChgLt, hInCell, hChgCell,
      hPaidTrans, hPaidWdr, hBalEq⟩ := spend D a u hVal hValid
  have hIn44 : cellM a 44 6 = inputM := by
    rw [cell_ordered_eq_lift] at hInCell; exact liftM24_injective hInCell
  have hChg508 : cellM a 508 6 = changeM := by
    rw [cell_ordered_eq_lift] at hChgCell; exact liftM24_injective hChgCell
  -- 2. Occupancy at row 1017 for the input pair leaf `(first, second)`
  have hOcc : ∀ i < 14, occupancy s 1017 (cell (ordered D a) 1017) i = 0 := by
    intro i hi
    have hz := payment_zero D a hValid 1017 (by decide) i (by omega)
    simp only [payment, show i < 24 by omega, ↓reduceIte, true_or] at hz
    exact hz
  have hBit1017 : cellM a 1017 0 = 0 ∨ cellM a 1017 0 = 1 := by
    have h0 := hOcc 0 (by decide)
    simp only [occupancy, ↓reduceIte] at h0
    rw [cell_ordered_eq_lift] at h0
    rcases mul_eq_zero.mp h0 with hZ | hO
    · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
    · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
  let secondOcc : Bool := decide (cellM a 1017 0 = 1)
  have hEdge15 : ∀ k : Fin 10, cellM a 64 (10 + k.val) = cellM a 1017 (2 + k.val) :=
    fun k => connectedM D a hValid 15 rfl k.val k.isLt k.isLt
  have hEdge16 : cellM a 913 0 = cellM a 1017 12 :=
    connectedM D a hValid 16 rfl 0 (by decide) (by decide)
  have hOccValid : (secondOcc = false → rowDigest a 64 10 = zeroDigest24) ∧
      (secondOcc = true → rowDigest a 64 10 ⟨9, by decide⟩ ≠ 0) := by
    constructor
    · intro hF
      have h0 : cellM a 1017 0 = 0 := by
        rcases hBit1017 with h | h
        · exact h
        · simp [secondOcc, h] at hF
      funext k
      have hk := hOcc (3 + k.val) (by omega)
      simp only [occupancy, show 3 + k.val ≠ 0 by omega, show 3 + k.val ≠ 1 by omega,
        show 3 + k.val < 13 by omega, show 3 + k.val - 1 = 2 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, h0, show liftM24 0 = 0 from map_zero _,
          sub_zero, one_mul] at hk
      have hZ : cellM a 1017 (2 + k.val) = 0 := liftM24_injective (by rw [hk]; exact (map_zero _).symm)
      exact (hEdge15 k).trans hZ
    · intro hT
      have h1 : cellM a 1017 0 = 1 := of_decide_eq_true hT
      have hInv := hOcc 1 (by decide)
      simp only [occupancy, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hInv
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _] at hInv
      intro hZero
      have h11 : cellM a 1017 11 = 0 := by
        have hE := hEdge15 ⟨9, by decide⟩
        change cellM a 64 19 = cellM a 1017 11 at hE
        rw [← hE]; exact hZero
      rw [h11, show liftM24 0 = 0 from map_zero _, zero_mul, zero_sub] at hInv
      exact neg_ne_zero.mpr one_ne_zero hInv
  -- 3. 24-level Merkle path extraction
  have hPathStep : ∀ l : Fin 24,
      (cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 0 →
        rowDigest a (914 + 4 * l.val) 0 = rowDigest a (913 + 4 * l.val) 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 1 →
        rowDigest a (914 + 4 * l.val) 10 = rowDigest a (913 + 4 * l.val) 1) := by
    intro l
    have hr := 913 + 4 * l.val
    have hPRow : ∀ i < 21, path (cell (ordered D a) (913 + 4 * l.val))
        (cell (ordered D a) (914 + 4 * l.val)) i = 0 := by
      intro i hi
      have hz := payment_zero D a hValid (913 + 4 * l.val) (by omega) (24 + i) (by omega)
      simp only [payment, show ¬ (24 + i < 24) by omega, show 24 + i < 48 by omega,
        show ¬ ((913 + 4 * l.val) / 16 < 57) by omega,
        show 57 ≤ (913 + 4 * l.val) / 16 by omega,
        show (913 + 4 * l.val) / 16 < 63 by omega,
        show (913 + 4 * l.val) % 4 = 1 by omega,
        show 913 + 4 * l.val + 1 = 914 + 4 * l.val by omega,
        show 24 + i - 24 = i by omega,
        ↓reduceIte, false_and, and_self] at hz
      exact hz
    have hBit : cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1 := by
      have h0 := hPRow 0 (by decide)
      simp only [path, ↓reduceIte] at h0
      rw [cell_ordered_eq_lift] at h0
      rcases mul_eq_zero.mp h0 with hZ | hO
      · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
      · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
    refine ⟨hBit, ?_, ?_⟩
    · intro h0
      funext k
      have hk := hPRow (k.val + 1) (by omega)
      simp only [path, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ 10 by omega,
        show k.val + 1 - 1 = k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h0,
          show liftM24 0 = 0 from map_zero _, sub_zero, one_mul] at hk
      unfold rowDigest
      rw [Nat.zero_add, show 1 + k.val = k.val + 1 by omega]
      exact liftM24_injective (sub_eq_zero.mp hk)
    · intro h1
      funext k
      have hk := hPRow (k.val + 11) (by omega)
      simp only [path, show k.val + 11 ≠ 0 by omega, show ¬ (k.val + 11 ≤ 10) by omega,
        show k.val + 11 ≤ 20 by omega, show k.val + 11 - 1 = 10 + k.val by omega,
        show k.val + 11 - 10 = 1 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _, one_mul] at hk
      exact liftM24_injective (sub_eq_zero.mp hk)
  let pathWitness : Fin 24 → Bool × Digest24 := fun l =>
    let bit := decide (cellM a (913 + 4 * l.val) 0 = 1)
    let sib := if bit then rowDigest a (914 + 4 * l.val) 0 else rowDigest a (914 + 4 * l.val) 10
    (bit, sib)
  -- Check path fold induction up to `d ≤ 24`
  have hFold : ∀ d (hd : d ≤ 24),
      merklePathFold poseidon24Ops.nodeCompress (rowDigest a 43 0) d (fun i => pathWitness ⟨i.val, by omega⟩) =
        if hd0 : d = 0 then rowDigest a 43 0
        else rowDigest a (16 * pathBlock (d - 1) + 11) 0 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      simp only [merklePathFold, show d + 1 ≠ 0 by omega, ↓reduceDIte, show d + 1 - 1 = d by omega]
      obtain ⟨heCur, heL, heR⟩ := path_edges_match ⟨d, by omega⟩
      have hCurEq : rowDigest a (913 + 4 * d) 1 =
          (if d = 0 then rowDigest a 43 0 else rowDigest a (16 * pathBlock (d - 1) + 11) 0) := by
        funext k
        have hc := connectedM D a hValid ⟨61 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heCur]; rfl) k.val (by rw [heCur]; exact k.isLt) (by rw [heCur]; exact k.isLt)
        rw [heCur] at hc
        dsimp only at hc
        split_ifs with hd0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hc; exact hc.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hc; exact hc.symm
      have hLEq : rowDigest a (16 * pathBlock d + 12) 0 = rowDigest a (914 + 4 * d) 0 := by
        funext k
        have hc := connectedM D a hValid ⟨62 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heL]; rfl) k.val (by rw [heL]; exact k.isLt) (by rw [heL]; exact k.isLt)
        rw [heL] at hc; exact hc.symm
      have hREq : rowDigest a (16 * pathBlock d) 10 = rowDigest a (914 + 4 * d) 10 := by
        funext k
        have hc := connectedM D a hValid ⟨63 + 3 * d, by omega⟩ (by
          unfold enabled; rw [heR]; rfl) k.val (by rw [heR]; exact k.isLt) (by rw [heR]; exact k.isLt)
        rw [heR] at hc; exact hc.symm
      have hNodeB : node (pathBlock d) := by
        unfold node pathBlock; split_ifs <;> omega
      have hBLt : pathBlock d < 57 := by
        unfold pathBlock; split_ifs <;> omega
      have hBlockOut := node_block_spec D a hValid (pathBlock d) hBLt hNodeB
      rw [hBlockOut, hLEq, hREq]
      obtain ⟨hBitD, hCase0, hCase1⟩ := hPathStep ⟨d, by omega⟩
      have hPrevEq : merklePathFold poseidon24Ops.nodeCompress (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.castSucc.val, by omega⟩) = rowDigest a (913 + 4 * d) 1 := by
        change merklePathFold poseidon24Ops.nodeCompress (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.val, by omega⟩) = _
        rw [hPrev, hCurEq]
        split_ifs <;> rfl
      rw [hPrevEq]
      unfold merkleStep pathWitness
      dsimp only
      have h01 : (0 : M24) ≠ 1 := by decide
      rcases hBitD with h0 | h1
      · have hFalse : decide (cellM a (913 + 4 * d) 0 = 1) = false := by
          simp [h0, h01]
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hCase0 h0]
      · have hTrue : decide (cellM a (913 + 4 * d) 0 = 1) = true := by
          simp [h1]
        simp only [hTrue, ↓reduceIte, hCase1 h1]
  -- 4. Assemble `SpendWitness24` and prove every field of `SpendRelation24`
  have hSkLink : rowDigest a 412 0 = rowDigest a 12 0 := by
    funext k; exact (connectedM D a hValid 5 rfl k.val k.isLt k.isLt).symm
  have hOwnLink : rowDigest a 28 0 = rowDigest a 11 0 := by
    funext k; exact (connectedM D a hValid 4 rfl k.val k.isLt k.isLt).symm
  have hSalt03 : ∀ i : Fin 4, cellM a 412 (10 + i.val) = cellM a 28 (10 + i.val) :=
    fun i => (connectedM D a hValid 6 rfl i.val i.isLt i.isLt).symm
  have hSalt49 : ∀ i : Fin 6, cellM a 428 i.val = cellM a 44 i.val := by
    intro i
    have hc : cellM a 428 (0 + i.val) = cellM a 44 (0 + i.val) :=
      (connectedM D a hValid 7 rfl i.val i.isLt i.isLt).symm
    rwa [Nat.zero_add] at hc
  let saltIn : Digest24 := fun i =>
    if i.val < 4 then cellM a 28 (10 + i.val) else cellM a 44 (i.val - 4)
  have hSaltEq : (fun i : Fin 10 => if i.val < 4 then cellM a 412 (10 + i.val) else cellM a 428 (i.val - 4)) = saltIn := by
    funext i
    by_cases h4 : i.val < 4
    · simp only [h4, ↓reduceIte, saltIn]; exact hSalt03 ⟨i.val, h4⟩
    · simp only [h4, ↓reduceIte, saltIn]; exact hSalt49 ⟨i.val - 4, by omega⟩
  have hNullEq : s.nullifier = poseidon24Ops.nullifierHash (rowDigest a 12 0) saltIn := by
    rw [← pin_nullifier D a hValid, block25_26_nullifier D a hValid, hSkLink, hSaltEq]
  have hInputNote : rowDigest a 43 0 =
      poseidon24Ops.noteCommitment (poseidon24Ops.ownerKey (rowDigest a 12 0)) inputM s.asset saltIn := by
    have hC0 : rowState a 32 = rowState a 27 := by
      funext i
      have hc : cellM a 32 (0 + i.val) = cellM a 27 (0 + i.val) :=
        (connectedM D a hValid 0 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 1 (Or.inl rfl) hC0
    dsimp only at hNote
    rw [hNote, hOwnLink, block0_ownerKey D a hValid, hIn44, pin_asset_44 D a hValid]
  have hChangeNote : s.change =
      poseidon24Ops.noteCommitment (rowDigest a 492 0) changeM s.asset
        (fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)) := by
    have hC3 : rowState a 496 = rowState a 491 := by
      funext i
      have hc : cellM a 496 (0 + i.val) = cellM a 491 (0 + i.val) :=
        (connectedM D a hValid 3 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 30 (Or.inr (Or.inl rfl)) hC3
    dsimp only at hNote
    rw [← pin_change D a hValid, hNote, hChg508, pin_asset_508 D a hValid]
  have hPairLeft : rowDigest a 914 0 = rowDigest a 76 0 := by
    funext k; exact connectedM D a hValid 62 rfl k.val k.isLt k.isLt
  have hPairRight : rowDigest a 914 10 = rowDigest a 64 10 := by
    funext k; exact connectedM D a hValid 63 rfl k.val k.isLt k.isLt
  have hCur0 : rowDigest a 913 1 = rowDigest a 43 0 := by
    funext k; exact (connectedM D a hValid 61 rfl k.val k.isLt k.isLt).symm
  let pairW : PairLeaf24 :=
    { firstCommitment := rowDigest a 76 0
      secondCommitment := rowDigest a 64 10
      secondOccupied := secondOcc
      occupancyValid := hOccValid }
  refine ⟨{
      sk := rowDigest a 12 0
      salt := saltIn
      inputValue := ⟨inputM.val, hInLt⟩
      outputValue := ⟨paidM.val, hPaidLt⟩
      changeValue := ⟨changeM.val, hChgLt⟩
      recipientOwner := rowDigest a 444 0
      recipientSalt := fun i => if i.val < 4 then cellM a 444 (10 + i.val) else cellM a 460 (i.val - 4)
      changeOwner := rowDigest a 492 0
      changeSalt := fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)
      pair := pairW
      path := pathWitness
    }, ?_⟩
  have hInputCast : ((inputM.val : Nat) : M24) = inputM := ZMod.natCast_zmod_val inputM
  have hPaidCast : ((paidM.val : Nat) : M24) = paidM := ZMod.natCast_zmod_val paidM
  have hChgCast : ((changeM.val : Nat) : M24) = changeM := ZMod.natCast_zmod_val changeM
  constructor
  · exact hNullEq
  · exact hBalEq
  · unfold changeCommitment24 publicPaymentOfValidated
    dsimp only
    rw [hChgCast]
    exact hChangeNote
  · unfold publicPaymentOfValidated recipientCommitment24
    dsimp only
    by_cases ht : s.transfer = true
    · simp only [ht, ↓reduceIte]
      have hPaid460 : cellM a 460 6 = paidM := by
        have hF := hPaidTrans ht
        rw [cell_ordered_eq_lift] at hF
        exact liftM24_injective hF
      have hC2 : rowState a 448 = rowState a 443 := by
        funext i
        have hc : cellM a 448 (0 + i.val) = cellM a 443 (0 + i.val) :=
          (connectedM D a hValid 2 (by simp [enabled, edge, edges, ht]) i.val i.isLt i.isLt).symm
        rwa [Nat.zero_add] at hc
      have hRec := note_pair_spec D a hValid 27 (Or.inr (Or.inr ⟨ht, rfl⟩)) hC2
      dsimp only at hRec
      rw [hPaidCast, ← pin_recipient D a hValid ht, hRec, hPaid460, pin_asset_460 D a hValid ht]
    · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact congrArg ZMod.val (hPaidWdr hf).1.symm
  · -- pairSelectedEq
    unfold PairLeaf24.selectedCommitment inputCommitment24 publicPaymentOfValidated pairW pathWitness
    dsimp only
    rw [hInputCast, ← hInputNote, ← hCur0]
    obtain ⟨hBit0, hC0, hC1⟩ := hPathStep ⟨0, by decide⟩
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hBit0 hC0 hC1 ⊢
    have h01 : (0 : M24) ≠ 1 := by decide
    rcases hBit0 with h0 | h1
    · simp only [h0, h01, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hPairLeft, hC0 h0]
    · simp only [h1, decide_true, ↓reduceIte]
      rw [← hPairRight, hC1 h1]
  · -- pairSiblingEq
    unfold pairW pathWitness
    dsimp only
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    rw [hPairLeft, hPairRight]
  · -- slotSpendable
    intro hPath0
    have h913 : cellM a 913 0 = 1 := of_decide_eq_true hPath0
    have h13 := hOcc 13 (by decide)
    simp only [occupancy, show (13 : Nat) ≠ 0 by decide, show (13 : Nat) ≠ 1 by decide,
      show ¬ (13 < 13) by decide, ↓reduceIte] at h13
    rw [cell_ordered_eq_lift, cell_ordered_eq_lift, ← hEdge16, h913,
        show liftM24 1 = 1 from map_one _, one_mul] at h13
    have h1 : cellM a 1017 0 = 1 :=
      liftM24_injective (by rw [show liftM24 1 = 1 from map_one _]; exact (sub_eq_zero.mp h13).symm)
    simp [pairW, secondOcc, h1]
  · -- merkleRootEq
    unfold publicPaymentOfValidated
    dsimp only
    rw [inputCommitment24, hInputCast, ← hInputNote]
    have h24 := hFold 24 (le_refl 24)
    simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceDIte, show pathBlock (24 - 1) = 56 by rfl] at h24
    rw [h24, pin_anchor D a hValid]

/-! ## 6. Verifier Afterstate Append Correspondence From `Valid (relation s D) a` -/

/-- **Headline Item (3b — complete AIR version)**: From `validate u = some s` and
`Valid (relation s D) a`, proves that block `33` computes `pairLeaf` with
`terminalPairLeaf24 poseidon24Ops pub = some pairLeaf`, blocks `34..53` compute
`appendChain ... s.appendIndex s.frontier pairLeaf`, and consequently any `FrontierInv`
pre-state `(u.current, u.frontier)` over `leaves` (`leaves.length = s.appendIndex`)
transitions to `FrontierInv` on `(s.nextRoot, s.after)` over `leaves ++ [pairLeaf]`. -/
theorem air_valid_implies_afterstate_append (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)
    (hValid : Valid (relation s D) a) :
    let pub := publicPaymentOfValidated u s hVal
    let pairLeaf : Digest24 :=
      if s.transfer then poseidon24Ops.nodeCompress s.recipient s.change
      else poseidon24Ops.nodeCompress s.change zeroDigest24
    terminalPairLeaf24 poseidon24Ops pub = some pairLeaf ∧
    s.nextRoot = appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf 20 ∧
    (carry s < 20 →
      s.after (carry s) =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf (carry s)) ∧
    (∀ leaves : List Digest24,
      leaves.length = s.appendIndex →
      FrontierInv poseidon24Ops.nodeCompress zeroDigest24 leaves u.current u.frontier →
      FrontierInv poseidon24Ops.nodeCompress zeroDigest24 (leaves ++ [pairLeaf]) s.nextRoot s.after) := by
  intro pub pairLeaf
  have hTermLeaf : terminalPairLeaf24 poseidon24Ops pub = some pairLeaf := by
    unfold terminalPairLeaf24 pairLeaf pub publicPaymentOfValidated
    by_cases ht : s.transfer = true
    · simp [ht]
    · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
      simp [hf]
  -- Step 1: Block 33 output (`rowDigest a 539 0`) equals `pairLeaf`
  have hOcc18 : ∀ i < 14, occupancy s 1018 (cell (ordered D a) 1018) i = 0 := by
    intro i hi
    have hz := payment_zero D a hValid 1018 (by decide) i (by omega)
    simp only [payment, show i < 24 by omega, ↓reduceIte, or_true] at hz
    exact hz
  have hBit18 : cellM a 1018 0 = if s.transfer then 1 else 0 := by
    have h13 := hOcc18 13 (by decide)
    simp only [occupancy, show (13 : Nat) ≠ 0 by decide, show (13 : Nat) ≠ 1 by decide,
      show ¬ (13 < 13) by decide, show (1018 : Nat) ≠ 1017 by decide, ↓reduceIte] at h13
    rw [cell_ordered_eq_lift] at h13
    by_cases ht : s.transfer = true
    · simp only [ht, ↓reduceIte] at h13 ⊢
      exact liftM24_injective (by rw [sub_eq_zero.mp h13]; exact (map_one _).symm)
    · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte, sub_zero] at h13 ⊢
      exact liftM24_injective (by rw [h13]; exact (map_zero _).symm)
  have hEdge20 : rowDigest a 528 10 = rowDigest a 1018 2 := by
    funext k; exact (connectedM D a hValid 20 rfl k.val k.isLt k.isLt).symm
  have hBlock33 : rowDigest a 539 0 = pairLeaf := by
    have hB := node_block_spec D a hValid 33 (by decide) (by unfold node; decide)
    change rowDigest a 539 0 = poseidon24Ops.nodeCompress (rowDigest a 540 0) (rowDigest a 528 10) at hB
    rw [hB, hEdge20]
    unfold pairLeaf
    by_cases ht : s.transfer = true
    · simp only [ht, ↓reduceIte]
      have hL : rowDigest a 540 0 = s.recipient := by
        rw [← pin_recipient D a hValid ht]
        funext k; exact (connectedM D a hValid 18 (by simp [enabled, edge, edges, ht])
          k.val k.isLt k.isLt).symm
      have hR : rowDigest a 1018 2 = s.change := by
        rw [← pin_change D a hValid]
        funext k; exact (connectedM D a hValid 17 (by simp [enabled, edge, edges, ht])
          k.val k.isLt k.isLt).symm
      rw [hL, hR]
    · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hL : rowDigest a 540 0 = s.change := by
        rw [← pin_change D a hValid]
        funext k; exact (connectedM D a hValid 19 (by simp [enabled, edge, edges, hf])
          k.val k.isLt k.isLt).symm
      have hR : rowDigest a 1018 2 = zeroDigest24 := by
        funext k
        -- Note: occupancy constraint at index `i = 3 + k` checks `(1 - bit) * z (2 + k) = 0`!
        have hk := hOcc18 (3 + k.val) (by omega)
        simp only [occupancy, show 3 + k.val ≠ 0 by omega, show 3 + k.val ≠ 1 by omega,
          show 3 + k.val < 13 by omega, show 3 + k.val - 1 = 2 + k.val by omega, ↓reduceIte] at hk
        rw [cell_ordered_eq_lift, cell_ordered_eq_lift, hBit18] at hk
        simp only [hf, Bool.false_eq_true, ↓reduceIte, show liftM24 0 = 0 from map_zero _, sub_zero, one_mul] at hk
        unfold rowDigest zeroDigest24
        exact liftM24_injective (by rw [hk]; exact (map_zero _).symm)
      rw [hL, hR]
  -- Step 2: Induct over append blocks `34..53` (`k = 0..20`)
  have hChain : ∀ k ≤ 20,
      rowDigest a (16 * (33 + k) + 11) 0 =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf k := by
    intro k
    induction k with
    | zero => intro _; exact hBlock33
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hB := node_block_spec D a hValid (34 + k) (by omega) (by unfold node; omega)
      have hRowEq : 16 * (33 + (k + 1)) + 11 = 16 * (34 + k) + 11 := by omega
      rw [hRowEq, hB]
      obtain ⟨he0, he1⟩ := append_edges_match ⟨k, by omega⟩
      simp only [appendChain]
      cases hBit : s.appendIndex.testBit k with
      | true =>
        simp only [↓reduceIte]
        have hFront : rowDigest a (16 * (34 + k) + 12) 0 = s.frontier k := by
          funext j
          have hz := payment_zero D a hValid (16 * (34 + k) + 12) (by omega) (84 + j.val) (by omega)
          simp only [payment, show ¬ (84 + j.val < 24) by omega, show ¬ (84 + j.val < 48) by omega,
            show ¬ (84 + j.val < 84) by omega, show 84 + j.val < 94 by omega, ↓reduceIte, ↓reduceDIte,
            digests, show (16 * (34 + k) + 12) / 16 = 34 + k by omega,
            show (16 * (34 + k) + 12) % 16 = 12 by omega,
            show (12 : Nat) ≠ 11 by decide, show 34 ≤ 34 + k by omega, show 34 + k < 54 by omega,
            show 34 + k - 34 = k by omega, hBit, and_self,
            show 84 + j.val - 84 = j.val by omega] at hz
          rw [cell_ordered_eq_lift] at hz
          unfold rowDigest; rw [Nat.zero_add]
          exact liftM24_injective (sub_eq_zero.mp hz)
        have hRight : rowDigest a (16 * (34 + k)) 10 = rowDigest a (16 * (33 + k) + 11) 0 := by
          funext j
          have hc := connectedM D a hValid ⟨22 + 2 * k, by omega⟩ (by
            unfold enabled; rw [he1]; exact hBit) j.val (by rw [he1]; exact j.isLt) (by rw [he1]; exact j.isLt)
          rw [he1] at hc
          dsimp only at hc
          have h1 : 544 + 16 * k = 16 * (34 + k) := by omega
          have h2 : 539 + 16 * k = 16 * (33 + k) + 11 := by omega
          rw [h1, h2] at hc
          exact hc.symm
        rw [hFront, hRight, hPrev]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hLeft : rowDigest a (16 * (34 + k) + 12) 0 = rowDigest a (16 * (33 + k) + 11) 0 := by
          funext j
          have hc := connectedM D a hValid ⟨21 + 2 * k, by omega⟩ (by
            unfold enabled; rw [he0]; simp [hBit]) j.val (by rw [he0]; exact j.isLt) (by rw [he0]; exact j.isLt)
          rw [he0] at hc
          dsimp only at hc
          have h1 : 556 + 16 * k = 16 * (34 + k) + 12 := by omega
          have h2 : 539 + 16 * k = 16 * (33 + k) + 11 := by omega
          rw [h1, h2] at hc
          exact hc.symm
        have hEmp : rowDigest a (16 * (34 + k)) 10 = emptyNode poseidon24Ops.nodeCompress zeroDigest24 k := by
          rw [← emptyAt_eq_emptyNode k (by omega)]
          funext j
          have hz := payment_zero D a hValid (16 * (34 + k)) (by omega) (84 + j.val) (by omega)
          simp only [payment, show ¬ (84 + j.val < 24) by omega, show ¬ (84 + j.val < 48) by omega,
            show ¬ (84 + j.val < 84) by omega, show 84 + j.val < 94 by omega, ↓reduceIte, ↓reduceDIte,
            digests, show (16 * (34 + k)) / 16 = 34 + k by omega,
            show (16 * (34 + k)) % 16 = 0 by omega,
            show (0 : Nat) ≠ 11 by decide, show 34 ≤ 34 + k by omega, show 34 + k < 54 by omega,
            show 34 + k - 34 = k by omega, hBit, Bool.false_eq_true, and_self,
            show 84 + j.val - 84 = j.val by omega] at hz
          rw [cell_ordered_eq_lift] at hz
          unfold rowDigest emptyAt
          exact liftM24_injective (by
            rw [sub_eq_zero.mp hz]
            exact (liftM24_natCast _).symm)
        rw [hLeft, hEmp, hPrev]
  have hNext : s.nextRoot =
      appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf 20 := by
    rw [← pin_nextRoot D a hValid]
    exact hChain 20 (le_refl 20)
  have hCarry : carry s < 20 →
      s.after (carry s) =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf (carry s) := by
    intro hc
    rw [← pin_after_carry D a hValid hc]
    exact hChain (carry s) (le_of_lt hc)
  exact ⟨hTermLeaf, hNext, hCarry, fun leaves hIdx hPre =>
    verifier_afterstate_preserves_invariant u s hVal leaves pairLeaf hIdx hPre hNext hCarry⟩

#print axioms poseidon_block_spec
#print axioms air_valid_implies_spendRelation24
#print axioms air_valid_implies_afterstate_append

end V2.Funds3.AirToSpend24
