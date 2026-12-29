import nkmodel.Extract

/-!
# Completeness of the Split-Key Payment AIR (`V2-PIN-8` / `NKSPLIT`)

Constructs the canonical `1024 × 27` witness trace `buildTraceNK` from any valid
split-key spend witness `w : SpendWitnessNK` (with separate `sk` and `nk`) and
validated public statement `s` whose append path matches `s.frontier`, `emptyRoots`,
`s.after (carry s)`, and `s.nextRoot`, and proves:
- `airOfSpendNK`: `Valid (baseNK s D) (buildTraceNK s w)` (and equivalently
  `AirNK s D (buildTraceNK s w)`), covering all 57 Poseidon2 blocks, all 96
  payment constraint lanes on all 1,024 rows, and all 139 enabled copy links;
- `exampleSpendNK` and `exampleAirNK`: a concrete non-vacuous split-key withdrawal
  witness and valid AIR trace for every pair `(sk, nk) : Digest24 × Digest24`.
-/

noncomputable section
namespace V2Model.NK

open Finset V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy V2.ZK.P15
open V2.Redirect V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model V2Model.FG V2Model.B3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ## 1. Append-tree consistency predicate for public statements -/

/-- The `level`-th empty root digest from `Payment.emptyRoots` as a `Digest24`. -/
def emptyRootDigest (level : ℕ) : Digest24 :=
  fun k => (((Payment.emptyRoots[level]?.getD [])[k.val]?.getD 0 : ℕ) : M)

/-- Output pair leaf digest computed in Block 33:
`(recipientCm, changeCm, occ = 1)` on transfer, `(changeCm, 0, occ = 0)` on withdrawal. -/
def outputPairLeaf (s : Statement) : Digest24 :=
  if s.transfer then pairHash true s.recipient s.change
  else pairHash false s.change zeroDigest24

/-- Recursive 20-level append-tree digest after `d` levels (`0 ≤ d ≤ 20`). -/
def appendFold (s : Statement) : ℕ → Digest24
  | 0 => outputPairLeaf s
  | d + 1 =>
    let prev := appendFold s d
    if s.appendIndex.testBit d then
      modelPoseidon24Ops.nodeCompress (s.frontier d) prev
    else
      modelPoseidon24Ops.nodeCompress prev (emptyRootDigest d)

/-- Public append-path consistency: Block 53 produces `s.nextRoot`, and the carry
block `33 + carry s` (when `carry s < 20`) produces `s.after (carry s)`. -/
structure AppendPathOK (s : Statement) : Prop where
  nextRootEq : appendFold s 20 = s.nextRoot
  carryEq : carry s < 20 → appendFold s (carry s) = s.after (carry s)

/-! ## 2. Canonical `1024 × 27` witness trace construction `buildTraceNK` -/

def absorb10 (d : Digest24) : StateM :=
  fun i => if hi : i < 10 then d ⟨i, hi⟩ else 0

def noteInitState : StateM :=
  fun i => if i = 14 then (0x41530003 : M) else if i = 15 then (22 : M) else 0

def noteMsg1 (own slt : Digest24) : StateM := fun i =>
  if hi : i < 10 then own ⟨i, hi⟩
  else if hi2 : i < 14 then slt ⟨i - 10, by omega⟩
  else 0

def noteMsg2 (slt : Digest24) (val asset : M) : StateM := fun i =>
  if hi : i < 6 then slt ⟨i + 4, by omega⟩
  else if i = 6 then val
  else if i = 7 then asset
  else 0

def nodeInitState (b : ℕ) (occW : M) (right : Digest24) : StateM := fun i =>
  if hi : 10 ≤ i ∧ i < 20 then right ⟨i - 10, by omega⟩
  else suffixB3 b occW i

def pathPrefix (w : SpendWitnessNK) (l : ℕ) : Fin l → Bool × Digest24 :=
  fun i => w.path ⟨min i.val 23, by omega⟩

def curDigest (s : Statement) (w : SpendWitnessNK) (l : ℕ) : Digest24 :=
  B3.fold w.pair.secondOccupied
    (modelPoseidon24Ops.noteCommitment w.owner w.inputValue.val s.asset w.salt) l
    (pathPrefix w l)

def pathChildren (s : Statement) (w : SpendWitnessNK) (l : ℕ) : Digest24 × Digest24 :=
  let cur := curDigest s w l
  let step := if hl : l < 24 then w.path ⟨l, hl⟩ else (false, zeroDigest24)
  if step.1 then (step.2, cur) else (cur, step.2)

/-- Initial state and absorbed message for every Poseidon2 block `b < 57`. -/
def blockInputsNK (s : Statement) (w : SpendWitnessNK) (b : ℕ) : StateM × StateM :=
  if b = 0 then
    (fun i => if hi : 10 ≤ i ∧ i < 20 then w.ak ⟨i - 10, by omega⟩
              else if i = 23 then ownerTweak else 0,
     absorb10 w.nk)
  else if b = 1 then (noteInitState, noteMsg1 w.owner w.salt)
  else if b = 2 then (blockState noteInitState (noteMsg1 w.owner w.salt) 11,
          noteMsg2 w.salt w.inputValue.val s.asset)
  else if b = 3 then (authInitState, absorb10 w.sk)
  else if 4 ≤ b ∧ b < 25 then
    let ch := pathChildren s w (b - 4)
    let occW := if b = 4 then bitWord w.pair.secondOccupied else 0
    (nodeInitState b occW ch.2, absorb10 ch.1)
  else if b = 25 then (initial25, first (joinInput w.nk w.salt))
  else if b = 26 then (blockState initial25 (first (joinInput w.nk w.salt)) 11,
           second (joinInput w.nk w.salt))
  else if b = 27 then
    if s.transfer then (noteInitState, noteMsg1 w.recipientOwner w.recipientSalt)
    else (fun _ => 0, fun _ => 0)
  else if b = 28 then
    if s.transfer then
      (blockState noteInitState (noteMsg1 w.recipientOwner w.recipientSalt) 11,
       noteMsg2 w.recipientSalt w.outputValue.val s.asset)
    else (fun _ => 0, fun _ => 0)
  else if b = 29 then (nullifierFinalState w.nk w.salt, fun j => if j = 0 then FG.domain false else 0)
  else if b = 30 then (noteInitState, noteMsg1 w.changeOwner w.changeSalt)
  else if b = 31 then (blockState noteInitState (noteMsg1 w.changeOwner w.changeSalt) 11,
           noteMsg2 w.changeSalt w.changeValue.val s.asset)
  else if b = 32 then
    if s.transfer then (nullifierFinalState w.nk w.salt, fun j => if j = 0 then FG.domain true else 0)
    else (fun _ => 0, fun _ => 0)
  else if b = 33 then
    if s.transfer then (nodeInitState 33 1 s.change, absorb10 s.recipient)
    else (nodeInitState 33 0 zeroDigest24, absorb10 s.change)
  else if 34 ≤ b ∧ b < 54 then
    let lvl := b - 34
    let prev := appendFold s lvl
    if s.appendIndex.testBit lvl then (nodeInitState b 0 prev, absorb10 (s.frontier lvl))
    else (nodeInitState b 0 (emptyRootDigest lvl), absorb10 prev)
  else if 54 ≤ b ∧ b < 57 then
    let ch := pathChildren s w (b - 33)
    (nodeInitState b 0 ch.2, absorb10 ch.1)
  else (fun _ => 0, fun _ => 0)

private theorem blockInputsNK_0 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 0 =
      (fun i => if hi : 10 ≤ i ∧ i < 20 then w.ak ⟨i - 10, by omega⟩
                else if i = 23 then ownerTweak else 0, absorb10 w.nk) := rfl
private theorem blockInputsNK_1 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 1 = (noteInitState, noteMsg1 w.owner w.salt) := rfl
private theorem blockInputsNK_2 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 2 = (blockState noteInitState (noteMsg1 w.owner w.salt) 11,
      noteMsg2 w.salt w.inputValue.val s.asset) := rfl
private theorem blockInputsNK_3 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 3 = (authInitState, absorb10 w.sk) := rfl
private theorem blockInputsNK_25 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 25 = (initial25, first (joinInput w.nk w.salt)) := rfl
private theorem blockInputsNK_26 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 26 = (blockState initial25 (first (joinInput w.nk w.salt)) 11,
      second (joinInput w.nk w.salt)) := rfl
private theorem blockInputsNK_27 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 27 = (if s.transfer then (noteInitState, noteMsg1 w.recipientOwner w.recipientSalt)
      else (fun _ => 0, fun _ => 0)) := rfl
private theorem blockInputsNK_28 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 28 = (if s.transfer then
        (blockState noteInitState (noteMsg1 w.recipientOwner w.recipientSalt) 11,
         noteMsg2 w.recipientSalt w.outputValue.val s.asset)
      else (fun _ => 0, fun _ => 0)) := rfl
private theorem blockInputsNK_29 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 29 = (nullifierFinalState w.nk w.salt, fun j => if j = 0 then FG.domain false else 0) := rfl
private theorem blockInputsNK_30 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 30 = (noteInitState, noteMsg1 w.changeOwner w.changeSalt) := rfl
private theorem blockInputsNK_31 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 31 = (blockState noteInitState (noteMsg1 w.changeOwner w.changeSalt) 11,
      noteMsg2 w.changeSalt w.changeValue.val s.asset) := rfl
private theorem blockInputsNK_32 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 32 = (if s.transfer then
        (nullifierFinalState w.nk w.salt, fun j => if j = 0 then FG.domain true else 0)
      else (fun _ => 0, fun _ => 0)) := rfl
private theorem blockInputsNK_33 (s : Statement) (w : SpendWitnessNK) :
    blockInputsNK s w 33 = (if s.transfer then (nodeInitState 33 1 s.change, absorb10 s.recipient)
      else (nodeInitState 33 0 zeroDigest24, absorb10 s.change)) := rfl

private theorem blockInputsNK_pathLow (s : Statement) (w : SpendWitnessNK) (b : ℕ)
    (h4 : 4 ≤ b) (h25 : b < 25) :
    blockInputsNK s w b =
      (nodeInitState b (if b = 4 then bitWord w.pair.secondOccupied else 0) (pathChildren s w (b - 4)).2,
       absorb10 (pathChildren s w (b - 4)).1) := by
  unfold blockInputsNK
  simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega, show b ≠ 3 by omega,
    h4, h25, and_self, ↓reduceIte]

private theorem blockInputsNK_append (s : Statement) (w : SpendWitnessNK) (b : ℕ)
    (h34 : 34 ≤ b) (h54 : b < 54) :
    blockInputsNK s w b =
      let lvl := b - 34
      let prev := appendFold s lvl
      if s.appendIndex.testBit lvl then (nodeInitState b 0 prev, absorb10 (s.frontier lvl))
      else (nodeInitState b 0 (emptyRootDigest lvl), absorb10 prev) := by
  unfold blockInputsNK
  simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega, show b ≠ 3 by omega,
    show ¬(4 ≤ b ∧ b < 25) by omega, show b ≠ 25 by omega, show b ≠ 26 by omega,
    show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 29 by omega, show b ≠ 30 by omega,
    show b ≠ 31 by omega, show b ≠ 32 by omega, show b ≠ 33 by omega, h34, h54, and_self, ↓reduceIte]

private theorem blockInputsNK_pathHigh (s : Statement) (w : SpendWitnessNK) (b : ℕ)
    (h54 : 54 ≤ b) (h57 : b < 57) :
    blockInputsNK s w b =
      (nodeInitState b 0 (pathChildren s w (b - 33)).2, absorb10 (pathChildren s w (b - 33)).1) := by
  unfold blockInputsNK
  simp only [show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega, show b ≠ 3 by omega,
    show ¬(4 ≤ b ∧ b < 25) by omega, show b ≠ 25 by omega, show b ≠ 26 by omega,
    show b ≠ 27 by omega, show b ≠ 28 by omega, show b ≠ 29 by omega, show b ≠ 30 by omega,
    show b ≠ 31 by omega, show b ≠ 32 by omega, show b ≠ 33 by omega,
    show ¬(34 ≤ b ∧ b < 54) by omega, h54, h57, and_self, ↓reduceIte]

def bitM (n k : ℕ) : M := if n.testBit k then 1 else 0

/-- Table entry at logical row `r < 1024`, column `c < 27` for the split-key witness. -/
def tableNK (s : Statement) (w : SpendWitnessNK) (r c : ℕ) : M :=
  let b := r / 16
  let loc := r % 16
  if b < 57 then
    let inp := blockInputsNK s w b
    if loc ≤ 12 then blockRowM inp.1 inp.2 loc c else 0
  else if 57 ≤ b ∧ b < 63 then
    let l := (b - 57) * 4 + loc / 4
    let cur := curDigest s w l
    let ch := pathChildren s w l
    let bit := if hl : l < 24 then (w.path ⟨l, hl⟩).1 else false
    if loc % 4 = 1 then
      if c = 0 then bitWord bit
      else if hc : 1 ≤ c ∧ c < 11 then cur ⟨c - 1, by omega⟩
      else 0
    else if loc % 4 = 2 then
      if hc : c < 10 then ch.1 ⟨c, hc⟩
      else if hc2 : c < 20 then ch.2 ⟨c - 10, by omega⟩
      else 0
    else 0
  else if r = 1008 then
    if c < 10 then bitM w.inputValue.val c else if c = 10 then w.inputValue.val else 0
  else if r = 1009 then
    if c < 10 then bitM w.inputValue.val (10 + c) else 0
  else if r = 1020 then
    if c < 10 then bitM w.inputValue.val (20 + c) else 0
  else if r = 1010 then
    if c < 10 then bitM w.outputValue.val c else if c = 10 then w.outputValue.val else 0
  else if r = 1011 then
    if c < 10 then bitM w.outputValue.val (10 + c) else 0
  else if r = 1022 then
    if c < 10 then bitM w.outputValue.val (20 + c) else 0
  else if r = 1012 then
    if c < 10 then bitM w.changeValue.val c else if c = 10 then w.changeValue.val else 0
  else if r = 1013 then
    if c < 10 then bitM w.changeValue.val (10 + c) else 0
  else if r = 1016 then
    if c < 10 then bitM w.changeValue.val (20 + c) else 0
  else if r = 1014 then
    let rest := w.inputValue.val - w.outputValue.val
    if c = 0 then w.inputValue.val
    else if c = 1 then w.outputValue.val
    else if c = 2 then rest
    else if 3 ≤ c ∧ c < 19 then bitM rest (c - 3)
    else 0
  else if r = 1015 then
    let rest := w.inputValue.val - w.outputValue.val
    if c = 0 then rest
    else if c = 1 then w.changeValue.val
    else if 2 ≤ c ∧ c < 16 then bitM rest (14 + c)
    else 0
  else if r = 1017 then
    if c = 0 then bitWord w.pair.secondOccupied
    else if c = 1 then bitWord (w.path 0).1
    else 0
  else 0

def buildTraceNK (s : Statement) (w : SpendWitnessNK) : Witness M :=
  fun c i => tableNK s w (number i).val c.val

theorem cellM_buildTraceNK (s : Statement) (w : SpendWitnessNK) {r c : ℕ}
    (hr : r < 1024) (hc : c < 27) :
    cellM (buildTraceNK s w) r c = tableNK s w r c := by
  simp only [cellM, buildTraceNK, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc,
    Equiv.apply_symm_apply]
  rfl

/-! ## 3. Bit-decomposition and Poseidon2 row verification -/

private theorem binary_reconstruct (n : ℕ) (hn : n < 2 ^ 30) :
    (∑ i : Fin 30, (2 : F) ^ i.val * algebraMap M F (bitM n i.val)) = algebraMap M F (n : M) := by
  have hnat : ∀ k (m : ℕ), m < 2 ^ k →
      (∑ i : Fin k, (2 : ℕ) ^ i.val * (if m.testBit i.val then 1 else 0)) = m := by
    intro k
    induction k with
    | zero => intro m hm; simp at hm ⊢; omega
    | succ k ih =>
      intro m hm
      rw [Fin.sum_univ_succ]
      have hdiv : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
      have hstep := ih (m / 2) hdiv
      have hshift : ∀ i : Fin k, m.testBit (i.val + 1) = (m / 2).testBit i.val := by
        intro i; rw [Nat.testBit_div_two]
      have hsum : (∑ i : Fin k, 2 ^ (i.val + 1) * (if m.testBit (i.val + 1) then 1 else 0)) =
          2 * (∑ i : Fin k, 2 ^ i.val * (if (m / 2).testBit i.val then 1 else 0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hshift i, pow_succ', mul_assoc]
      have h0 : (2 : ℕ) ^ (0 : Fin (k + 1)).val * (if m.testBit (0 : Fin (k + 1)).val = true then 1 else 0) = m % 2 := by
        rw [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
        by_cases hodd : m % 2 = 1
        · simp [hodd]
        · simp [hodd]; omega
      rw [h0]
      simp only [Fin.val_succ]
      rw [hsum, hstep]
      omega
  have hm := congrArg (fun x : ℕ => algebraMap M F (x : M)) (hnat 30 n hn)
  simp only [Nat.cast_sum, map_sum, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    Nat.cast_ofNat, map_ofNat] at hm
  rw [← hm]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold bitM
  split_ifs <;> simp

private theorem bitM_bool (n k : ℕ) :
    (algebraMap M F (bitM n k)) ^ 2 - algebraMap M F (bitM n k) = 0 := by
  unfold bitM
  split_ifs <;> simp

private theorem poseidon_of_blockRowM (r : ℕ) (hact : r / 16 < 57 ∧ r % 16 < 11)
    (init msg : StateM) (z y x : State)
    (hz : ∀ c < 27, z c = liftState (blockRowM init msg (r % 16)) c)
    (hy : ∀ c < 24, y c = liftState (blockRowM init msg (r % 16 + 1)) c)
    (hx : r % 16 = 0 → ∀ c < 14, x c = liftState (blockRowM init msg 12) c)
    (j : Fin 7) : poseidon r z y x j.val = 0 := by
  let loc := r % 16
  unfold poseidon
  rw [ite_eq_left hact]
  obtain ⟨hnext, haux⟩ := V2.Redirect.reference init msg loc hact.2
  have hstep_eq :
      (∀ c < 24, (step loc z x).1 c = (step loc (liftState (blockRowM init msg loc))
          (liftState (blockRowM init msg (loc ^^^ 12)))).1 c) ∧
      (∀ k < 4, (step loc z x).2 k = (step loc (liftState (blockRowM init msg loc))
          (liftState (blockRowM init msg (loc ^^^ 12)))).2 k) := by
    unfold step
    split_ifs with h0 h1 h5 h8
    · refine ⟨fun c hc => ?_, fun _ _ => rfl⟩
      exact V2.Redirect.fl_congr _ (V2.Redirect.fl_congr _ (V2.Redirect.ext_congr fun k hk => by
        split
        · rw [hz k (by omega), hx h0 k (by assumption), show loc = 0 from h0,
            show r % 16 = 0 from h0, show (0 : ℕ) ^^^ 12 = 12 by decide]
        · exact hz k (by omega))) c hc
    · refine ⟨fun c hc => V2.Redirect.fl_congr _ (V2.Redirect.fl_congr _
          (fun k hk => hz k (by omega))) c hc, fun _ _ => rfl⟩
    · unfold quad
      have hu := V2.Redirect.pr_congr (4 * (loc - 2)) (fun k hk => hz k (by omega)) (hz 0 (by decide))
      have hv := V2.Redirect.pr_congr (4 * (loc - 2) + 1) hu (hz 24 (by decide))
      have hw := V2.Redirect.pr_congr (4 * (loc - 2) + 2) hv (hz 25 (by decide))
      have hx' := V2.Redirect.pr_congr (4 * (loc - 2) + 3) hw (hz 26 (by decide))
      refine ⟨hx', fun k _ => ?_⟩
      cases k with
      | zero => exact congrArg₂ Sub.sub (hz 24 (by decide)) (hu 0 (by decide))
      | succ k1 =>
        cases k1 with
        | zero => exact congrArg₂ Sub.sub (hz 25 (by decide)) (hv 0 (by decide))
        | succ k2 =>
          cases k2 with
          | zero => exact congrArg₂ Sub.sub (hz 26 (by decide)) (hw 0 (by decide))
          | succ _ => rfl
    · refine ⟨fun c hc => ?_, fun _ _ => rfl⟩
      have hu := V2.Redirect.pr_congr (16 + 2 * (loc - 6)) (fun k hk => hz k (by omega)) (hz 0 (by decide))
      exact V2.Redirect.pr_congr _ hu (hu 0 (by decide)) c hc
    · refine ⟨fun c hc => V2.Redirect.fl_congr _ (V2.Redirect.fl_congr _
          (fun k hk => hz k (by omega))) c hc, fun _ _ => rfl⟩
  by_cases hj6 : j.val < 6
  · rw [ite_eq_left hj6]
    apply sub_eq_zero.mpr
    unfold pack
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    have hc : 4 * j.val + t.val < 24 := by omega
    rw [hy _ hc, hstep_eq.1 _ hc, hnext _ hc]
    exact congrArg (algebraMap M F) (V2.Redirect.blockRowM_lt24 init msg (loc + 1) (by omega) _ hc)
  · rw [ite_eq_right hj6]
    unfold pack
    apply Finset.sum_eq_zero
    intro t _
    rw [mul_eq_zero]
    right
    rw [Nat.mul_zero, zero_add, hstep_eq.2 t.val t.isLt]
    exact haux t

/-- Every Poseidon2 lane `j < 7` vanishes on every row of `buildTraceNK s w`. -/
theorem buildTraceNK_poseidon (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (i : Row) (j : Fin 7) :
    poseidon (number i).val
      (cell (ordered D (buildTraceNK s w)) (number i).val)
      (cell (ordered D (buildTraceNK s w)) ((number i).val + 1))
      (cell (ordered D (buildTraceNK s w)) ((number i).val ^^^ 12)) j.val = 0 := by
  let r := (number i).val
  have hr : r < 1024 := (number i).isLt
  by_cases hact : r / 16 < 57 ∧ r % 16 < 11
  · let b := r / 16
    let inp := blockInputsNK s w b
    refine poseidon_of_blockRowM r hact inp.1 inp.2 _ _ _ ?_ ?_ ?_ j
    · intro c hc
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr hc]
      unfold tableNK; dsimp only
      rw [ite_eq_left hact.1, ite_eq_left (show r % 16 ≤ 12 by omega)]; rfl
    · intro c hc
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by omega) (by omega)]
      unfold tableNK; dsimp only
      rw [show (r + 1) / 16 = b by omega, show (r + 1) % 16 = r % 16 + 1 by omega,
        ite_eq_left hact.1, ite_eq_left (show r % 16 + 1 ≤ 12 by omega)]; rfl
    · intro h0 c hc
      have hr12_lt : r ^^^ 12 < 1024 := Nat.xor_lt_two_pow (n := 10) (by omega) (by decide)
      have hr12 : r ^^^ 12 = 16 * b + 12 := by rw [show r = 16 * b by omega]; exact xor12_mul16 b
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr12_lt (by omega), hr12]
      unfold tableNK; dsimp only
      rw [show (16 * b + 12) / 16 = b by omega, show (16 * b + 12) % 16 = 12 by omega,
        ite_eq_left hact.1, ite_eq_left (show (12 : ℕ) ≤ 12 by decide)]; rfl
  · unfold poseidon; rw [ite_eq_right hact]

/-! ## 4. Block cell and output identities on `buildTraceNK` -/

private theorem block_init_cell (s : Statement) (w : SpendWitnessNK) (b : ℕ) (hb : b < 57)
    (c : ℕ) (hc : c < 24) :
    cellM (buildTraceNK s w) (16 * b) c = (blockInputsNK s w b).1 c := by
  rw [cellM_buildTraceNK s w (by omega) (by omega)]
  simp only [tableNK, show (16 * b) / 16 = b by omega,
    show (16 * b) % 16 = 0 by omega, hb, show (0 : ℕ) ≤ 12 by decide, ↓reduceIte]
  rw [V2.Redirect.blockRowM_lt24 _ _ 0 (by decide) c hc]
  unfold blockState; rfl

private theorem block_out_cell (s : Statement) (w : SpendWitnessNK) (b : ℕ) (hb : b < 57)
    (c : ℕ) (hc : c < 24) :
    cellM (buildTraceNK s w) (16 * b + 11) c =
      blockState (blockInputsNK s w b).1 (blockInputsNK s w b).2 11 c := by
  rw [cellM_buildTraceNK s w (by omega) (by omega)]
  simp only [tableNK, show (16 * b + 11) / 16 = b by omega,
    show (16 * b + 11) % 16 = 11 by omega, hb, show (11 : ℕ) ≤ 12 by decide, ↓reduceIte]
  exact V2.Redirect.blockRowM_lt24 _ _ 11 (by decide) c hc

private theorem block_msg_cell (s : Statement) (w : SpendWitnessNK) (b : ℕ) (hb : b < 57)
    (c : ℕ) (hc : c < 24) :
    cellM (buildTraceNK s w) (16 * b + 12) c = (blockInputsNK s w b).2 c := by
  rw [cellM_buildTraceNK s w (by omega) (by omega)]
  simp only [tableNK, show (16 * b + 12) / 16 = b by omega,
    show (16 * b + 12) % 16 = 12 by omega, hb, show (12 : ℕ) ≤ 12 by decide, ↓reduceIte]
  simp only [blockRowM, show ¬(2 ≤ 12 ∧ 12 ≤ 5) by decide, show ¬(12 < 12) by decide, hc, ↓reduceIte]
  rfl

private theorem compress_of_nodeInit (b : ℕ) (occW : M) (left right : Digest24) :
    (fun k : Fin 10 => blockState (nodeInitState b occW right) (absorb10 left) 11 k.val) =
      B3.compress b occW left right := by
  funext k
  unfold B3.compress
  have hst : (fun i => if i < 14 then nodeInitState b occW right i + absorb10 left i
        else nodeInitState b occW right i) =
      (fun i => if hi : i < 10 then left ⟨i, hi⟩
        else if hj : i < 20 then right ⟨i - 10, by omega⟩
        else suffixB3 b occW i) := by
    funext i
    change (if i < 14 then
      (if hi : 10 ≤ i ∧ i < 20 then (right ⟨i - 10, by omega⟩ : M) else suffixB3 b occW i) +
      (if hi : i < 10 then (left ⟨i, hi⟩ : M) else 0)
      else if hi : 10 ≤ i ∧ i < 20 then (right ⟨i - 10, by omega⟩ : M) else suffixB3 b occW i) =
      (if hi : i < 10 then (left ⟨i, hi⟩ : M)
       else if hj : i < 20 then (right ⟨i - 10, by omega⟩ : M)
       else suffixB3 b occW i)
    by_cases h10 : i < 10
    · have hsuf : suffixB3 b occW i = 0 := by
        unfold suffixB3; simp [show i ≠ 23 by omega, show i ≠ 22 by omega]
      simp [h10, show i < 14 by omega, show ¬(10 ≤ i ∧ i < 20) by omega, hsuf]; exact zero_add _
    · by_cases h20 : i < 20
      · by_cases h14 : i < 14 <;> simp [h10, h14, h20, show 10 ≤ i ∧ i < 20 by omega]
      · simp [h10, h20, show ¬(i < 14) by omega]; rfl
  exact congrFun (V2Model.B3.absorbed _ _ _ hst) k.val

private theorem compress_eq_nodeCompress (b : ℕ) (hb : b ≠ 4) (hb33 : b ≠ 33)
    (left right : Digest24) :
    B3.compress b 0 left right = modelPoseidon24Ops.nodeCompress left right := by
  funext k
  have hsuf : ∀ i, suffixB3 b 0 i = if i = 23 then (0x41531005 : M) else 0 := by
    intro i; unfold suffixB3; simp [hb, hb33]
  change blockState (fun i => if hi : i < 10 then left ⟨i, hi⟩
      else if hj : i < 20 then right ⟨i - 10, by omega⟩ else suffixB3 b 0 i) (fun _ => 0) 11 k.val =
    modelPoseidon24Ops.nodeCompress left right k
  simp_rw [hsuf]
  rfl

private theorem compress_eq_pairHash (b : ℕ) (hb : b = 4 ∨ b = 33) (flag : Bool)
    (left right : Digest24) :
    B3.compress b (bitWord flag) left right = pairHash flag left right := by
  funext k
  have hsuf : ∀ i, suffixB3 b (bitWord flag) i =
      if i = 23 then (0x41531006 : M) else if i = 22 then bitWord flag else 0 := by
    intro i; unfold suffixB3; simp [hb]
  change blockState (fun i => if hi : i < 10 then left ⟨i, hi⟩
      else if hj : i < 20 then right ⟨i - 10, by omega⟩ else suffixB3 b (bitWord flag) i) (fun _ => 0) 11 k.val =
    pairHash flag left right k
  simp_rw [hsuf]
  cases flag <;> rfl

private theorem notePair_out (own slt : Digest24) (val asset : M) :
    (fun k : Fin 10 =>
      blockState (blockState noteInitState (noteMsg1 own slt) 11) (noteMsg2 slt val asset) 11 k.val) =
      modelPoseidon24Ops.noteCommitment own val asset slt := rfl

private theorem pathBlock_out (s : Statement) (w : SpendWitnessNK) (l : ℕ) (hl : l < 24) :
    rowDigest (buildTraceNK s w) (16 * pathBlock l + 11) 0 = curDigest s w (l + 1) := by
  have hpb_lt : pathBlock l < 57 := by unfold pathBlock; split_ifs <;> omega
  have hrow : rowDigest (buildTraceNK s w) (16 * pathBlock l + 11) 0 =
      fun k : Fin 10 => blockState (blockInputsNK s w (pathBlock l)).1
        (blockInputsNK s w (pathBlock l)).2 11 k.val := by
    funext k; unfold rowDigest; rw [Nat.zero_add]
    exact block_out_cell s w (pathBlock l) hpb_lt k.val (by omega)
  rw [hrow]
  have hcur_step : curDigest s w (l + 1) =
      let ch := pathChildren s w l
      if l = 0 then pairHash w.pair.secondOccupied ch.1 ch.2
      else modelPoseidon24Ops.nodeCompress ch.1 ch.2 := by
    unfold curDigest B3.fold
    simp only [show l + 1 ≠ 0 by omega, ↓reduceIte, show l + 1 - 1 = l by omega]
    have hpre : (fun i : Fin l => pathPrefix w (l + 1) i.castSucc) = pathPrefix w l := by
      funext i; rfl
    rw [hpre]
    have hlast : pathPrefix w (l + 1) ⟨l, Nat.lt_succ_self l⟩ = w.path ⟨l, hl⟩ := by
      unfold pathPrefix; congr 1; ext; dsimp only; omega
    rw [hlast]
    unfold merkleStep pathChildren
    simp only [hl, ↓reduceDIte]
    by_cases hl0 : l = 0 <;> cases (w.path ⟨l, hl⟩).1 <;> simp [hl0, curDigest]
  rw [hcur_step]
  by_cases hl0 : l = 0
  · subst l
    have hpb0 : pathBlock 0 = 4 := rfl
    rw [hpb0, blockInputsNK_pathLow s w 4 (by decide) (by decide)]
    simp only [↓reduceIte, Nat.sub_self]
    rw [compress_of_nodeInit, compress_eq_pairHash 4 (Or.inl rfl)]
  · by_cases hl21 : l < 21
    · have hpb : pathBlock l = 4 + l := by unfold pathBlock; simp [hl21]
      rw [hpb, blockInputsNK_pathLow s w (4 + l) (by omega) (by omega)]
      simp only [show 4 + l ≠ 4 by omega, show 4 + l - 4 = l by omega, hl0, ↓reduceIte]
      rw [compress_of_nodeInit, compress_eq_nodeCompress (4 + l) (by omega) (by omega)]
    · have hpb : pathBlock l = 33 + l := by unfold pathBlock; simp [hl21]
      rw [hpb, blockInputsNK_pathHigh s w (33 + l) (by omega) (by omega)]
      simp only [show 33 + l - 33 = l by omega, hl0, ↓reduceIte]
      rw [compress_of_nodeInit, compress_eq_nodeCompress (33 + l) (by omega) (by omega)]

private theorem block33_out (s : Statement) (w : SpendWitnessNK) :
    rowDigest (buildTraceNK s w) (16 * 33 + 11) 0 = outputPairLeaf s := by
  funext k
  unfold rowDigest; rw [Nat.zero_add, block_out_cell s w 33 (by decide) k.val (by omega), blockInputsNK_33]
  unfold outputPairLeaf
  cases ht : s.transfer
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact (congrFun (compress_of_nodeInit 33 0 s.change zeroDigest24) k).trans
      (congrFun (compress_eq_pairHash 33 (Or.inr rfl) false s.change zeroDigest24) k)
  · simp only [ht, ↓reduceIte]
    exact (congrFun (compress_of_nodeInit 33 1 s.recipient s.change) k).trans
      (congrFun (compress_eq_pairHash 33 (Or.inr rfl) true s.recipient s.change) k)

private theorem appendBlock_out (s : Statement) (w : SpendWitnessNK) (lvl : ℕ) (hlvl : lvl < 20) :
    rowDigest (buildTraceNK s w) (16 * (34 + lvl) + 11) 0 = appendFold s (lvl + 1) := by
  funext k
  unfold rowDigest
  rw [Nat.zero_add, block_out_cell s w (34 + lvl) (by omega) k.val (by omega),
    blockInputsNK_append s w (34 + lvl) (by omega) (by omega)]
  dsimp only
  simp only [show 34 + lvl - 34 = lvl by omega]
  conv_rhs => unfold appendFold
  cases hb : s.appendIndex.testBit lvl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact (congrFun (compress_of_nodeInit (34 + lvl) 0 (appendFold s lvl) (emptyRootDigest lvl)) k).trans
      (congrFun (compress_eq_nodeCompress (34 + lvl) (by omega) (by omega) _ _) k)
  · simp only [hb, ↓reduceIte]
    exact (congrFun (compress_of_nodeInit (34 + lvl) 0 (s.frontier lvl) (appendFold s lvl)) k).trans
      (congrFun (compress_eq_nodeCompress (34 + lvl) (by omega) (by omega) _ _) k)

/-! ## 5. Modular payment-lane proofs on `buildTraceNK` -/

private theorem buildTraceNK_initial (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (b : ℕ) (hb : b < 64) (i : ℕ) (hi : i < 24) :
    initialNK s b (cell (ordered D (buildTraceNK s w)) (16 * b)) i = 0 := by
  by_cases hb57 : b < 57
  · have hcell : cell (ordered D (buildTraceNK s w)) (16 * b) i =
        algebraMap M F ((blockInputsNK s w b).1 i) := by
      rw [cell_ordered_eq_lift, block_init_cell s w b hb57 i hi]; rfl
    unfold initialNK
    by_cases hb0 : b = 0
    · subst b; simp only [↓reduceIte, hcell, blockInputsNK_0]
      by_cases h1020 : 10 ≤ i ∧ i < 20
      · simp [h1020]
      · simp only [h1020, ↓reduceIte, ↓reduceDIte]; exact sub_self _
    · simp only [hb0, ↓reduceIte]
      by_cases hnode : node b
      · simp only [hnode, ↓reduceIte]
        by_cases hskip : (10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)
        · simp only [hskip, ↓reduceIte]
        · simp only [hskip, ↓reduceIte, hcell]
          have hval : (blockInputsNK s w b).1 i = suffixB3 b (outputBit s b) i := by
            unfold node at hnode
            rcases hnode with ⟨h4, h25⟩ | ⟨h33, h57⟩
            · rw [blockInputsNK_pathLow s w b h4 h25]
              have hnot : ¬(10 ≤ i ∧ i < 20) := fun h => hskip (Or.inl ⟨h.1, h.2, by omega⟩)
              simp only [nodeInitState, hnot, ↓reduceDIte, outputBit, show b ≠ 33 by omega, false_and, ↓reduceIte]
              by_cases hb4 : b = 4
              · subst b; have hi22 : i ≠ 22 := fun e => hskip (Or.inr ⟨rfl, e⟩)
                simp [suffixB3, hi22]
              · simp [hb4]
            · by_cases hb33 : b = 33
              · subst b
                rw [blockInputsNK_33]
                cases ht : s.transfer
                · simp only [ht, Bool.false_eq_true, ↓reduceIte, nodeInitState,
                    outputBit, and_false, suffixB3]
                  by_cases h1020 : 10 ≤ i ∧ i < 20
                  · simp [h1020, zeroDigest24, show i ≠ 23 by omega, show i ≠ 22 by omega]; rfl
                  · simp [h1020]
                · have hnot : ¬(10 ≤ i ∧ i < 20) := fun h => hskip (Or.inl ⟨h.1, h.2, by simp [ht]⟩)
                  simp [ht, nodeInitState, hnot, outputBit]
              · by_cases hb54 : b < 54
                · rw [blockInputsNK_append s w b (by omega) hb54]
                  have hnot : ¬(10 ≤ i ∧ i < 20) := fun h => hskip (Or.inl ⟨h.1, h.2, by omega⟩)
                  simp only [outputBit, hb33, false_and, ↓reduceIte]
                  cases hbt : s.appendIndex.testBit (b - 34) <;> simp [hbt, nodeInitState, hnot]
                · rw [blockInputsNK_pathHigh s w b (by omega) h57]
                  have hnot : ¬(10 ≤ i ∧ i < 20) := fun h => hskip (Or.inl ⟨h.1, h.2, by omega⟩)
                  simp [nodeInitState, hnot, outputBit, hb33]
          rw [hval]; exact sub_self _
      · simp only [hnode, ↓reduceIte]
        by_cases hspec : fixedNK s b ∨ note s b ∨ b = 3 ∨ b = 25
        · simp only [hspec, ↓reduceIte, hcell]
          have hcases : b = 1 ∨ b = 3 ∨ b = 25 ∨ b = 27 ∨ b = 28 ∨ b = 30 ∨ b = 32 := by
            unfold fixedNK note at hspec; tauto
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [blockInputsNK_1]; simp only [noteInitState, note, ↓reduceIte, true_or]
            by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
          · rw [blockInputsNK_3]; simp only [authInitState, note, fixedNK, ↓reduceIte]
            by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
          · rw [blockInputsNK_25]; simp only [initial25, note, fixedNK, ↓reduceIte]
            by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
          · rw [blockInputsNK_27]; cases ht : s.transfer
            · simp only [note, fixedNK, ht, ↓reduceIte, Bool.false_eq_true, false_and, or_self]
              by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
            · simp only [noteInitState, note, ht, ↓reduceIte, and_self, or_true]
              by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
          · rw [blockInputsNK_28]; cases ht : s.transfer
            · simp only [note, fixedNK, ht, ↓reduceIte, Bool.false_eq_true, false_and, or_self]
              by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
            · exfalso; unfold fixedNK note at hspec; simp [ht] at hspec
          · rw [blockInputsNK_30]; simp only [noteInitState, note, ↓reduceIte, true_or]
            by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
          · rw [blockInputsNK_32]; cases ht : s.transfer
            · simp only [note, fixedNK, ht, ↓reduceIte, Bool.false_eq_true, false_and, or_self]
              by_cases h14 : i = 14 <;> by_cases h15 : i = 15 <;> simp [h14, h15, map_ofNat, map_zero]
            · exfalso; unfold fixedNK note at hspec; simp [ht] at hspec
        · simp [hspec]
  · unfold initialNK node fixedNK note
    simp [show b ≠ 0 by omega, show ¬(4 ≤ b ∧ b < 25) by omega,
      show ¬(33 ≤ b ∧ b < 57) by omega, show b ≠ 1 by omega, show b ≠ 3 by omega,
      show b ≠ 25 by omega, show b ≠ 27 by omega, show b ≠ 28 by omega,
      show b ≠ 30 by omega, show b ≠ 32 by omega]

private theorem buildTraceNK_msg_tail (s : Statement) (w : SpendWitnessNK)
    (b : ℕ) (hb : b < 57) (j : ℕ) (hch : chunkNK s b ≤ j) (hj : j < 24) :
    (blockInputsNK s w b).2 j = domainWordB3 s b j := by
  by_cases h4 : 4 ≤ b ∧ b < 25
  · rw [blockInputsNK_pathLow s w b h4.1 h4.2]
    have h10 : 10 ≤ j := by unfold chunkNK fixedNK node at hch; split_ifs at hch <;> omega
    simp [absorb10, domainWordB3, show b ≠ 29 by omega, show b ≠ 32 by omega, show ¬(j < 10) by omega]
  · by_cases h34 : 34 ≤ b ∧ b < 54
    · rw [blockInputsNK_append s w b h34.1 h34.2]
      have h10 : 10 ≤ j := by unfold chunkNK fixedNK node at hch; split_ifs at hch <;> omega
      simp only [domainWordB3, show b ≠ 29 by omega, show b ≠ 32 by omega, false_and, ↓reduceIte]
      cases hbt : s.appendIndex.testBit (b - 34) <;> simp [hbt, absorb10, show ¬(j < 10) by omega]
    · by_cases h54 : 54 ≤ b ∧ b < 57
      · rw [blockInputsNK_pathHigh s w b h54.1 h54.2]
        have h10 : 10 ≤ j := by unfold chunkNK fixedNK node at hch; split_ifs at hch <;> omega
        simp [absorb10, domainWordB3, show b ≠ 29 by omega, show b ≠ 32 by omega, show ¬(j < 10) by omega]
      · have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 25 ∨ b = 26 ∨
            b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h10 : 10 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_0]; simp [absorb10, domainWordB3, show ¬(j < 10) by omega]
        · have h14 : 14 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_1]; simp [noteMsg1, domainWordB3, show ¬(j < 10) by omega, show ¬(j < 14) by omega]
        · have h8 : 8 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_2]; simp [noteMsg2, domainWordB3, show ¬(j < 6) by omega, show j ≠ 6 by omega, show j ≠ 7 by omega]
        · have h10 : 10 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_3]; simp [absorb10, domainWordB3, show ¬(j < 10) by omega]
        · have h14 : 14 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_25]; simp [first, domainWordB3, show ¬(j < 14) by omega]
        · have h6 : 6 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_26]; simp [second, domainWordB3, show ¬(j < 6) by omega]
        · rw [blockInputsNK_27]; cases ht : s.transfer
          · simp [domainWordB3, ht]
          · have h14 : 14 ≤ j := by simpa [chunkNK, fixedNK, node, ht] using hch
            simp [noteMsg1, domainWordB3, ht, show ¬(j < 10) by omega, show ¬(j < 14) by omega]
        · rw [blockInputsNK_28]; cases ht : s.transfer
          · simp [domainWordB3, ht]
          · have h8 : 8 ≤ j := by simpa [chunkNK, fixedNK, node, ht] using hch
            simp [noteMsg2, domainWordB3, ht, show ¬(j < 6) by omega, show j ≠ 6 by omega, show j ≠ 7 by omega]
        · rw [blockInputsNK_29]; simp [domainWordB3]
        · have h14 : 14 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_30]; simp [noteMsg1, domainWordB3, show ¬(j < 10) by omega, show ¬(j < 14) by omega]
        · have h8 : 8 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_31]; simp [noteMsg2, domainWordB3, show ¬(j < 6) by omega, show j ≠ 6 by omega, show j ≠ 7 by omega]
        · rw [blockInputsNK_32]; cases ht : s.transfer <;> simp [domainWordB3, ht]
        · have h10 : 10 ≤ j := by simpa [chunkNK, fixedNK, node] using hch
          rw [blockInputsNK_33]; cases ht : s.transfer <;> simp [absorb10, domainWordB3, ht, show ¬(j < 10) by omega]

private theorem buildTraceNK_amount (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (r : ℕ) (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) (i : ℕ) (hi : i < 36) :
    amount (cell (ordered D (buildTraceNK s w)) r)
      (cell (ordered D (buildTraceNK s w)) (r + 1))
      (cell (ordered D (buildTraceNK s w)) (r ^^^ 12)) i = 0 := by
  have checkOne (val : Fin (2 ^ 30)) (r0 r1 r2 : ℕ)
      (hr0 : r0 < 1024) (hr1 : r1 < 1024) (hr2 : r2 < 1024)
      (hz : ∀ c < 10, tableNK s w r0 c = bitM val.val c)
      (hz10 : tableNK s w r0 10 = (val.val : M))
      (hy : ∀ c < 10, tableNK s w r1 c = bitM val.val (10 + c))
      (hy10 : tableNK s w r1 10 = 0)
      (hx : ∀ c < 10, tableNK s w r2 c = bitM val.val (20 + c))
      (hx10 : tableNK s w r2 10 = 0) :
      amount (cell (ordered D (buildTraceNK s w)) r0)
        (cell (ordered D (buildTraceNK s w)) r1)
        (cell (ordered D (buildTraceNK s w)) r2) i = 0 := by
    have hv : ∀ j < 30,
        (if j < 10 then cell (ordered D (buildTraceNK s w)) r0 j
         else if j < 20 then cell (ordered D (buildTraceNK s w)) r1 (j - 10)
         else cell (ordered D (buildTraceNK s w)) r2 (j - 20)) =
        algebraMap M F (bitM val.val j) := by
      intro j hj
      by_cases h10 : j < 10
      · simp only [h10, ↓reduceIte]
        rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr0 (by omega), hz j h10]; rfl
      · by_cases h20 : j < 20
        · simp only [h10, h20, ↓reduceIte]
          rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr1 (by omega), hy (j - 10) (by omega),
            show 10 + (j - 10) = j by omega]; rfl
        · simp only [h10, h20, ↓reduceIte]
          rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr2 (by omega), hx (j - 20) (by omega),
            show 20 + (j - 20) = j by omega]; rfl
    unfold amount
    by_cases h30 : i = 30
    · simp only [h30, ↓reduceIte]
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr0 (by decide), hz10]
      unfold binaryValue
      have hsum : (∑ j : Fin 30, (2 : F) ^ j.val *
          (if j.val < 10 then cell (ordered D (buildTraceNK s w)) r0 j.val
           else if j.val < 20 then cell (ordered D (buildTraceNK s w)) r1 (j.val - 10)
           else cell (ordered D (buildTraceNK s w)) r2 (j.val - 20))) =
          ∑ j : Fin 30, (2 : F) ^ j.val * algebraMap M F (bitM val.val j.val) :=
        Finset.sum_congr rfl fun j _ => by rw [hv j.val j.isLt]
      rw [hsum, binary_reconstruct val.val val.isLt]; exact sub_self _
    · by_cases h31 : i = 31
      · subst i; simp only [show (31 : ℕ) ≠ 30 by decide, ↓reduceIte]
        rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr1 (by decide), hy10]
        exact map_zero _
      · by_cases h32 : i = 32
        · subst i; simp only [show (32 : ℕ) ≠ 30 by decide, show (32 : ℕ) ≠ 31 by decide, ↓reduceIte]
          rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr2 (by decide), hx10]
          exact map_zero _
        · simp only [h30, h31, h32, ↓reduceIte, bits]
          by_cases hlt : i < 30
          · simp only [hlt, ↓reduceIte, hv i hlt]; exact bitM_bool val.val i
          · simp [hlt]
  rcases hr with rfl | rfl | rfl
  · exact checkOne w.inputValue 1008 1009 1020 (by decide) (by decide) (by decide)
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
  · exact checkOne w.outputValue 1010 1011 1022 (by decide) (by decide) (by decide)
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
  · exact checkOne w.changeValue 1012 1013 1016 (by decide) (by decide) (by decide)
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])
      (fun c hc => by simp [tableNK, hc]) (by simp [tableNK])

private theorem buildTraceNK_conservation (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (hBal : w.inputValue.val = w.outputValue.val + w.changeValue.val + s.fee.val)
    (i : ℕ) (hi : i < 36) :
    conservation s (cell (ordered D (buildTraceNK s w)) 1014)
      (cell (ordered D (buildTraceNK s w)) 1015) i = 0 := by
  let rest := w.inputValue.val - w.outputValue.val
  have hrest_lt : rest < 2 ^ 30 := by omega
  have hv : ∀ j < 30,
      (if j < 16 then cell (ordered D (buildTraceNK s w)) 1014 (3 + j)
       else cell (ordered D (buildTraceNK s w)) 1015 (j - 14)) =
      algebraMap M F (bitM rest j) := by
    intro j hj
    by_cases h16 : j < 16
    · simp only [h16, ↓reduceIte]
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by decide) (by omega)]
      simp [tableNK, show 3 ≤ 3 + j ∧ 3 + j < 19 by omega, show 3 + j ≠ 0 by omega,
        show 3 + j ≠ 1 by omega, show 3 + j ≠ 2 by omega, rest]
      rfl
    · simp only [h16, ↓reduceIte]
      rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by decide) (by omega)]
      simp [tableNK, show 2 ≤ j - 14 ∧ j - 14 < 16 by omega, show j - 14 ≠ 0 by omega,
        show j - 14 ≠ 1 by omega, show 14 + (j - 14) = j by omega, rest]
      rfl
  unfold conservation
  by_cases h30 : i = 30
  · subst i; simp only [↓reduceIte]
    rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by decide) (by decide)]
    have h2 : tableNK s w 1014 2 = (rest : M) := by simp [tableNK, rest]
    rw [h2]
    unfold binaryValue
    have hsum : (∑ j : Fin 30, (2 : F) ^ j.val *
        (if j.val < 16 then cell (ordered D (buildTraceNK s w)) 1014 (3 + j.val)
         else cell (ordered D (buildTraceNK s w)) 1015 (j.val - 14))) =
        ∑ j : Fin 30, (2 : F) ^ j.val * algebraMap M F (bitM rest j.val) :=
      Finset.sum_congr rfl fun j _ => by rw [hv j.val j.isLt]
    rw [hsum, binary_reconstruct rest hrest_lt]; exact sub_self _
  · by_cases h33 : i = 33
    · subst i; simp only [show (33 : ℕ) ≠ 30 by decide, ↓reduceIte]
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift,
        cellM_buildTraceNK s w (by decide) (by decide),
        cellM_buildTraceNK s w (by decide) (by decide),
        cellM_buildTraceNK s w (by decide) (by decide)]
      have h0 : tableNK s w 1014 0 = (w.inputValue.val : M) := by simp [tableNK]
      have h1 : tableNK s w 1014 1 = (w.outputValue.val : M) := by simp [tableNK]
      have h2 : tableNK s w 1014 2 = (rest : M) := by simp [tableNK, rest]
      rw [h0, h1, h2]
      have heq : (w.inputValue.val : M) = (w.outputValue.val : M) + (rest : M) := by
        rw [← Nat.cast_add]; exact congrArg (fun n : ℕ => (n : M)) (by omega)
      change algebraMap M F (w.inputValue.val : M) - algebraMap M F (w.outputValue.val : M) -
        algebraMap M F (rest : M) = 0
      rw [heq, map_add]; ring
    · by_cases h34 : i = 34
      · subst i; simp only [show (34 : ℕ) ≠ 30 by decide, show (34 : ℕ) ≠ 33 by decide, ↓reduceIte]
        rw [cell_ordered_eq_lift, cell_ordered_eq_lift,
          cellM_buildTraceNK s w (by decide) (by decide),
          cellM_buildTraceNK s w (by decide) (by decide)]
        have h0 : tableNK s w 1015 0 = (rest : M) := by simp [tableNK, rest]
        have h1 : tableNK s w 1015 1 = (w.changeValue.val : M) := by simp [tableNK]
        rw [h0, h1]
        have heq : (rest : M) = (w.changeValue.val : M) + s.fee := by
          have hc : (rest : M) = (w.changeValue.val : M) + (s.fee.val : M) := by
            rw [← Nat.cast_add]; exact congrArg (fun n : ℕ => (n : M)) (by omega)
          rw [ZMod.natCast_zmod_val] at hc; exact hc
        change algebraMap M F (rest : M) - algebraMap M F (w.changeValue.val : M) - algebraMap M F s.fee = 0
        rw [heq, map_add]; ring
      · simp only [h30, h33, h34, ↓reduceIte, bits]
        by_cases hlt : i < 30
        · simp only [hlt, ↓reduceIte, hv i hlt]; exact bitM_bool rest i
        · simp [hlt]

private theorem buildTraceNK_path_lane (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (r : ℕ) (hr : r < 1024) (hpath : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1) (j : ℕ) :
    path (cell (ordered D (buildTraceNK s w)) r)
      (cell (ordered D (buildTraceNK s w)) (r + 1)) j = 0 := by
  let b := r / 16
  let loc := r % 16
  let l := (b - 57) * 4 + loc / 4
  have hl : l < 24 := by omega
  have hr1_lt : r + 1 < 1024 := by omega
  have hb_next : (r + 1) / 16 = b := by omega
  have hloc_next : (r + 1) % 16 = loc + 1 := by omega
  have hdiv_next : (loc + 1) / 4 = loc / 4 := by omega
  have hmod_next : (loc + 1) % 4 = 2 := by omega
  have hmod_r : loc % 4 = 1 := by omega
  have hb_range : 57 ≤ b ∧ b < 63 := ⟨hpath.1, hpath.2.1⟩
  have hz0 : cell (ordered D (buildTraceNK s w)) r 0 =
      algebraMap M F (bitWord (w.path ⟨l, hl⟩).1) := by
    rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr (by decide)]
    have hb_def : r / 16 = b := rfl
    have hloc_def : r % 16 = loc := rfl
    have hl_def : (b - 57) * 4 + loc / 4 = l := rfl
    simp [tableNK, hb_def, hloc_def, show ¬(b < 57) by omega, hb_range, hmod_r, hl_def, hl, liftM24]
  have hzk : ∀ k (hk : k < 10), cell (ordered D (buildTraceNK s w)) r (k + 1) =
      algebraMap M F (curDigest s w l ⟨k, hk⟩) := by
    intro k hk
    rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr (by omega)]
    have hb_def : r / 16 = b := rfl
    have hloc_def : r % 16 = loc := rfl
    have hl_def : (b - 57) * 4 + loc / 4 = l := rfl
    simp [tableNK, hb_def, hloc_def, show ¬(b < 57) by omega, hb_range, hmod_r, hl_def,
      show 1 ≤ k + 1 ∧ k + 1 < 11 by omega, liftM24]
  have hyL : ∀ k (hk : k < 10), cell (ordered D (buildTraceNK s w)) (r + 1) k =
      algebraMap M F ((pathChildren s w l).1 ⟨k, hk⟩) := by
    intro k hk
    rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr1_lt (by omega)]
    have hl_def : (b - 57) * 4 + loc / 4 = l := rfl
    simp [tableNK, hb_next, hloc_next, hdiv_next, hmod_next, hl_def,
      show ¬(b < 57) by omega, hb_range, hk, liftM24]
  have hyR : ∀ k (hk : k < 10), cell (ordered D (buildTraceNK s w)) (r + 1) (10 + k) =
      algebraMap M F ((pathChildren s w l).2 ⟨k, hk⟩) := by
    intro k hk
    rw [cell_ordered_eq_lift, cellM_buildTraceNK s w hr1_lt (by omega)]
    have hl_def : (b - 57) * 4 + loc / 4 = l := rfl
    simp [tableNK, hb_next, hloc_next, hdiv_next, hmod_next, hl_def,
      show ¬(b < 57) by omega, hb_range,
      show ¬(10 + k < 10) by omega, show 10 + k < 20 by omega, liftM24]
  unfold path
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte, hz0]
    cases (w.path ⟨l, hl⟩).1 <;> simp [bitWord]
  · by_cases hj10 : j ≤ 10
    · simp only [hj0, hj10, ↓reduceIte, hz0]
      cases hbit : (w.path ⟨l, hl⟩).1
      · simp only [bitWord, map_zero, sub_zero, one_mul]
        have h1 := hyL (j - 1) (by omega)
        have h2 : cell (ordered D (buildTraceNK s w)) r j =
            algebraMap M F (curDigest s w l ⟨j - 1, by omega⟩) := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          exact hzk (j - 1) (by omega)
        rw [h1, h2]
        simp [pathChildren, hl, hbit]
      · simp [bitWord]
    · by_cases hj20 : j ≤ 20
      · simp only [hj0, hj10, hj20, ↓reduceIte, hz0]
        cases hbit : (w.path ⟨l, hl⟩).1
        · simp [bitWord]
        · simp only [bitWord, map_one, one_mul]
          have h1 : cell (ordered D (buildTraceNK s w)) (r + 1) (j - 1) =
              algebraMap M F ((pathChildren s w l).2 ⟨j - 11, by omega⟩) := by
            have hj_eq : j - 1 = 10 + (j - 11) := by omega
            conv_lhs => rw [hj_eq]
            exact hyR (j - 11) (by omega)
          have h2 : cell (ordered D (buildTraceNK s w)) r (j - 10) =
              algebraMap M F (curDigest s w l ⟨j - 11, by omega⟩) := by
            have hj_eq : j - 10 = (j - 11) + 1 := by omega
            conv_lhs => rw [hj_eq]
            exact hzk (j - 11) (by omega)
          rw [h1, h2]
          simp [pathChildren, hl, hbit]
      · simp [hj0, hj10, hj20]

private theorem buildTraceNK_digests (D : Geometry M F G) (s : Statement) (w : SpendWitnessNK)
    (hNull : nullifierNK w.nk w.salt = s.nullifier)
    (hChg : s.change = modelPoseidon24Ops.noteCommitment w.changeOwner w.changeValue.val s.asset w.changeSalt)
    (hAnc : curDigest s w 24 = s.anchor)
    (hRec : s.transfer = true →
      s.recipient = modelPoseidon24Ops.noteCommitment w.recipientOwner w.outputValue.val s.asset w.recipientSalt)
    (hApp : AppendPathOK s) (r : ℕ) (hr : r < 1024) (k : Fin 10) :
    digests s r (cell (ordered D (buildTraceNK s w)) r) k = 0 := by
  unfold digests
  set b := r / 16
  set l := r % 16
  by_cases hl11 : l = 11
  · simp only [hl11, ↓reduceIte]
    have hterm : ∀ cond : Prop, [Decidable cond] → ∀ d : Digest,
        (cond → cellM (buildTraceNK s w) r k.val = d k) →
        (if cond then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (d k) else 0) = 0 := by
      intro cond _ d hd
      by_cases hc : cond
      · simp only [hc, ↓reduceIte, cell_ordered_eq_lift, hd hc]; exact sub_self _
      · simp [hc]
    have h1 : (if b = 56 then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.anchor k) else 0) = 0 := by
      apply hterm; intro hb
      have hr_eq : r = 16 * pathBlock 23 + 11 := by change r = 16 * 56 + 11; omega
      rw [hr_eq, ← Nat.zero_add k.val]
      exact congrFun ((pathBlock_out s w 23 (by decide)).trans hAnc) k
    have h2 : (if b = 26 then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.nullifier k) else 0) = 0 := by
      apply hterm; intro hb
      have hr_eq : r = 16 * 26 + 11 := by omega
      rw [hr_eq, block_out_cell s w 26 (by decide) k.val (by omega)]
      exact congrFun hNull k
    have h3 : (if b = 28 ∧ s.transfer = true then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.recipient k) else 0) = 0 := by
      apply hterm; rintro ⟨hb, ht⟩
      have hr_eq : r = 16 * 28 + 11 := by omega
      rw [hr_eq, block_out_cell s w 28 (by decide) k.val (by omega), blockInputsNK_28]
      simp only [ht, ↓reduceIte]
      exact (congrFun (notePair_out w.recipientOwner w.recipientSalt w.outputValue.val s.asset) k).trans
        (congrFun (hRec ht).symm k)
    have h4 : (if b = 31 then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.change k) else 0) = 0 := by
      apply hterm; intro hb
      have hr_eq : r = 16 * 31 + 11 := by omega
      rw [hr_eq, block_out_cell s w 31 (by decide) k.val (by omega), blockInputsNK_31]
      exact (congrFun (notePair_out w.changeOwner w.changeSalt w.changeValue.val s.asset) k).trans
        (congrFun hChg.symm k)
    have h5 : (if b = 53 then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.nextRoot k) else 0) = 0 := by
      apply hterm; intro hb
      have hr_eq : r = 16 * (34 + 19) + 11 := by omega
      rw [hr_eq, ← Nat.zero_add k.val]
      exact congrFun ((appendBlock_out s w 19 (by decide)).trans hApp.nextRootEq) k
    have h6 : (if carry s < 20 ∧ b = 33 + carry s then cell (ordered D (buildTraceNK s w)) r k.val - algebraMap M F (s.after (carry s) k) else 0) = 0 := by
      apply hterm; rintro ⟨hc, hb⟩
      by_cases hc0 : carry s = 0
      · have hr_eq : r = 16 * 33 + 11 := by omega
        rw [hr_eq, ← Nat.zero_add k.val]
        have := hApp.carryEq hc
        rw [hc0] at this ⊢
        exact congrFun ((block33_out s w).trans this) k
      · have hr_eq : r = 16 * (34 + (carry s - 1)) + 11 := by omega
        rw [hr_eq, ← Nat.zero_add k.val]
        have hstep := appendBlock_out s w (carry s - 1) (by omega)
        rw [show carry s - 1 + 1 = carry s by omega] at hstep
        exact congrFun (hstep.trans (hApp.carryEq hc)) k
    change _ + _ + _ + _ + _ + _ = 0
    rw [h1, h2, h3, h4, h5, h6]; ring
  · simp only [hl11, ↓reduceIte]
    by_cases happ : 34 ≤ b ∧ b < 54
    · simp only [happ, ↓reduceIte]
      cases hbit : s.appendIndex.testBit (b - 34)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        by_cases hl0 : l = 0
        · simp only [hl0, ↓reduceIte]
          have hr_eq : r = 16 * b := by omega
          rw [hr_eq, cell_ordered_eq_lift, block_init_cell s w b (by omega) (10 + k.val) (by omega),
            blockInputsNK_append s w b happ.1 happ.2]
          simp only [hbit, Bool.false_eq_true, ↓reduceIte, nodeInitState,
            dite_eq_left (show 10 ≤ 10 + k.val ∧ 10 + k.val < 20 by omega),
            show 10 + k.val - 10 = k.val by omega, emptyRootDigest, liftM24]
          simp [map_natCast]
        · simp [hl0]
      · simp only [hbit, ↓reduceIte]
        by_cases hl12 : l = 12
        · simp only [hl12, ↓reduceIte]
          have hr_eq : r = 16 * b + 12 := by omega
          rw [hr_eq, cell_ordered_eq_lift, block_msg_cell s w b (by omega) k.val (by omega),
            blockInputsNK_append s w b happ.1 happ.2]
          simp [hbit, absorb10, k.isLt, liftM24]
        · simp [hl12]
    · simp [happ]

/-- All 96 payment constraint lanes vanish on every row of `buildTraceNK s w`. -/
theorem buildTraceNK_payment (D : Geometry M F G) (u : Public) (s : Statement)
    (hVal : validate u = some s) (w : SpendWitnessNK)
    (hSpend : SpendNK (publicPaymentOfValidated u s hVal) w)
    (hApp : AppendPathOK s) (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 96) :
    paymentNK s r
      (cell (ordered D (buildTraceNK s w)) r)
      (cell (ordered D (buildTraceNK s w)) (r + 1))
      (cell (ordered D (buildTraceNK s w)) (r ^^^ 12)) i = 0 := by
  obtain ⟨hRel, _, _⟩ := hSpend
  have hNull : nullifierNK w.nk w.salt = s.nullifier := hRel.nullifierEq
  have hBal : w.inputValue.val = w.outputValue.val + w.changeValue.val + s.fee.val := hRel.valueBalance
  have hChg : s.change = modelPoseidon24Ops.noteCommitment w.changeOwner w.changeValue.val s.asset w.changeSalt :=
    hRel.changeCmEq
  have hAnc : curDigest s w 24 = s.anchor := by
    have hpre : pathPrefix w 24 = w.path := by funext j; unfold pathPrefix; congr 1; ext; dsimp only; omega
    simpa only [curDigest, hpre, inputCommitmentNK, publicPaymentOfValidated] using hRel.anchorEq
  have hRec : s.transfer = true →
      s.recipient = modelPoseidon24Ops.noteCommitment w.recipientOwner w.outputValue.val s.asset w.recipientSalt := by
    intro ht
    have hr := hRel.recipientCmEq (by simp [publicPaymentOfValidated, ht])
    simp only [publicPaymentOfValidated, recipientCommitmentNK, ht, ↓reduceIte] at hr
    exact Option.some.inj hr
  have hWdrAmt : s.transfer = false → s.amount = (w.outputValue.val : M) := by
    intro hf
    have hw := hRel.withdrawalAmountEq (by simp [publicPaymentOfValidated, hf])
    simp only [publicPaymentOfValidated, hf, ↓reduceDIte] at hw
    have := congrArg (fun n : ℕ => (n : M)) hw
    rwa [ZMod.natCast_zmod_val] at this
  unfold paymentNK
  by_cases hi24 : i < 24
  · simp only [hi24, ↓reduceIte]
    by_cases hr1017 : r = 1017
    · subst r; simp only [↓reduceIte, occB3]
      by_cases hi0 : i = 0
      · subst i; simp only [↓reduceIte]
        rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by decide) (by decide)]
        have h0 : tableNK s w 1017 0 = bitWord w.pair.secondOccupied := by simp [tableNK]
        rw [h0]; cases w.pair.secondOccupied <;> simp [bitWord, liftM24]
      · by_cases hi1 : i = 1
        · subst i; simp only [hi0, ↓reduceIte]
          rw [cell_ordered_eq_lift, cell_ordered_eq_lift,
            cellM_buildTraceNK s w (by decide) (by decide),
            cellM_buildTraceNK s w (by decide) (by decide)]
          have h0 : tableNK s w 1017 0 = bitWord w.pair.secondOccupied := by simp [tableNK]
          have h1 : tableNK s w 1017 1 = bitWord (w.path 0).1 := by simp [tableNK]
          rw [h0, h1]
          cases hp0 : (w.path 0).1
          · simp [bitWord, liftM24]
          · rw [hRel.selectedOccupancy hp0]; simp [bitWord, liftM24]
        · simp [hi0, hi1]
    · simp only [hr1017, ↓reduceIte]
      by_cases hmod : r % 16 = 0
      · simp only [hmod, ↓reduceIte]
        have hr_eq : r = 16 * (r / 16) := by omega
        have hinit := buildTraceNK_initial D s w (r / 16) (by omega) i hi24
        rwa [← hr_eq] at hinit
      · simp [hmod]
  · by_cases hi48 : i < 48
    · simp only [hi24, hi48, ↓reduceIte]
      by_cases hmsg : r / 16 < 57 ∧ r % 16 = 12 ∧ chunkNK s (r / 16) ≤ i - 24
      · simp only [hmsg, ↓reduceIte]
        have hr_eq : r = 16 * (r / 16) + 12 := by omega
        have hbc := block_msg_cell s w (r / 16) hmsg.1 (i - 24) (by omega)
        rw [← hr_eq] at hbc
        rw [cell_ordered_eq_lift, hbc,
          buildTraceNK_msg_tail s w (r / 16) hmsg.1 (i - 24) hmsg.2.2 (by omega)]
        exact sub_self _
      · simp only [hmsg, ↓reduceIte]
        by_cases hpath : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
        · simp only [hpath, ↓reduceIte]
          exact buildTraceNK_path_lane D s w r hr hpath (i - 24)
        · simp [hpath]
    · by_cases hi84 : i < 84
      · simp only [hi24, hi48, hi84, ↓reduceIte]
        by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
        · simp only [hamt, ↓reduceIte]
          exact buildTraceNK_amount D s w r hamt (i - 48) (by omega)
        · simp only [hamt, ↓reduceIte]
          by_cases h1014 : r = 1014
          · subst r; simp only [↓reduceIte]
            exact buildTraceNK_conservation D s w hBal (i - 48) (by omega)
          · simp [h1014]
      · by_cases hi94 : i < 94
        · simp only [hi24, hi48, hi84, hi94, ↓reduceIte, ↓reduceDIte]
          exact buildTraceNK_digests D s w hNull hChg hAnc hRec hApp r hr ⟨i - 84, by omega⟩
        · simp only [hi24, hi48, hi84, hi94, ↓reduceIte, ↓reduceDIte, scalar]
          by_cases hi94eq : i = 94
          · simp only [hi94eq, ↓reduceIte]
            by_cases hr44 : r = 44
            · subst r; simp only [↓reduceIte]
              rw [cell_ordered_eq_lift, show (44 : ℕ) = 16 * 2 + 12 by decide,
                block_msg_cell s w 2 (by decide) 7 (by decide), blockInputsNK_2]
              simp [noteMsg2, liftM24]
            · simp [hr44]
          · simp only [hi94eq, ↓reduceIte]
            by_cases h508 : r = 508 ∨ (s.transfer = true ∧ r = 460)
            · simp only [h508, ↓reduceIte]
              rcases h508 with rfl | ⟨ht, rfl⟩
              · rw [cell_ordered_eq_lift, show (508 : ℕ) = 16 * 31 + 12 by decide,
                  block_msg_cell s w 31 (by decide) 7 (by decide), blockInputsNK_31]
                simp [noteMsg2, liftM24]
              · rw [cell_ordered_eq_lift, show (460 : ℕ) = 16 * 28 + 12 by decide,
                  block_msg_cell s w 28 (by decide) 7 (by decide), blockInputsNK_28]
                simp [noteMsg2, ht, liftM24]
            · simp only [h508, ↓reduceIte]
              by_cases h1010 : s.transfer = false ∧ r = 1010
              · obtain ⟨hf, rfl⟩ := h1010
                simp only [hf, and_self, ↓reduceIte]
                rw [cell_ordered_eq_lift, cellM_buildTraceNK s w (by decide) (by decide)]
                have h10 : tableNK s w 1010 10 = (w.outputValue.val : M) := by simp [tableNK]
                rw [h10, hWdrAmt hf]; exact sub_self _
              · simp [h1010]

/-! ## 6. All 139 enabled copy links vanish on `buildTraceNK` -/

private theorem append_edges_match_nk (d : Fin 20) :
    edgeNK ⟨20 + 2 * d.val, by omega⟩ =
      ⟨3, d.val, ⟨16 * (33 + d.val) + 11, 0, 0, 10⟩, ⟨16 * (34 + d.val) + 12, 0, 0, 10⟩⟩ ∧
    edgeNK ⟨21 + 2 * d.val, by omega⟩ =
      ⟨4, d.val, ⟨16 * (33 + d.val) + 11, 1, 0, 10⟩, ⟨16 * (34 + d.val), 0, 10, 10⟩⟩ := by
  fin_cases d <;> exact ⟨rfl, rfl⟩

/-- All 139 enabled copy links vanish on `buildTraceNK s w` for any valid split-key spend. -/
theorem buildTraceNK_copies (D : Geometry M F G) (u : Public) (s : Statement)
    (hVal : validate u = some s) (w : SpendWitnessNK)
    (hSpend : SpendNK (publicPaymentOfValidated u s hVal) w) :
    ∀ l : Link, differenceNK s (ordered D (buildTraceNK s w)) l = 0 := by
  obtain ⟨hRel, hChgSalt, hRecSalt⟩ := hSpend
  have hChg : s.change = modelPoseidon24Ops.noteCommitment w.changeOwner w.changeValue.val s.asset w.changeSalt :=
    hRel.changeCmEq
  have hRec : s.transfer = true →
      s.recipient = modelPoseidon24Ops.noteCommitment w.recipientOwner w.outputValue.val s.asset w.recipientSalt := by
    intro ht
    have hr := hRel.recipientCmEq (by simp [publicPaymentOfValidated, ht])
    simp only [publicPaymentOfValidated, recipientCommitmentNK, ht, ↓reduceIte] at hr
    exact Option.some.inj hr
  have hRecSaltT : s.transfer = true → w.recipientSalt = d1NK true w.nk w.salt := fun ht =>
    hRecSalt (by simp [publicPaymentOfValidated, ht])
  intro _
  unfold differenceNK
  rw [ite_eq_left]
  intro i hon
  have hEqOfCell :
      (edgeNK i).src.width = (edgeNK i).dst.width →
      (∀ k < (edgeNK i).src.width,
        cellM (buildTraceNK s w) (edgeNK i).src.r ((edgeNK i).src.start + k) =
        cellM (buildTraceNK s w) (edgeNK i).dst.r ((edgeNK i).dst.start + k)) →
      patternNK (ordered D (buildTraceNK s w)) i (edgeNK i).src =
      patternNK (ordered D (buildTraceNK s w)) i (edgeNK i).dst := by
    intro hw hcells
    unfold patternNK
    rw [hw]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [cell_ordered_eq_lift, cell_ordered_eq_lift, hcells k (hw ▸ hk)]
  by_cases h20 : i.val < 20
  · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
        i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
        i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h
    · have hi : i = ⟨0, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 24 at hk
      change cellM _ (16 * 1 + 11) (0 + k) = cellM _ (16 * 2) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 1 (by decide) k hk, block_init_cell s w 2 (by decide) k hk]; rfl
    · have hi : i = ⟨1, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 24 at hk
      change cellM _ (16 * 25 + 11) (0 + k) = cellM _ (16 * 26) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 25 (by decide) k hk, block_init_cell s w 26 (by decide) k hk]; rfl
    · have hi : i = ⟨2, by decide⟩ := Fin.ext h; subst hi
      have ht : s.transfer = true := hon
      apply hEqOfCell rfl; intro k hk; change k < 24 at hk
      change cellM _ (16 * 27 + 11) (0 + k) = cellM _ (16 * 28) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 27 (by decide) k hk, block_init_cell s w 28 (by decide) k hk,
        blockInputsNK_27, blockInputsNK_28]
      simp [ht]; rfl
    · have hi : i = ⟨3, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 24 at hk
      change cellM _ (16 * 30 + 11) (0 + k) = cellM _ (16 * 31) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 30 (by decide) k hk, block_init_cell s w 31 (by decide) k hk]; rfl
    · have hi : i = ⟨4, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 10 at hk
      change cellM _ (16 * 0 + 11) (0 + k) = cellM _ (16 * 1 + 12) (0 + k)
      rw [show 0 + k = k from Nat.zero_add k, block_out_cell s w 0 (by decide) k (by omega),
        block_msg_cell s w 1 (by decide) k (by omega), blockInputsNK_0, blockInputsNK_1]
      simp only [noteMsg1, hk, ↓reduceDIte, SpendWitnessNK.owner,
        splitOwner_eq_absorbed, SpendWitnessNK.ak]; rfl
    · have hi : i = ⟨5, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 10 at hk
      change cellM _ (16 * 0 + 12) (0 + k) = cellM _ (16 * 25 + 12) (0 + k)
      rw [show 0 + k = k from Nat.zero_add k, block_msg_cell s w 0 (by decide) k (by omega),
        block_msg_cell s w 25 (by decide) k (by omega), blockInputsNK_0, blockInputsNK_25]
      simp [absorb10, first, joinInput, hk, show k < 14 by omega]
    · have hi : i = ⟨6, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 4 at hk
      change cellM _ (16 * 1 + 12) (10 + k) = cellM _ (16 * 25 + 12) (10 + k)
      rw [block_msg_cell s w 1 (by decide) (10 + k) (by omega),
        block_msg_cell s w 25 (by decide) (10 + k) (by omega), blockInputsNK_1, blockInputsNK_25]
      simp [noteMsg1, first, joinInput, show ¬(10 + k < 10) by omega,
        show 10 + k < 14 by omega]
    · have hi : i = ⟨7, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk; change k < 6 at hk
      change cellM _ (16 * 2 + 12) (0 + k) = cellM _ (16 * 26 + 12) (0 + k)
      rw [show 0 + k = k from Nat.zero_add k, block_msg_cell s w 2 (by decide) k (by omega),
        block_msg_cell s w 26 (by decide) k (by omega), blockInputsNK_2, blockInputsNK_26]
      simp [noteMsg2, second, joinInput, hk, show 14 + k - 10 = k + 4 by omega,
        show ¬(14 + k < 10) by omega]
    · have hi : i = ⟨8, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ (16 * 2 + 12) 6 = cellM _ 1008 10
      rw [block_msg_cell s w 2 (by decide) 6 (by decide), blockInputsNK_2, cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK, noteMsg2]; rfl
    · have hi : i = ⟨9, by decide⟩ := Fin.ext h; subst hi
      have ht : s.transfer = true := hon
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ (16 * 28 + 12) 6 = cellM _ 1010 10
      rw [block_msg_cell s w 28 (by decide) 6 (by decide), blockInputsNK_28, cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK, noteMsg2, ht]; rfl
    · have hi : i = ⟨10, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ (16 * 31 + 12) 6 = cellM _ 1012 10
      rw [block_msg_cell s w 31 (by decide) 6 (by decide), blockInputsNK_31, cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK, noteMsg2]; rfl
    · have hi : i = ⟨11, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ 1008 10 = cellM _ 1014 0
      rw [cellM_buildTraceNK s w (by decide) (by decide), cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK]; rfl
    · have hi : i = ⟨12, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ 1010 10 = cellM _ 1014 1
      rw [cellM_buildTraceNK s w (by decide) (by decide), cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK]; rfl
    · have hi : i = ⟨13, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ 1012 10 = cellM _ 1015 1
      rw [cellM_buildTraceNK s w (by decide) (by decide), cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK]; rfl
    · have hi : i = ⟨14, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ 1014 2 = cellM _ 1015 0
      rw [cellM_buildTraceNK s w (by decide) (by decide), cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK]; rfl
    · have hi : i = ⟨15, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ (16 * 4) 22 = cellM _ 1017 0
      rw [block_init_cell s w 4 (by decide) 22 (by decide),
        blockInputsNK_pathLow s w 4 (by decide) (by decide),
        cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK, nodeInitState, suffixB3]; rfl
    · have hi : i = ⟨16, by decide⟩ := Fin.ext h; subst hi
      apply hEqOfCell rfl; intro k hk
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      change cellM _ 913 0 = cellM _ 1017 1
      rw [cellM_buildTraceNK s w (by decide) (by decide), cellM_buildTraceNK s w (by decide) (by decide)]
      simp [tableNK]; rfl
    · have hi : i = ⟨17, by decide⟩ := Fin.ext h; subst hi
      have ht : s.transfer = true := hon
      apply hEqOfCell rfl; intro k hk; change k < 10 at hk
      change cellM _ (16 * 28 + 11) (0 + k) = cellM _ (16 * 33 + 12) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 28 (by decide) k (by omega),
        block_msg_cell s w 33 (by decide) k (by omega), blockInputsNK_28, blockInputsNK_33]
      simp only [ht, ↓reduceIte, absorb10, hk, ↓reduceDIte]
      exact (congrFun (notePair_out w.recipientOwner w.recipientSalt w.outputValue.val s.asset) ⟨k, hk⟩).trans
        (congrFun (hRec ht).symm ⟨k, hk⟩)
    · have hi : i = ⟨18, by decide⟩ := Fin.ext h; subst hi
      have hf : s.transfer = false := by change (!s.transfer) = true at hon; simpa using hon
      apply hEqOfCell rfl; intro k hk; change k < 10 at hk
      change cellM _ (16 * 31 + 11) (0 + k) = cellM _ (16 * 33 + 12) (0 + k)
      rw [Nat.zero_add, block_out_cell s w 31 (by decide) k (by omega),
        block_msg_cell s w 33 (by decide) k (by omega), blockInputsNK_31, blockInputsNK_33]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, absorb10, hk, ↓reduceDIte]
      exact (congrFun (notePair_out w.changeOwner w.changeSalt w.changeValue.val s.asset) ⟨k, hk⟩).trans
        (congrFun hChg.symm ⟨k, hk⟩)
    · have hi : i = ⟨19, by decide⟩ := Fin.ext h; subst hi
      have ht : s.transfer = true := hon
      apply hEqOfCell rfl; intro k hk; change k < 10 at hk
      change cellM _ (16 * 31 + 11) (0 + k) = cellM _ (16 * 33) (10 + k)
      rw [Nat.zero_add, block_out_cell s w 31 (by decide) k (by omega),
        block_init_cell s w 33 (by decide) (10 + k) (by omega), blockInputsNK_31, blockInputsNK_33]
      simp only [ht, ↓reduceIte, nodeInitState,
        show 10 ≤ 10 + k ∧ 10 + k < 20 by omega, show 10 + k - 10 = k by omega, ↓reduceDIte]
      exact (congrFun (notePair_out w.changeOwner w.changeSalt w.changeValue.val s.asset) ⟨k, hk⟩).trans
        (congrFun hChg.symm ⟨k, hk⟩)
  · by_cases h60 : i.val < 60
    · set lvl := (i.val - 20) / 2 with hlvl_def
      have hlvl : lvl < 20 := by omega
      have hPrevOut : rowDigest (buildTraceNK s w) (16 * (33 + lvl) + 11) 0 = appendFold s lvl := by
        cases hlvl0 : lvl with
        | zero => exact block33_out s w
        | succ d =>
          have := appendBlock_out s w d (by omega)
          rwa [show 34 + d = 33 + (d + 1) by omega] at this
      by_cases hpar : (i.val - 20) % 2 = 0
      · have hi : i = ⟨20 + 2 * lvl, by omega⟩ := Fin.ext (by change i.val = 20 + 2 * lvl; omega)
        have he : edgeNK i = ⟨3, lvl, ⟨16 * (33 + lvl) + 11, 0, 0, 10⟩, ⟨16 * (34 + lvl) + 12, 0, 0, 10⟩⟩ :=
          hi ▸ (append_edges_match_nk ⟨lvl, hlvl⟩).1
        have hbit : s.appendIndex.testBit lvl = false := by
          unfold enabledNK at hon; rw [he] at hon; simpa using hon
        apply hEqOfCell (by rw [he])
        intro k hk; rw [he] at hk ⊢; dsimp only at hk ⊢
        rw [Nat.zero_add, block_msg_cell s w (34 + lvl) (by omega) k (by omega),
          blockInputsNK_append s w (34 + lvl) (by omega) (by omega)]
        have hsrc : cellM (buildTraceNK s w) (16 * (33 + lvl) + 11) k = appendFold s lvl ⟨k, hk⟩ := by
          simpa only [rowDigest, Nat.zero_add] using congrFun hPrevOut ⟨k, hk⟩
        rw [hsrc]
        simp [show 34 + lvl - 34 = lvl by omega, hbit, absorb10, hk]
      · have hi : i = ⟨21 + 2 * lvl, by omega⟩ := Fin.ext (by change i.val = 21 + 2 * lvl; omega)
        have he : edgeNK i = ⟨4, lvl, ⟨16 * (33 + lvl) + 11, 1, 0, 10⟩, ⟨16 * (34 + lvl), 0, 10, 10⟩⟩ :=
          hi ▸ (append_edges_match_nk ⟨lvl, hlvl⟩).2
        have hbit : s.appendIndex.testBit lvl = true := by
          unfold enabledNK at hon; rw [he] at hon; simpa using hon
        apply hEqOfCell (by rw [he])
        intro k hk; rw [he] at hk ⊢; dsimp only at hk ⊢
        rw [Nat.zero_add, block_init_cell s w (34 + lvl) (by omega) (10 + k) (by omega),
          blockInputsNK_append s w (34 + lvl) (by omega) (by omega)]
        have hsrc : cellM (buildTraceNK s w) (16 * (33 + lvl) + 11) k = appendFold s lvl ⟨k, hk⟩ := by
          simpa only [rowDigest, Nat.zero_add] using congrFun hPrevOut ⟨k, hk⟩
        rw [hsrc]
        simp [show 34 + lvl - 34 = lvl by omega, hbit, nodeInitState,
          show 10 ≤ 10 + k ∧ 10 + k < 20 by omega, show 10 + k - 10 = k by omega]
    · by_cases h132 : i.val < 132
      · set l := (i.val - 60) / 3 with hl_def
        have hl : l < 24 := by omega
        obtain ⟨heCur, heL, heR⟩ := path_edges_match_nk ⟨l, hl⟩
        have hb_path : 57 ≤ (913 + 4 * l) / 16 ∧ (913 + 4 * l) / 16 < 63 := by omega
        have hb_path2 : 57 ≤ (914 + 4 * l) / 16 ∧ (914 + 4 * l) / 16 < 63 := by omega
        have hidx1 : ((913 + 4 * l) / 16 - 57) * 4 + ((913 + 4 * l) % 16) / 4 = l := by omega
        have hidx2 : ((914 + 4 * l) / 16 - 57) * 4 + ((914 + 4 * l) % 16) / 4 = l := by omega
        by_cases hm0 : (i.val - 60) % 3 = 0
        · have hi : i = ⟨60 + 3 * l, by omega⟩ := Fin.ext (by change i.val = 60 + 3 * l; omega)
          have he : edgeNK i = _ := hi ▸ heCur
          apply hEqOfCell (by rw [he])
          intro k hk; rw [he] at hk ⊢; dsimp only at hk ⊢
          have hdst : cellM (buildTraceNK s w) (913 + 4 * l) (1 + k) = curDigest s w l ⟨k, hk⟩ := by
            rw [cellM_buildTraceNK s w (by omega) (by omega)]
            simp [tableNK, show ¬((913 + 4 * l) / 16 < 57) by omega, hb_path.1, hb_path.2,
              show (913 + 4 * l) % 16 % 4 = 1 by omega, hidx1,
              show 1 ≤ 1 + k ∧ 1 + k < 11 by omega]
          rw [Nat.zero_add, hdst]
          by_cases hl0 : l = 0
          · simp only [hl0, ↓reduceIte]
            change cellM _ (16 * 2 + 11) k = _
            rw [block_out_cell s w 2 (by decide) k (by omega), blockInputsNK_2]
            exact congrFun (notePair_out w.owner w.salt w.inputValue.val s.asset) ⟨k, hk⟩
          · simp only [hl0, ↓reduceIte]
            have ho := pathBlock_out s w (l - 1) (by omega)
            rw [show l - 1 + 1 = l by omega] at ho
            simpa only [rowDigest, Nat.zero_add] using congrFun ho ⟨k, hk⟩
        · by_cases hm1 : (i.val - 60) % 3 = 1
          · have hi : i = ⟨61 + 3 * l, by omega⟩ := Fin.ext (by change i.val = 61 + 3 * l; omega)
            have he : edgeNK i = _ := hi ▸ heL
            apply hEqOfCell (by rw [he])
            intro k hk; rw [he] at hk ⊢; dsimp only at hk ⊢
            rw [Nat.zero_add, cellM_buildTraceNK s w (by omega) (by omega),
              block_msg_cell s w (pathBlock l) (by unfold pathBlock; split_ifs <;> omega) k (by omega)]
            have hsrc : tableNK s w (914 + 4 * l) k = (pathChildren s w l).1 ⟨k, hk⟩ := by
              simp [tableNK, show ¬((914 + 4 * l) / 16 < 57) by omega, hb_path2,
                show (914 + 4 * l) % 16 % 4 = 2 by omega, hidx2, hk]; rfl
            rw [hsrc]
            unfold pathBlock
            by_cases hl21 : l < 21
            · simp only [hl21, ↓reduceIte]
              rw [blockInputsNK_pathLow s w (4 + l) (by omega) (by omega)]
              simp [show 4 + l - 4 = l by omega, absorb10, hk]
            · simp only [hl21, ↓reduceIte]
              rw [blockInputsNK_pathHigh s w (33 + l) (by omega) (by omega)]
              simp [show 33 + l - 33 = l by omega, absorb10, hk]
          · have hi : i = ⟨62 + 3 * l, by omega⟩ := Fin.ext (by change i.val = 62 + 3 * l; omega)
            have he : edgeNK i = _ := hi ▸ heR
            apply hEqOfCell (by rw [he])
            intro k hk; rw [he] at hk ⊢; dsimp only at hk ⊢
            rw [cellM_buildTraceNK s w (by omega) (by omega),
              block_init_cell s w (pathBlock l) (by unfold pathBlock; split_ifs <;> omega) (10 + k) (by omega)]
            have hsrc : tableNK s w (914 + 4 * l) (10 + k) = (pathChildren s w l).2 ⟨k, hk⟩ := by
              simp [tableNK, show ¬((914 + 4 * l) / 16 < 57) by omega, hb_path2,
                show (914 + 4 * l) % 16 % 4 = 2 by omega, hidx2,
                show ¬(10 + k < 10) by omega, show 10 + k < 20 by omega]; rfl
            rw [hsrc]
            unfold pathBlock
            by_cases hl21 : l < 21
            · simp only [hl21, ↓reduceIte]
              rw [blockInputsNK_pathLow s w (4 + l) (by omega) (by omega)]
              simp [show 4 + l - 4 = l by omega, nodeInitState, show 10 ≤ 10 + k ∧ 10 + k < 20 by omega]
            · simp only [hl21, ↓reduceIte]
              rw [blockInputsNK_pathHigh s w (33 + l) (by omega) (by omega)]
              simp [show 33 + l - 33 = l by omega, nodeInitState, show 10 ≤ 10 + k ∧ 10 + k < 20 by omega]
      · have hcases : i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨
            i.val = 136 ∨ i.val = 137 ∨ i.val = 138 := by omega
        rcases hcases with h | h | h | h | h | h | h
        · have hi : i = ⟨132, by decide⟩ := Fin.ext h; subst hi
          apply hEqOfCell rfl; intro k hk; change k < 24 at hk
          change cellM _ (16 * 26 + 11) (0 + k) = cellM _ (16 * 29) (0 + k)
          rw [Nat.zero_add, block_out_cell s w 26 (by decide) k hk, block_init_cell s w 29 (by decide) k hk]; rfl
        · have hi : i = ⟨133, by decide⟩ := Fin.ext h; subst hi
          have ht : s.transfer = true := hon
          apply hEqOfCell rfl; intro k hk; change k < 24 at hk
          change cellM _ (16 * 26 + 11) (0 + k) = cellM _ (16 * 32) (0 + k)
          rw [Nat.zero_add, block_out_cell s w 26 (by decide) k hk, block_init_cell s w 32 (by decide) k hk,
            blockInputsNK_26, blockInputsNK_32]
          simp [ht]; rfl
        · have hi : i = ⟨134, by decide⟩ := Fin.ext h; subst hi
          apply hEqOfCell rfl; intro k hk; change k < 4 at hk
          change cellM _ (16 * 29 + 11) (10 + k) = cellM _ (16 * 30 + 12) (10 + k)
          rw [block_out_cell s w 29 (by decide) (10 + k) (by omega),
            block_msg_cell s w 30 (by decide) (10 + k) (by omega), blockInputsNK_29, blockInputsNK_30]
          simp only [noteMsg1, show ¬(10 + k < 10) by omega, show 10 + k < 14 by omega,
            show 10 + k - 10 = k by omega, ↓reduceDIte, hChgSalt]
          change _ = d1NK false w.nk w.salt ⟨k, by omega⟩
          simp [d1NK, FG.d1, FG.squeeze, FG.packed, hk]; rfl
        · have hi : i = ⟨135, by decide⟩ := Fin.ext h; subst hi
          apply hEqOfCell rfl; intro k hk; change k < 6 at hk
          change cellM _ (16 * 29 + 11) (0 + k) = cellM _ (16 * 31 + 12) (0 + k)
          rw [Nat.zero_add, block_out_cell s w 29 (by decide) k (by omega),
            block_msg_cell s w 31 (by decide) k (by omega), blockInputsNK_29, blockInputsNK_31]
          simp only [noteMsg2, hk, ↓reduceDIte, hChgSalt]
          change _ = d1NK false w.nk w.salt ⟨k + 4, by omega⟩
          simp [d1NK, FG.d1, FG.squeeze, FG.packed, show ¬(k + 4 < 4) by omega]; rfl
        · have hi : i = ⟨136, by decide⟩ := Fin.ext h; subst hi
          have ht : s.transfer = true := hon
          apply hEqOfCell rfl; intro k hk; change k < 4 at hk
          change cellM _ (16 * 32 + 11) (10 + k) = cellM _ (16 * 27 + 12) (10 + k)
          rw [block_out_cell s w 32 (by decide) (10 + k) (by omega),
            block_msg_cell s w 27 (by decide) (10 + k) (by omega), blockInputsNK_32, blockInputsNK_27]
          simp only [noteMsg1, ht, show ¬(10 + k < 10) by omega, show 10 + k < 14 by omega,
            show 10 + k - 10 = k by omega, ↓reduceIte, ↓reduceDIte, hRecSaltT ht]
          change _ = d1NK true w.nk w.salt ⟨k, by omega⟩
          simp [d1NK, FG.d1, FG.squeeze, FG.packed, hk]; rfl
        · have hi : i = ⟨137, by decide⟩ := Fin.ext h; subst hi
          have ht : s.transfer = true := hon
          apply hEqOfCell rfl; intro k hk; change k < 6 at hk
          change cellM _ (16 * 32 + 11) (0 + k) = cellM _ (16 * 28 + 12) (0 + k)
          rw [Nat.zero_add, block_out_cell s w 32 (by decide) k (by omega),
            block_msg_cell s w 28 (by decide) k (by omega), blockInputsNK_32, blockInputsNK_28]
          simp only [noteMsg2, ht, hk, ↓reduceIte, ↓reduceDIte, hRecSaltT ht]
          change _ = d1NK true w.nk w.salt ⟨k + 4, by omega⟩
          simp [d1NK, FG.d1, FG.squeeze, FG.packed, show ¬(k + 4 < 4) by omega]; rfl
        · have hi : i = ⟨138, by decide⟩ := Fin.ext h; subst hi
          apply hEqOfCell rfl; intro k hk; change k < 10 at hk
          change cellM _ (16 * 3 + 11) (0 + k) = cellM _ (16 * 0) (10 + k)
          rw [show 0 + k = k from Nat.zero_add k, block_out_cell s w 3 (by decide) k (by omega),
            block_init_cell s w 0 (by decide) (10 + k) (by omega), blockInputsNK_3, blockInputsNK_0]
          dsimp only
          rw [dite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega)]
          simp only [show 10 + k - 10 = k by omega, SpendWitnessNK.ak, authDigest]; rfl

/-- **Completeness of the split-key payment AIR (`V2-PIN-8`)**: every valid split-key spend
witness `w` (with separate `sk` and `nk`) for a validated public statement `s` whose append
path is consistent produces a valid trace `buildTraceNK s w` satisfying `Valid (baseNK s D)`. -/
theorem airOfSpendNK (D : Geometry M F G) (u : Public) (s : Statement)
    (hVal : validate u = some s) (w : SpendWitnessNK)
    (hSpend : SpendNK (publicPaymentOfValidated u s hVal) w)
    (hApp : AppendPathOK s) :
    Valid (baseNK s D) (buildTraceNK s w) := by
  refine ⟨?_, buildTraceNK_copies D u s hVal w hSpend⟩
  intro i j
  unfold baseNK lanesNK
  dsimp only
  by_cases hj7 : j.val < 7
  · simp only [hj7, ↓reduceIte]
    exact buildTraceNK_poseidon D s w i ⟨j.val, hj7⟩
  · simp only [hj7, ↓reduceIte]
    unfold pack
    apply Finset.sum_eq_zero
    intro t _
    rw [mul_eq_zero]
    right
    exact buildTraceNK_payment D u s hVal w hSpend hApp (number i).val (number i).isLt
      (4 * (j.val - 7) + t.val) (by omega)

/-- Equivalence corollary: `AirNK s D (buildTraceNK s w)` holds for every valid split-key spend. -/
theorem airNKOfSpendNK (D : Geometry M F G) (u : Public) (s : Statement)
    (hVal : validate u = some s) (w : SpendWitnessNK)
    (hSpend : SpendNK (publicPaymentOfValidated u s hVal) w)
    (hApp : AppendPathOK s) :
    AirNK s D (buildTraceNK s w) :=
  (exactAirNK s D _).mpr (airOfSpendNK D u s hVal w hSpend hApp)

/-! ## 7. Non-vacuous split-key withdrawal witness and AIR trace for every `(sk, nk)` pair -/

def exampleSalt : Digest24 := v2FaerieSaltSpec.depositSalt 0 0

def exampleOwner (sk nk : Digest24) : Digest24 := splitOwner (authDigest sk) nk

def exampleInputCm (sk nk : Digest24) : Digest24 :=
  modelPoseidon24Ops.noteCommitment (exampleOwner sk nk) 10 77 exampleSalt

def exampleChangeCm (sk nk : Digest24) : Digest24 :=
  modelPoseidon24Ops.noteCommitment (exampleOwner sk nk) 0 77 (d1NK false nk exampleSalt)

def examplePath (i : Fin 24) : Bool × Digest24 :=
  (false, emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 (i.val - 1))

def exampleWitNK (sk nk : Digest24) : SpendWitnessNK where
  sk := sk
  nk := nk
  salt := exampleSalt
  inputValue := ⟨10, by decide⟩
  outputValue := ⟨10, by decide⟩
  changeValue := ⟨0, by decide⟩
  recipientOwner := zeroDigest24
  recipientSalt := zeroDigest24
  changeOwner := exampleOwner sk nk
  changeSalt := d1NK false nk exampleSalt
  pair := ⟨exampleInputCm sk nk, zeroDigest24, false⟩
  path := examplePath

def exampleLeafNK (sk nk : Digest24) : Payment.Digest :=
  pairHash false (exampleChangeCm sk nk) zeroDigest24

def examplePayNK (sk nk : Digest24) : Payment.Public where
  transfer := false
  asset := 77
  fee := 0
  amount := 10
  anchor := B3.fold false (exampleInputCm sk nk) 24 examplePath
  nullifier := nullifierNK nk exampleSalt
  recipient := zeroDigest24
  change := exampleChangeCm sk nk
  nextRoot := merklePathFold modelPoseidon24Ops.nodeCompress (exampleLeafNK sk nk) 20
    (fun i => (false, Payment.emptyAt i.val))
  appendIndex := 0
  frontier := Payment.emptyAt
  after i := if i = 0 then exampleLeafNK sk nk else Payment.emptyAt i
  pool := fun _ => 65
  domain := fun _ => 85
  payout := 0
  destination := fun _ => 136
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

theorem exampleValidNK (sk nk : Digest24) : Payment.validPublic (examplePayNK sk nk) := by
  have nz (a : Fin 256) (ha : a ≠ 0) : (fun _ : Fin 32 => a) ≠ 0 :=
    fun e => ha (congrFun e 0)
  refine ⟨⟨nz 65 (by decide), nz 85 (by decide), ?_, iff_of_true rfl rfl,
    fun _ => ⟨?_, ?_, nz 136 (by decide)⟩⟩, ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩,
    ⟨?_, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩⟩
  · change (0 : M).val < 2 ^ 30; decide
  · change 0 < (10 : M).val; decide
  · change (10 : M).val < 2 ^ 30; decide
  · exact Nat.zero_lt_succ _
  · intro j _ hj
    have hz : Payment.carry (examplePayNK sk nk).toStatement = 0 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0
      decide
    rw [hz] at hj
    change (if j = 0 then exampleLeafNK sk nk else Payment.emptyAt j) =
      if _ then Payment.emptyAt j else Payment.emptyAt j
    rw [ite_self]; exact ite_eq_right hj
  · exact Nat.zero_le _
  · change 1 ≤ 2 ^ 20; decide
  · exact fun h => (Nat.one_ne_zero h).elim
  · intro j _ hj
    have ne : j ≠ 0 := by
      intro eq; subst j
      change Nat.testBit 1 0 = false at hj; revert hj; decide
    exact ite_eq_right ne

theorem exampleSpendNK (sk nk : Digest24) :
    let u := examplePayNK sk nk
    let hVal := (Payment.validated u u.toStatement).mpr ⟨exampleValidNK sk nk, rfl⟩
    SpendNK (publicPaymentOfValidated u u.toStatement hVal) (exampleWitNK sk nk) := by
  refine ⟨⟨rfl, ?_, ?_, ?_, fun h => by contradiction, fun h => by contradiction, rfl, rfl⟩,
    rfl, fun h => by contradiction⟩
  · change 10 = 10 + 0 + (0 : M).val; decide
  · change exampleChangeCm sk nk =
      modelPoseidon24Ops.noteCommitment (exampleOwner sk nk) ((0 : ℕ) : M) 77 (d1NK false nk exampleSalt)
    rw [Nat.cast_zero]; rfl
  · intro _; change (10 : M).val = 10; decide

theorem exampleAppendOK (sk nk : Digest24) :
    AppendPathOK (examplePayNK sk nk).toStatement := by
  have hEmpty : ∀ d, emptyRootDigest d = Payment.emptyAt d := fun d => rfl
  have hFold : ∀ d, appendFold (examplePayNK sk nk).toStatement d =
      merklePathFold modelPoseidon24Ops.nodeCompress (exampleLeafNK sk nk) d
        (fun i => (false, Payment.emptyAt i.val)) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hstep : appendFold (examplePayNK sk nk).toStatement (d + 1) =
          modelPoseidon24Ops.nodeCompress (appendFold (examplePayNK sk nk).toStatement d)
            (Payment.emptyAt d) := by
        conv_lhs => unfold appendFold
        simp [examplePayNK, Nat.zero_testBit, hEmpty]
      rw [hstep, ih]; rfl
  constructor
  · exact hFold 20
  · intro _
    have hz : carry (examplePayNK sk nk).toStatement = 0 := by
      change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0
      decide
    rw [hz]; rfl

theorem exampleAirNK (D : Geometry M F G) (sk nk : Digest24) :
    Valid (baseNK (examplePayNK sk nk).toStatement D)
      (buildTraceNK (examplePayNK sk nk).toStatement (exampleWitNK sk nk)) :=
  airOfSpendNK D (examplePayNK sk nk) (examplePayNK sk nk).toStatement
    ((Payment.validated _ _).mpr ⟨exampleValidNK sk nk, rfl⟩)
    (exampleWitNK sk nk) (exampleSpendNK sk nk) (exampleAppendOK sk nk)

theorem buildTraceNK_witness_projections (s : Statement) (w : SpendWitnessNK) :
    rowDigest (buildTraceNK s w) 60 0 = w.sk ∧
    rowDigest (buildTraceNK s w) 59 0 = w.ak ∧
    rowDigest (buildTraceNK s w) 0 10 = w.ak ∧
    rowDigest (buildTraceNK s w) 12 0 = w.nk ∧
    rowDigest (buildTraceNK s w) 11 0 = w.owner ∧
    noteSalt (buildTraceNK s w) 28 = w.salt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext k
    unfold rowDigest; rw [Nat.zero_add, block_msg_cell s w 3 (by decide) k.val (by omega)]
    simp [blockInputsNK, absorb10, k.isLt]
  · funext k
    unfold rowDigest SpendWitnessNK.ak authDigest
    rw [Nat.zero_add, block_out_cell s w 3 (by decide) k.val (by omega)]
    rfl
  · funext k
    unfold rowDigest
    rw [block_init_cell s w 0 (by decide) (10 + k.val) (by omega)]
    simp [blockInputsNK, show 10 ≤ 10 + k.val ∧ 10 + k.val < 20 by omega,
      show 10 + k.val - 10 = k.val by omega]
  · funext k
    unfold rowDigest; rw [Nat.zero_add, block_msg_cell s w 0 (by decide) k.val (by omega)]
    simp [blockInputsNK, absorb10, k.isLt]
  · funext k
    unfold rowDigest SpendWitnessNK.owner
    rw [Nat.zero_add, block_out_cell s w 0 (by decide) k.val (by omega), splitOwner_eq_absorbed]
    rfl
  · funext k
    unfold noteSalt
    by_cases h4 : k.val < 4
    · simp only [h4, ↓reduceIte, block_msg_cell s w 1 (by decide) (10 + k.val) (by omega)]
      simp [blockInputsNK, noteMsg1, show ¬(10 + k.val < 10) by omega,
        show 10 + k.val < 14 by omega, show 10 + k.val - 10 = k.val by omega]
    · simp only [h4, ↓reduceIte, block_msg_cell s w 2 (by decide) (k.val - 4) (by omega)]
      simp [blockInputsNK, noteMsg2, show k.val - 4 < 6 by omega,
        show k.val - 4 + 4 = k.val by omega]

#print axioms buildTraceNK_poseidon
#print axioms buildTraceNK_payment
#print axioms buildTraceNK_copies
#print axioms airOfSpendNK
#print axioms airNKOfSpendNK
#print axioms exampleSpendNK
#print axioms exampleAirNK
#print axioms buildTraceNK_witness_projections
end V2Model.NK
