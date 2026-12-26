import Cost.Monad
import P7.Unpack

/-!
# Computable metered V2 payment-relation checker (`checkWitnessM`)

Replaces the uncounted `d.check` (`checks ≤ 1`) of `P6/Run.lean` with a fully
computable, cost-instrumented `M`-arithmetic verifier for `Payment.relation s D`:
1. `poseidonRowCheckM`: meters every `M` addition, multiplication, memory read,
   and equality comparison across all `57` width-24 Poseidon2 blocks (`627`
   active transition rows: external layers, full rounds, quad partial rounds,
   and double partial rounds).
2. `paymentRowCheckM`: meters all payment-lane checks across the `1,024` rows
   (initialisation, chunk padding, occupancy, Merkle path selection, 30-bit
   binary value decomposition, conservation, public digests, and scalar checks).
3. `checkLinksM`: meters all `133` copy-link equality checks directly over `M`.
4. `checkWitnessM_iff_valid`: proves `(checkWitnessM s a).val = true ↔ Valid (Payment.relation s D) a`.
5. `checkWitnessM_cost_le`: proves a closed-form upper bound on `OpCost` derived
   from the circuit dimensions (`1024` rows, `57` Poseidon blocks, `24` lanes,
   `133` copy links).
-/

namespace V2.Cost

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Cost.CostM Polynomial
open scoped V2.Sound.Concrete

private theorem list_all_ofFn {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).all id = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.all_cons, Bool.and_eq_true, id_eq, ih, Fin.forall_fin_succ]

private theorem foldListM_mAdd_ofFn {n : ℕ} (init : M) (f : Fin n → M) :
    (foldListM mAdd init (List.ofFn f)).val = init + ∑ i : Fin n, f i := by
  induction n generalizing init with
  | zero => simp [foldListM]
  | succ n ih =>
    rw [List.ofFn_succ, foldListM, bind_val, ih, Fin.sum_univ_succ]
    simp only [mAdd, add_assoc]

/-- Computable Boolean predicates matching `Payment.node`, `fixed`, `note`, `chunk`, `carry`. -/
def isNodeB (b : ℕ) : Bool := (4 ≤ b && b < 25) || (33 ≤ b && b < 57)

def isFixedB (s : Statement) (b : ℕ) : Bool :=
  b == 3 || b == 29 || b == 32 || (s.transfer == false && (b == 27 || b == 28))

def isNoteB (s : Statement) (b : ℕ) : Bool :=
  b == 1 || b == 30 || (s.transfer == true && b == 27)

def chunkB (s : Statement) (b : ℕ) : ℕ :=
  if isFixedB s b then 0 else if b == 26 then 6 else if b == 2 || b == 31 || b == 28 then 8
  else if b == 0 || isNodeB b then 10 else 14

def carryB (s : Statement) : ℕ :=
  ((List.range 20).find? fun j => !(s.appendIndex.testBit j)).getD 20

private theorem isNodeB_iff (b : ℕ) : isNodeB b = true ↔ Payment.node b := by
  simp [isNodeB, Payment.node]

private theorem isFixedB_iff (s : Statement) (b : ℕ) : isFixedB s b = true ↔ Payment.fixed s b := by
  simp only [isFixedB, Payment.fixed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto

private theorem isNoteB_iff (s : Statement) (b : ℕ) : isNoteB s b = true ↔ Payment.note s b := by
  simp only [isNoteB, Payment.note, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; tauto

private theorem chunkB_eq (s : Statement) (b : ℕ) : chunkB s b = Payment.chunk s b := by
  unfold chunkB Payment.chunk
  by_cases h1 : isFixedB s b = true
  · have h1' := (isFixedB_iff s b).mp h1; simp only [h1, h1', ↓reduceIte]
  · have h1' : ¬ Payment.fixed s b := fun h => h1 ((isFixedB_iff s b).mpr h)
    have hf : isFixedB s b = false := Bool.eq_false_iff.mpr h1
    simp only [hf, h1', Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.or_eq_true, isNodeB_iff]
    by_cases h2 : b = 26
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : b = 2 ∨ b = 31 ∨ b = 28
      · have h3' : (b = 2 ∨ b = 31) ∨ b = 28 := by tauto
        simp only [h3, h3', ↓reduceIte]
      · have h3' : ¬((b = 2 ∨ b = 31) ∨ b = 28) := by tauto
        simp only [h3, h3', ↓reduceIte]
        by_cases h4 : b = 0 ∨ Payment.node b
        · have h4b : (b == 0 || isNodeB b) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, isNodeB_iff]; exact h4
          simp only [h4, h4b, ↓reduceIte]
        · have h4b : (b == 0 || isNodeB b) = false := by
            apply Bool.eq_false_iff.mpr; intro h
            simp only [Bool.or_eq_true, beq_iff_eq, isNodeB_iff] at h; exact h4 h
          simp only [h4, h4b, Bool.false_eq_true, ↓reduceIte]

private theorem carryB_eq (s : Statement) : carryB s = Payment.carry s := rfl

/-- Base-field cell lookup matching `Payment.cell (ordered D a) r c`. -/
def cellM (a : Witness M) (r c : ℕ) : M :=
  a ⟨c % 27, Nat.mod_lt _ (by decide)⟩ (number.symm ⟨r % 1024, Nat.mod_lt _ (by decide)⟩)

theorem cell_ordered_eq (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (a : Witness M) (r c : ℕ) :
    Payment.cell (Payment.ordered D a) r c = algebraMap M F (cellM a r c) := by
  simp only [Payment.cell, Payment.ordered, cellM, Equiv.symm_apply_apply, hb]

/-- Metered cell read charging 1 memory read. -/
def readCellM (a : Witness M) (r c : ℕ) : CostM M :=
  readAt (fun p : ℕ × ℕ => cellM a p.1 p.2) (r, c)

theorem readCellM_val (a : Witness M) (r c : ℕ) : (readCellM a r c).val = cellM a r c := rfl
theorem readCellM_cost (a : Witness M) (r c : ℕ) : (readCellM a r c).cost = OpCost.ofRead 1 := rfl

/-! ### Metered width-24 Poseidon2 transition layers over `M` -/

/-- Metered 4-lane MDS block in the external linear layer (`12` adds + `8` muls = `20` `M`-ops). -/
def externalBlockM (z : Fin 24 → M) (g : Fin 6) : CostM (Fin 4 → M) := do
  let a ← readAt z ⟨4 * g.val, by omega⟩
  let b ← readAt z ⟨4 * g.val + 1, by omega⟩
  let c ← readAt z ⟨4 * g.val + 2, by omega⟩
  let d ← readAt z ⟨4 * g.val + 3, by omega⟩
  let a2 ← mMul 2 a; let a3 ← mMul 3 a
  let b2 ← mMul 2 b; let b3 ← mMul 3 b
  let c2 ← mMul 2 c; let c3 ← mMul 3 c
  let d2 ← mMul 2 d; let d3 ← mMul 3 d
  let m0a ← mAdd a2 b3; let m0b ← mAdd m0a c; let m0 ← mAdd m0b d
  let m1a ← mAdd a b2;  let m1b ← mAdd m1a c3; let m1 ← mAdd m1b d
  let m2a ← mAdd a b;   let m2b ← mAdd m2a c2; let m2 ← mAdd m2b d3
  let m3a ← mAdd a3 b;  let m3b ← mAdd m3a c;  let m3 ← mAdd m3b d2
  CostM.pure fun k : Fin 4 =>
    match k.val with
    | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3

def externalBlockCost : OpCost := ⟨12, 8, 0, 0, 4, 0⟩

theorem externalBlockM_cost (z : Fin 24 → M) (g : Fin 6) :
    (externalBlockM z g).cost = externalBlockCost := by
  simp only [externalBlockM, bind_cost, mk_pure_cost, readAt, mMul, mAdd]; rfl

/-- Metered width-24 external linear layer: `6` blocks + `4` column sums of `6`
elements + `24` additions = `116` adds + `48` muls = `164` `M`-ops (`PROOF128.md:169`). -/
def externalM (z : Fin 24 → M) : CostM (Fin 24 → M) := do
  let blks ← tabM fun g : Fin 6 => externalBlockM z g
  let colSums ← tabM fun k : Fin 4 => do
    let v0 ← readAt (fun g : Fin 6 => blks g k) 0
    let v1 ← readAt (fun g : Fin 6 => blks g k) 1
    let v2 ← readAt (fun g : Fin 6 => blks g k) 2
    let v3 ← readAt (fun g : Fin 6 => blks g k) 3
    let v4 ← readAt (fun g : Fin 6 => blks g k) 4
    let v5 ← readAt (fun g : Fin 6 => blks g k) 5
    let s1 ← mAdd v0 v1; let s2 ← mAdd s1 v2
    let s3 ← mAdd s2 v3; let s4 ← mAdd s3 v4
    mAdd s4 v5
  tabM fun i : Fin 24 => do
    let m ← readAt (fun p : Fin 6 × Fin 4 => blks p.1 p.2)
      (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
    let cs ← readAt colSums ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    mAdd m cs

def externalCost : OpCost := ⟨116, 48, 0, 0, 96, 0⟩

theorem externalCost_fieldOps : externalCost.fieldOps = 164 := rfl

theorem externalM_cost (z : Fin 24 → M) : (externalM z).cost = externalCost := by
  simp only [externalM, bind_cost, tabM_cost, externalBlockM_cost, readAt, mAdd]
  have h1 : ∀ k : Fin 4,
      (do
        let v0 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 0 k, cost := OpCost.ofRead 1 }
        let v1 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 1 k, cost := OpCost.ofRead 1 }
        let v2 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 2 k, cost := OpCost.ofRead 1 }
        let v3 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 3 k, cost := OpCost.ofRead 1 }
        let v4 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 4 k, cost := OpCost.ofRead 1 }
        let v5 ← { val := (tabM fun g : Fin 6 => externalBlockM z g).val 5 k, cost := OpCost.ofRead 1 }
        let s1 ← { val := v0 + v1, cost := OpCost.ofAdd 1 }
        let s2 ← { val := s1 + v2, cost := OpCost.ofAdd 1 }
        let s3 ← { val := s2 + v3, cost := OpCost.ofAdd 1 }
        let s4 ← { val := s3 + v4, cost := OpCost.ofAdd 1 }
        { val := s4 + v5, cost := OpCost.ofAdd 1 } : CostM M).cost = ⟨5, 0, 0, 0, 6, 0⟩ := fun _ => rfl
  have h2 : ∀ i : Fin 24,
      (OpCost.ofRead 1 + (OpCost.ofRead 1 + OpCost.ofAdd 1)) = ⟨1, 0, 0, 0, 2, 0⟩ := fun _ => rfl
  simp only [sumFin_const, h1, h2]
  rfl

/-- Metered full Poseidon2 round over `M`: `24` RC additions + `24` fifth powers
(`72` muls) + `externalM`. -/
def fullM (r : ℕ) (z : Fin 24 → M) : CostM (Fin 24 → M) := do
  let sbox ← tabM fun i : Fin 24 => do
    let zi ← readAt z i
    let rc : M := ((fullConstants[r]?.getD [])[i.val]?.getD 0 : ℕ)
    tickRead 1
    let sum ← mAdd zi rc
    mPow5 sum
  externalM sbox

def fullCost : OpCost := ⟨140, 120, 0, 0, 144, 0⟩

theorem fullM_cost (r : ℕ) (z : Fin 24 → M) : (fullM r z).cost = fullCost := by
  rw [fullM, bind_cost, tabM_cost, externalM_cost]
  have h1 : ∀ i : Fin 24,
      (do
        let zi ← readAt z i
        let rc : M := ((fullConstants[r]?.getD [])[i.val]?.getD 0 : ℕ)
        tickRead 1
        let sum ← mAdd zi rc
        mPow5 sum).cost = ⟨1, 3, 0, 0, 2, 0⟩ := by
    intro i
    simp only [bind_cost, readAt, tickRead, mAdd, mPow5_cost]; rfl
  simp only [h1, sumFin_const]
  rfl

/-- Metered sum of 24 base-field elements (`24` reads + `23` additions). -/
def sum24M (y : Fin 24 → M) : CostM M := do
  let y0 ← readAt y 0
  let tail ← tabM fun i : Fin 23 => readAt y ⟨i.val + 1, by omega⟩
  foldListM mAdd y0 (List.ofFn tail)

def sum24Cost : OpCost := ⟨23, 0, 0, 0, 24, 0⟩

theorem sum24M_cost_le (y : Fin 24 → M) : (sum24M y).cost ≤ sum24Cost := by
  simp only [sum24M, bind_cost, readAt, tabM_cost]
  have h1 : sumFin (fun _ : Fin 23 => OpCost.ofRead 1) = 23 • OpCost.ofRead 1 := sumFin_const 23 _
  rw [h1]
  have hf := foldListM_cost_le mAdd (y 0)
    (List.ofFn (tabM fun i : Fin 23 => readAt y ⟨i.val + 1, by omega⟩).val)
    (c := OpCost.ofAdd 1) (fun _ _ => OpCost.le_refl _)
  rw [List.length_ofFn] at hf
  have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
    (OpCost.add_le_add (OpCost.le_refl (23 • OpCost.ofRead 1)) hf)
  refine OpCost.le_trans htot (OpCost.le_refl _ |>.trans_eq rfl)

/-- Metered partial Poseidon2 round over `M` (`1` RC add + `3` muls for `x^5` +
`23` sum adds + `24` diagonal mul/add-subs = `75` `M`-ops, `PROOF128.md:169`). -/
def partialRoundM (r : ℕ) (z : Fin 24 → M) (u : M) : CostM (Fin 24 → M) := do
  let rc : M := (partialConstants[r]?.getD 0 : ℕ)
  tickRead 1
  let u1 ← mAdd u rc
  let y0 ← mPow5 u1
  let y : Fin 24 → M := fun i => if i.val = 0 then y0 else z i
  let s ← sum24M y
  tabM fun i : Fin 24 => do
    let yi ← readAt y i
    if i.val = 0 then
      let t ← mMul 2 yi
      mSub s t
    else
      let d : M := ((2 : ℕ) ^ (i.val - 1) : ℕ)
      let t ← mMul d yi
      mAdd s t

def partialRoundCost : OpCost := ⟨48, 27, 0, 0, 49, 0⟩

theorem partialRoundCost_fieldOps : partialRoundCost.fieldOps = 75 := rfl

theorem partialRoundM_cost_le (r : ℕ) (z : Fin 24 → M) (u : M) :
    (partialRoundM r z u).cost ≤ partialRoundCost := by
  rw [partialRoundM, bind_cost, bind_cost, bind_cost, bind_cost]
  dsimp only [tickRead, mAdd]
  rw [mPow5_cost, tabM_cost]
  let y : Fin 24 → M := fun i =>
    if i.val = 0 then (mPow5 (u + ((partialConstants[r]?.getD 0 : ℕ) : M))).val else z i
  let s : M := (sum24M y).val
  have hsum : (sum24M y).cost ≤ sum24Cost := sum24M_cost_le y
  have htab : sumFin (fun i : Fin 24 =>
      (do
        let yi ← readAt y i
        if i.val = 0 then do let t ← mMul 2 yi; mSub s t
        else do let d : M := ((2 : ℕ) ^ (i.val - 1) : ℕ); let t ← mMul d yi; mAdd s t).cost) ≤
      24 • ⟨1, 1, 0, 0, 1, 0⟩ :=
    sumFin_le_const fun i => by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, bind_cost, readAt, mMul, mSub]; exact OpCost.le_refl _
      · simp only [h0, ↓reduceIte, bind_cost, readAt, mMul, mAdd]; exact OpCost.le_refl _
  have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
    (OpCost.add_le_add (OpCost.le_refl (OpCost.ofAdd 1))
      (OpCost.add_le_add (OpCost.le_refl (OpCost.ofMul 3))
        (OpCost.add_le_add hsum htab)))
  exact OpCost.le_trans htot ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Metered Poseidon2 transition step for local row `loc < 11` over `M`. -/
def poseidonStepM (loc : ℕ) (z : Fin 27 → M) (flipped : Fin 14 → M) :
    CostM ((Fin 24 → M) × (Fin 3 → M)) :=
  let z24 : Fin 24 → M := fun i => z ⟨i.val, by omega⟩
  if loc = 0 then do
    let absorbed ← tabM fun i : Fin 24 =>
      if h : i.val < 14 then do
        let a ← readAt z24 i
        let b ← readAt flipped ⟨i.val, h⟩
        mAdd a b
      else readAt z24 i
    let e0 ← externalM absorbed
    let f0 ← fullM 0 e0
    let f1 ← fullM 1 f0
    CostM.pure (f1, fun _ => 0)
  else if loc = 1 then do
    let f2 ← fullM 2 z24
    let f3 ← fullM 3 f2
    CostM.pure (f3, fun _ => 0)
  else if loc ≤ 5 then do
    let r := 4 * (loc - 2)
    let z0 ← readAt z 0
    let z24v ← readAt z 24
    let z25v ← readAt z 25
    let z26v ← readAt z 26
    let u ← partialRoundM r z24 z0
    let v ← partialRoundM (r + 1) u z24v
    let w ← partialRoundM (r + 2) v z25v
    let out ← partialRoundM (r + 3) w z26v
    let u0 ← readAt u 0; let d0 ← mSub z24v u0
    let v0 ← readAt v 0; let d1 ← mSub z25v v0
    let w0 ← readAt w 0; let d2 ← mSub z26v w0
    CostM.pure (out, fun k : Fin 3 =>
      match k.val with | 0 => d0 | 1 => d1 | _ => d2)
  else if loc ≤ 8 then do
    let r := 16 + 2 * (loc - 6)
    let z0 ← readAt z 0
    let u ← partialRoundM r z24 z0
    let u0 ← readAt u 0
    let out ← partialRoundM (r + 1) u u0
    CostM.pure (out, fun _ => 0)
  else do
    let r := 4 + 2 * (loc - 9)
    let f0 ← fullM r z24
    let f1 ← fullM (r + 1) f0
    CostM.pure (f1, fun _ => 0)

/-- Componentwise upper bound across all 11 local Poseidon rows (dominated by
`loc = 0` for `fieldAdd`/`fieldMul`/`memRead`: 14 absorbs + `externalM` + `2 * fullM`). -/
def poseidonStepMaxCost : OpCost := ⟨410, 288, 0, 0, 422, 0⟩

theorem poseidonStepM_cost_le (loc : ℕ) (z : Fin 27 → M) (flipped : Fin 14 → M) :
    (poseidonStepM loc z flipped).cost ≤ poseidonStepMaxCost := by
  let z24 : Fin 24 → M := fun i => z ⟨i.val, by omega⟩
  unfold poseidonStepM
  dsimp only
  split
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost, externalM_cost, fullM_cost]
    have hab : sumFin (fun i : Fin 24 =>
        (if h : i.val < 14 then
          (do let a ← readAt z24 i
              let b ← readAt flipped ⟨i.val, h⟩
              mAdd a b)
         else readAt z24 i).cost) ≤
        ⟨14, 0, 0, 0, 38, 0⟩ := by
      have h1 : sumFin (fun i : Fin 24 =>
          (if h : i.val < 14 then
            (do let a ← readAt z24 i
                let b ← readAt flipped ⟨i.val, h⟩
                mAdd a b)
           else readAt z24 i).cost) ≤
          sumFin (fun i : Fin 24 => if i.val < 14 then (⟨1, 0, 0, 0, 2, 0⟩ : OpCost) else ⟨0, 0, 0, 0, 1, 0⟩) :=
        sumFin_le fun i => by
          by_cases hi : i.val < 14
          · simp only [hi, ↓reduceDIte, ↓reduceIte, bind_cost, readAt, mAdd]; exact OpCost.le_refl _
          · simp only [hi, ↓reduceDIte, ↓reduceIte, readAt]; exact OpCost.le_refl _
      have h2 : sumFin (fun i : Fin 24 =>
          if i.val < 14 then (⟨1, 0, 0, 0, 2, 0⟩ : OpCost) else ⟨0, 0, 0, 0, 1, 0⟩) =
          ⟨14, 0, 0, 0, 38, 0⟩ := by decide
      exact h1.trans_eq h2
    have h1 := OpCost.add_le_add hab (OpCost.le_refl (externalCost + (fullCost + fullCost)))
    refine OpCost.le_trans h1 ?_
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · split
    · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, fullM_cost]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · split
      · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readAt, mSub]
        let r := 4 * (loc - 2)
        have h1 := partialRoundM_cost_le r z24 (z 0)
        have h2 := partialRoundM_cost_le (r + 1) (partialRoundM r z24 (z 0)).val (z 24)
        have h3 := partialRoundM_cost_le (r + 2)
          (partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val (z 25)
        have h4 := partialRoundM_cost_le (r + 3)
          (partialRoundM (r + 2) (partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val (z 25)).val (z 26)
        let tailC : OpCost := OpCost.ofRead 1 + (OpCost.ofAdd 1 +
          (OpCost.ofRead 1 + (OpCost.ofAdd 1 + (OpCost.ofRead 1 + OpCost.ofAdd 1))))
        have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
          (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
            (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
              (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
                (OpCost.add_le_add h1
                  (OpCost.add_le_add h2
                    (OpCost.add_le_add h3
                      (OpCost.add_le_add h4 (OpCost.le_refl tailC))))))))
        refine OpCost.le_trans htot ?_
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      · split
        · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readAt]
          let r := 16 + 2 * (loc - 6)
          have h1 := partialRoundM_cost_le r z24 (z 0)
          have h2 := partialRoundM_cost_le (r + 1) (partialRoundM r z24 (z 0)).val
            ((partialRoundM r z24 (z 0)).val 0)
          have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
            (OpCost.add_le_add h1
              (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1)) h2))
          refine OpCost.le_trans htot ?_
          exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, fullM_cost]
          exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Metered Poseidon2 check for row `r`: verifies all 24 state transition
equations and 3 auxiliary S-box equations when `r / 16 < 57 ∧ r % 16 < 11`. -/
def checkPoseidonRowM (a : Witness M) (r : ℕ) : CostM Bool :=
  if r / 16 < 57 ∧ r % 16 < 11 then do
    let z ← tabM fun i : Fin 27 => readCellM a r i.val
    let next ← tabM fun i : Fin 24 => readCellM a (r + 1) i.val
    let flipped ← tabM fun i : Fin 14 => readCellM a (r ^^^ 12) i.val
    let (out, aux) ← poseidonStepM (r % 16) z flipped
    let okOut ← tabM fun i : Fin 24 => do
      let a0 ← readAt next i
      let b0 ← readAt out i
      mEq a0 b0
    let okAux ← tabM fun k : Fin 3 => do
      let v ← readAt aux k
      mEq v 0
    CostM.pure ((List.ofFn okOut).all id && (List.ofFn okAux).all id)
  else CostM.pure true

def checkPoseidonRowCost : OpCost :=
  poseidonStepMaxCost + ⟨0, 0, 0, 27, 116, 0⟩

theorem checkPoseidonRowM_cost_le (a : Witness M) (r : ℕ) :
    (checkPoseidonRowM a r).cost ≤ checkPoseidonRowCost := by
  unfold checkPoseidonRowM
  split
  · rw [bind_cost, bind_cost, bind_cost, bind_cost, bind_cost, bind_cost, mk_pure_cost,
      OpCost.add_zero, tabM_cost, tabM_cost, tabM_cost, tabM_cost, tabM_cost]
    simp only [readCellM_cost, sumFin_const]
    let z := (tabM fun i : Fin 27 => readCellM a r i.val).val
    let next := (tabM fun i : Fin 24 => readCellM a (r + 1) i.val).val
    let flipped := (tabM fun i : Fin 14 => readCellM a (r ^^^ 12) i.val).val
    have hst := poseidonStepM_cost_le (r % 16) z flipped
    have ho : sumFin (fun i : Fin 24 => (do
        let a0 ← readAt next i
        let b0 ← readAt (poseidonStepM (r % 16) z flipped).val.1 i
        mEq a0 b0).cost) ≤ 24 • ⟨0, 0, 0, 1, 2, 0⟩ :=
      sumFin_le_const fun _ => OpCost.le_refl _
    have ha : sumFin (fun k : Fin 3 => (do
        let v ← readAt (poseidonStepM (r % 16) z flipped).val.2 k
        mEq v 0).cost) ≤ 3 • ⟨0, 0, 0, 1, 1, 0⟩ :=
      sumFin_le_const fun _ => OpCost.le_refl _
    have htot := OpCost.add_le_add (OpCost.le_refl (27 • OpCost.ofRead 1))
      (OpCost.add_le_add (OpCost.le_refl (24 • OpCost.ofRead 1))
        (OpCost.add_le_add (OpCost.le_refl (14 • OpCost.ofRead 1))
          (OpCost.add_le_add hst (OpCost.add_le_add ho ha))))
    exact OpCost.le_trans htot ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact OpCost.zero_le _

/-! ### Exact equivalence between `poseidonStepM` and `Payment.step` over `F` -/

private theorem externalBlockM_spec (z : Fin 24 → M) (g : Fin 6) (k : Fin 4) :
    algebraMap M F ((externalBlockM z g).val k) =
      let a := algebraMap M F (z ⟨4 * g.val, by omega⟩)
      let b := algebraMap M F (z ⟨4 * g.val + 1, by omega⟩)
      let c := algebraMap M F (z ⟨4 * g.val + 2, by omega⟩)
      let d := algebraMap M F (z ⟨4 * g.val + 3, by omega⟩)
      match k.val with
      | 0 => 2 * a + 3 * b + c + d
      | 1 => a + 2 * b + 3 * c + d
      | 2 => a + b + 2 * c + 3 * d
      | _ => 3 * a + b + c + 2 * d := by
  fin_cases k <;>
    simp [externalBlockM, readAt, mMul, mAdd, map_add, map_mul, map_ofNat]

private theorem externalM_spec (z : Fin 24 → M) (zF : Payment.State)
    (hz : ∀ i : Fin 24, zF i.val = algebraMap M F (z i)) (i : Fin 24) :
    algebraMap M F ((externalM z).val i) = Payment.external zF i.val := by
  simp only [externalM, bind_val, tabM_val, readAt, mAdd, map_add]
  have hblk (g : Fin 6) (k : Fin 4) :
      algebraMap M F ((externalBlockM z g).val k) =
        let j := 4 * ((4 * g.val + k.val) / 4)
        let a := zF j; let b := zF (j + 1); let c := zF (j + 2); let d := zF (j + 3)
        match (4 * g.val + k.val) % 4 with
        | 0 => 2 * a + 3 * b + c + d
        | 1 => a + 2 * b + 3 * c + d
        | 2 => a + b + 2 * c + 3 * d
        | _ => 3 * a + b + c + 2 * d := by
    rw [externalBlockM_spec]
    have hdiv : (4 * g.val + k.val) / 4 = g.val := by omega
    have hmod : (4 * g.val + k.val) % 4 = k.val := by omega
    simp only [hdiv, hmod, hz ⟨4 * g.val, by omega⟩, hz ⟨4 * g.val + 1, by omega⟩,
      hz ⟨4 * g.val + 2, by omega⟩, hz ⟨4 * g.val + 3, by omega⟩]
  have hdiv_i : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
  unfold Payment.external
  dsimp only
  apply congrArg₂ (· + ·)
  · have h := hblk ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    simp only [hdiv_i] at h
    exact h
  · rw [Fin.sum_univ_six]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 by decide,
      show (4 : Fin 6).val = 4 by decide, show (5 : Fin 6).val = 5 by decide]
    repeat (first | apply congrArg₂ (· + ·) | exact hblk _ ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)

private theorem fullM_spec (r : ℕ) (z : Fin 24 → M) (zF : Payment.State)
    (hz : ∀ i : Fin 24, zF i.val = algebraMap M F (z i)) (i : Fin 24) :
    algebraMap M F ((fullM r z).val i) = Payment.full r zF i.val := by
  simp only [fullM, bind_val, tabM_val]
  apply externalM_spec
  intro j
  simp only [bind_val, readAt, tickRead, mAdd, mPow5_val, map_pow, map_add, map_natCast, hz j]

private theorem sum24M_val (y : Fin 24 → M) :
    (sum24M y).val = ∑ i : Fin 24, y i := by
  rw [sum24M, bind_val, bind_val]
  dsimp only [readAt]
  rw [tabM_val, foldListM_mAdd_ofFn, Fin.sum_univ_succ]
  congr 1

private theorem partialRoundM_spec (r : ℕ) (z : Fin 24 → M) (u : M) (zF : Payment.State)
    (hz : ∀ i : Fin 24, zF i.val = algebraMap M F (z i)) (i : Fin 24) :
    algebraMap M F ((partialRoundM r z u).val i) =
      Payment.partialRound r zF (algebraMap M F u) i.val := by
  simp only [partialRoundM, bind_val, tabM_val, tickRead, mAdd, mPow5_val, sum24M_val]
  unfold Payment.partialRound
  dsimp only
  have hy : ∀ j : Fin 24,
      (if j.val = 0 then (algebraMap M F u + ((partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5
       else zF j.val) =
      algebraMap M F (if j.val = 0 then (u + ((partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j) := by
    intro j
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, map_pow, map_add, map_natCast]
    · simp only [h0, ↓reduceIte, hz j]
  have hs : (∑ j : Fin 24, if j.val = 0 then (algebraMap M F u + ((partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5
      else zF j.val) =
      algebraMap M F (∑ j : Fin 24,
        if j.val = 0 then (u + ((partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hy j
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, bind_val, readAt, mMul, mSub, map_sub, map_mul, map_ofNat, hs]
    have hhi : (algebraMap M F u + ((partialConstants[r]?.getD 0 : ℕ) : F)) ^ 5 =
        algebraMap M F ((u + ((partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5) := by
      simp only [map_pow, map_add, map_natCast]
    rw [hhi]
  · simp only [h0, ↓reduceIte, bind_val, readAt, mMul, mAdd, map_add, map_mul, map_natCast,
      Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat, hs, hz i]

private theorem poseidonStepM_spec (loc : ℕ) (z : Fin 27 → M) (flipped : Fin 14 → M)
    (zF fF : Payment.State)
    (hz : ∀ i : Fin 27, zF i.val = algebraMap M F (z i))
    (hf : ∀ i : Fin 14, fF i.val = algebraMap M F (flipped i)) :
    (∀ i : Fin 24, algebraMap M F ((poseidonStepM loc z flipped).val.1 i) =
      (Payment.step loc zF fF).1 i.val) ∧
    (∀ k : Fin 4, algebraMap M F (if h : k.val < 3 then (poseidonStepM loc z flipped).val.2 ⟨k.val, h⟩ else 0) =
      (Payment.step loc zF fF).2 k.val) := by
  let z24 : Fin 24 → M := fun i => z ⟨i.val, by omega⟩
  have hz24 : ∀ i : Fin 24, zF i.val = algebraMap M F (z24 i) := fun i => hz ⟨i.val, by omega⟩
  unfold poseidonStepM Payment.step
  dsimp only
  by_cases h0 : loc = 0
  · rw [if_pos h0, if_pos h0]
    simp only [bind_val, mk_pure_val]
    have hab : ∀ m : Fin 24, (if m.val < 14 then zF m.val + fF m.val else zF m.val) =
        algebraMap M F ((tabM fun i : Fin 24 =>
          if h : i.val < 14 then (do let a ← readAt z24 i; let b ← readAt flipped ⟨i.val, h⟩; mAdd a b)
          else readAt z24 i).val m) := by
      intro m
      rw [tabM_val]
      by_cases hm : m.val < 14
      · simp only [hm, ↓reduceDIte, ↓reduceIte, bind_val, readAt, mAdd, map_add, hz24 m, hf ⟨m.val, hm⟩]
      · simp only [hm, ↓reduceDIte, ↓reduceIte, readAt, hz24 m]
    have hext : ∀ l : Fin 24, Payment.external (fun j => if j < 14 then zF j + fF j else zF j) l.val =
        algebraMap M F ((externalM (tabM fun i : Fin 24 =>
          if h : i.val < 14 then (do let a ← readAt z24 i; let b ← readAt flipped ⟨i.val, h⟩; mAdd a b)
          else readAt z24 i).val).val l) :=
      fun l => (externalM_spec _ _ hab l).symm
    have hf0 : ∀ j : Fin 24,
        Payment.full 0 (Payment.external (fun m => if m < 14 then zF m + fF m else zF m)) j.val =
        algebraMap M F ((fullM 0 (externalM _).val).val j) :=
      fun j => (fullM_spec 0 _ _ hext j).symm
    exact ⟨fun i => fullM_spec 1 _ _ hf0 i, fun k => by split <;> simp⟩
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : loc = 1
    · rw [if_pos h1, if_pos h1]
      simp only [bind_val, mk_pure_val]
      have hf2 : ∀ j : Fin 24, Payment.full 2 zF j.val = algebraMap M F ((fullM 2 z24).val j) :=
        fun j => (fullM_spec 2 z24 zF hz24 j).symm
      exact ⟨fun i => fullM_spec 3 _ _ hf2 i, fun k => by split <;> simp⟩
    · rw [if_neg h1, if_neg h1]
      by_cases h5 : loc ≤ 5
      · rw [if_pos h5, if_pos h5]
        simp only [bind_val, mk_pure_val, readAt, mSub]
        unfold Payment.quad
        let r := 4 * (loc - 2)
        have hz0 : zF 0 = algebraMap M F (z 0) := by simpa using hz 0
        have hz24' : zF 24 = algebraMap M F (z 24) := by simpa using hz 24
        have hz25' : zF 25 = algebraMap M F (z 25) := by simpa using hz 25
        have hz26' : zF 26 = algebraMap M F (z 26) := by simpa using hz 26
        have hu : ∀ j : Fin 24, algebraMap M F ((partialRoundM r z24 (z 0)).val j) =
            Payment.partialRound r zF (zF 0) j.val := by
          intro j; rw [hz0]; exact partialRoundM_spec r z24 (z 0) zF hz24 j
        have hv : ∀ j : Fin 24, algebraMap M F ((partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val j) =
            Payment.partialRound (r + 1) (Payment.partialRound r zF (zF 0)) (zF 24) j.val := by
          intro j; rw [hz24']; exact partialRoundM_spec _ _ _ _ (fun m => (hu m).symm) j
        have hw : ∀ j : Fin 24,
            algebraMap M F ((partialRoundM (r + 2) (partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val (z 25)).val j) =
            Payment.partialRound (r + 2) (Payment.partialRound (r + 1) (Payment.partialRound r zF (zF 0)) (zF 24)) (zF 25) j.val := by
          intro j; rw [hz25']; exact partialRoundM_spec _ _ _ _ (fun m => (hv m).symm) j
        refine ⟨fun i => ?_, fun k => ?_⟩
        · rw [hz26']
          exact partialRoundM_spec (r + 3)
            (partialRoundM (r + 2) (partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val (z 25)).val
            (z 26) _ (fun m => (hw m).symm) i
        · fin_cases k
          · have h0' : (algebraMap M F) ((partialRoundM r z24 (z 0)).val 0) =
                Payment.partialRound r zF (zF 0) 0 := by simpa using hu 0
            simp only [Fin.val_zero, show (0 : ℕ) < 3 by decide, ↓reduceDIte, map_sub, hz24']
            exact congrArg (algebraMap M F (z 24) - ·) h0'
          · have h1' : (algebraMap M F) ((partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val 0) =
                Payment.partialRound (r + 1) (Payment.partialRound r zF (zF 0)) (zF 24) 0 := by
              simpa using hv 0
            simp only [Fin.val_one, show (1 : ℕ) < 3 by decide, ↓reduceDIte, map_sub, hz25']
            exact congrArg (algebraMap M F (z 25) - ·) h1'
          · have h2' : (algebraMap M F) ((partialRoundM (r + 2) (partialRoundM (r + 1) (partialRoundM r z24 (z 0)).val (z 24)).val (z 25)).val 0) =
                Payment.partialRound (r + 2) (Payment.partialRound (r + 1) (Payment.partialRound r zF (zF 0)) (zF 24)) (zF 25) 0 := by
              simpa using hw 0
            simp only [Fin.val_two, show (2 : ℕ) < 3 by decide, ↓reduceDIte, map_sub, hz26']
            exact congrArg (algebraMap M F (z 26) - ·) h2'
          · simp
      · rw [if_neg h5, if_neg h5]
        by_cases h8 : loc ≤ 8
        · rw [if_pos h8, if_pos h8]
          simp only [bind_val, mk_pure_val, readAt]
          let r := 16 + 2 * (loc - 6)
          have hz0 : zF 0 = algebraMap M F (z 0) := by simpa using hz 0
          have hu : ∀ j : Fin 24, algebraMap M F ((partialRoundM r z24 (z 0)).val j) =
              Payment.partialRound r zF (zF 0) j.val := by
            intro j; rw [hz0]; exact partialRoundM_spec r z24 (z 0) zF hz24 j
          refine ⟨fun i => ?_, fun k => by split <;> simp⟩
          have hu0 : Payment.partialRound r zF (zF 0) 0 =
              algebraMap M F ((partialRoundM r z24 (z 0)).val 0) := by
            simpa using (hu 0).symm
          rw [hu0]
          exact partialRoundM_spec (r + 1) _ _ _ (fun m => (hu m).symm) i
        · rw [if_neg h8, if_neg h8]
          simp only [bind_val, mk_pure_val]
          let r := 4 + 2 * (loc - 9)
          have hf0 : ∀ j : Fin 24, Payment.full r zF j.val = algebraMap M F ((fullM r z24).val j) :=
            fun j => (fullM_spec r z24 zF hz24 j).symm
          exact ⟨fun i => fullM_spec (r + 1) _ _ hf0 i, fun k => by split <;> simp⟩

theorem pack_eq_zero_iff (f : ℕ → M) (g : ℕ) :
    Payment.pack (fun k => algebraMap M F (f k)) g = 0 ↔
      ∀ t : Fin 4, f (4 * g + t.val) = 0 := by
  constructor
  · intro h t
    have h0 := Payment.unpack (fun k => algebraMap M F (f k)) g (fun i => ⟨f (4 * g + i.val), rfl⟩) h t
    exact (algebraMap M F).injective (h0.trans (map_zero _).symm)
  · intro h
    unfold Payment.pack
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [h t, map_zero, zero_mul, mul_zero]

theorem checkPoseidonRowM_iff (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (a : Witness M) (r : ℕ) :
    (checkPoseidonRowM a r).val = true ↔
      ∀ g : Fin 7, Payment.poseidon r (Payment.cell (Payment.ordered D a) r)
        (Payment.cell (Payment.ordered D a) (r + 1))
        (Payment.cell (Payment.ordered D a) (r ^^^ 12)) g.val = 0 := by
  unfold checkPoseidonRowM Payment.poseidon
  by_cases hact : r / 16 < 57 ∧ r % 16 < 11
  · rw [if_pos hact]
    simp only [hact, and_self, ↓reduceIte, bind_val, mk_pure_val, tabM_val, readCellM_val, readAt, mEq,
      Bool.and_eq_true, list_all_ofFn, decide_eq_true_eq]
    have hsp := poseidonStepM_spec (r % 16)
      (fun i : Fin 27 => cellM a r i.val) (fun i : Fin 14 => cellM a (r ^^^ 12) i.val)
      (Payment.cell (Payment.ordered D a) r) (Payment.cell (Payment.ordered D a) (r ^^^ 12))
      (fun i => cell_ordered_eq D hb a r i.val)
      (fun i => cell_ordered_eq D hb a (r ^^^ 12) i.val)
    constructor
    · rintro ⟨hout, haux⟩ g
      by_cases hg : g.val < 6
      · simp only [hg, ↓reduceIte]
        have hsub : Payment.pack (Payment.cell (Payment.ordered D a) (r + 1)) g.val -
            Payment.pack (Payment.step (r % 16) (Payment.cell (Payment.ordered D a) r)
              (Payment.cell (Payment.ordered D a) (r ^^^ 12))).1 g.val =
            Payment.pack (fun k => algebraMap M F
              (cellM a (r + 1) k - (if h : k < 24 then (poseidonStepM (r % 16) (fun i : Fin 27 => cellM a r i.val) (fun i : Fin 14 => cellM a (r ^^^ 12) i.val)).val.1 ⟨k, h⟩ else 0))) g.val := by
          unfold Payment.pack
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hlt : 4 * g.val + t.val < 24 := by omega
          dsimp only
          rw [cell_ordered_eq D hb, ← hsp.1 ⟨4 * g.val + t.val, hlt⟩, dif_pos hlt, map_sub, mul_sub]
        rw [hsub, pack_eq_zero_iff]
        intro t
        have hlt : 4 * g.val + t.val < 24 := by omega
        rw [dif_pos hlt, sub_eq_zero]
        exact hout ⟨4 * g.val + t.val, hlt⟩
      · simp only [hg, ↓reduceIte]
        have hpack : Payment.pack (Payment.step (r % 16) (Payment.cell (Payment.ordered D a) r)
            (Payment.cell (Payment.ordered D a) (r ^^^ 12))).2 0 =
            Payment.pack (fun k => algebraMap M F
              (if h : k < 3 then (poseidonStepM (r % 16) (fun i : Fin 27 => cellM a r i.val) (fun i : Fin 14 => cellM a (r ^^^ 12) i.val)).val.2 ⟨k, h⟩ else 0)) 0 := by
          unfold Payment.pack
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only
          simp only [Nat.mul_zero, Nat.zero_add, ← hsp.2 t]
        rw [hpack, pack_eq_zero_iff]
        intro t
        simp only [Nat.mul_zero, Nat.zero_add]
        split
        · rename_i ht; exact haux ⟨t.val, ht⟩
        · rfl
    · intro hall
      constructor
      · intro i
        have hg : (⟨i.val / 4, by omega⟩ : Fin 7).val < 6 := by simp; omega
        have h0 := hall ⟨i.val / 4, by omega⟩
        simp only [hg, ↓reduceIte] at h0
        have hsub : Payment.pack (Payment.cell (Payment.ordered D a) (r + 1)) (i.val / 4) -
            Payment.pack (Payment.step (r % 16) (Payment.cell (Payment.ordered D a) r)
              (Payment.cell (Payment.ordered D a) (r ^^^ 12))).1 (i.val / 4) =
            Payment.pack (fun k => algebraMap M F
              (cellM a (r + 1) k - (if h : k < 24 then (poseidonStepM (r % 16) (fun i : Fin 27 => cellM a r i.val) (fun i : Fin 14 => cellM a (r ^^^ 12) i.val)).val.1 ⟨k, h⟩ else 0))) (i.val / 4) := by
          unfold Payment.pack
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hlt : 4 * (i.val / 4) + t.val < 24 := by omega
          dsimp only
          rw [cell_ordered_eq D hb, ← hsp.1 ⟨4 * (i.val / 4) + t.val, hlt⟩, dif_pos hlt, map_sub, mul_sub]
        rw [hsub, pack_eq_zero_iff] at h0
        have hi := h0 ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
        have heq : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
        simp only [heq, i.isLt, ↓reduceDIte, sub_eq_zero] at hi
        exact hi
      · intro k
        have h6 := hall ⟨6, by decide⟩
        simp only [show ¬((6 : ℕ) < 6) by decide, ↓reduceIte] at h6
        have hpack : Payment.pack (Payment.step (r % 16) (Payment.cell (Payment.ordered D a) r)
            (Payment.cell (Payment.ordered D a) (r ^^^ 12))).2 0 =
            Payment.pack (fun l => algebraMap M F
              (if h : l < 3 then (poseidonStepM (r % 16) (fun i : Fin 27 => cellM a r i.val) (fun i : Fin 14 => cellM a (r ^^^ 12) i.val)).val.2 ⟨l, h⟩ else 0)) 0 := by
          unfold Payment.pack
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only
          simp only [Nat.mul_zero, Nat.zero_add, ← hsp.2 t]
        rw [hpack, pack_eq_zero_iff] at h6
        have hk := h6 ⟨k.val, by omega⟩
        simpa [k.isLt] using hk
  · simp [hact]

/-! ### Metered payment-lane checker over `M` (`24` packed lanes = `96` slots per row) -/

/-- Metered 30-bit binary sum `∑_{i=0}^{29} 2^i * v_i` (`29` adds + `30` muls + `30` reads). -/
def binaryValueM (v : Fin 30 → M) : CostM M := do
  let terms ← tabM fun i : Fin 30 => do
    let x ← readAt v i
    mMul (((2 : ℕ) ^ i.val : ℕ) : M) x
  let t0 ← readAt terms 0
  let rest ← tabM fun i : Fin 29 => readAt terms ⟨i.val + 1, by omega⟩
  foldListM mAdd t0 (List.ofFn rest)

def binaryValueCost : OpCost := ⟨29, 30, 0, 0, 60, 0⟩

theorem binaryValueM_cost_le (v : Fin 30 → M) : (binaryValueM v).cost ≤ binaryValueCost := by
  rw [binaryValueM, bind_cost, bind_cost, bind_cost, tabM_cost, tabM_cost]
  dsimp only [readAt]
  let terms := (tabM fun i : Fin 30 => do
    let x ← readAt v i; mMul (((2 : ℕ) ^ i.val : ℕ) : M) x).val
  have h1 : sumFin (fun i : Fin 30 => (do let x ← readAt v i; mMul (((2 : ℕ) ^ i.val : ℕ) : M) x).cost) ≤
      30 • ⟨0, 1, 0, 0, 1, 0⟩ :=
    sumFin_le_const fun _ => OpCost.le_refl _
  have h2 : sumFin (fun _ : Fin 29 => OpCost.ofRead 1) = 29 • OpCost.ofRead 1 := sumFin_const 29 _
  have hf := foldListM_cost_le mAdd (terms 0)
    (List.ofFn (tabM fun i : Fin 29 => readAt terms ⟨i.val + 1, by omega⟩).val)
    (c := OpCost.ofAdd 1) (fun _ _ => OpCost.le_refl _)
  rw [List.length_ofFn] at hf
  rw [h2]
  have htot := OpCost.add_le_add h1
    (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
      (OpCost.add_le_add (OpCost.le_refl (29 • OpCost.ofRead 1)) hf))
  exact OpCost.le_trans htot ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem binaryValueM_val (v : Fin 30 → M) :
    (binaryValueM v).val = ∑ i : Fin 30, (2 : M) ^ i.val * v i := by
  have htab : (tabM fun i : Fin 30 => do
      let x ← readAt v i; mMul (((2 : ℕ) ^ i.val : ℕ) : M) x).val =
      fun i : Fin 30 => (2 : M) ^ i.val * v i := by
    rw [tabM_val]; funext i
    simp only [bind_val, readAt, mMul, Nat.cast_pow, Nat.cast_ofNat]
  rw [binaryValueM, bind_val, bind_val, bind_val, htab]
  dsimp only [readAt]
  rw [tabM_val, foldListM_mAdd_ofFn, Fin.sum_univ_succ]
  congr 1

/-- Conditional base-field subtraction helper avoiding 64-way `do`-notation branching. -/
def optSubM (b : Bool) (x y : M) : CostM M :=
  if b then mSub x y else CostM.pure 0

private theorem optSubM_cost_le (b : Bool) (x y : M) :
    (optSubM b x y).cost ≤ OpCost.ofAdd 1 := by
  cases b <;> first | exact OpCost.le_refl _ | exact OpCost.zero_le _

private theorem optSubM_val_map (b : Bool) (P : Prop) [Decidable P] (hiff : b = true ↔ P) (x y : M) :
    algebraMap M F (optSubM b x y).val =
      if P then algebraMap M F x - algebraMap M F y else 0 := by
  cases hb : b
  · have hnp : ¬ P := fun h => by have := hiff.mpr h; rw [hb] at this; contradiction
    simp [optSubM, hnp]
  · have hp : P := hiff.mp hb
    simp [optSubM, hb, hp, mSub, map_sub]

/-- Exact base-field evaluation of one unpacked payment slot `i < 96` at row `r`,
matching `Payment.payment s r (cell (ordered D a) r) ... i`. -/
def paymentSlotM (s : Statement) (a : Witness M) (r : ℕ) (i : ℕ) : CostM M :=
  if i < 24 then
    if r = 1017 ∨ r = 1018 then do
      let bit ← readCellM a r 0
      if i = 0 then do let bm1 ← mSub bit 1; mMul bit bm1
      else if i = 1 then do
        let z11 ← readCellM a r 11; let z1 ← readCellM a r 1
        let p ← mMul z11 z1; mSub p bit
      else if i < 13 then do
        let o ← mSub 1 bit; let zi ← readCellM a r (i - 1); mMul o zi
      else if i = 13 then
        if r = 1017 then do
          let z12 ← readCellM a r 12; let o ← mSub 1 bit; mMul z12 o
        else mSub bit (if s.transfer then 1 else 0)
      else CostM.pure 0
    else if r % 16 = 0 then
      let b := r / 16
      if isNodeB b then
        if 10 ≤ i ∧ i < 20 then CostM.pure 0
        else do
          let zi ← readCellM a r i
          mSub zi (if i = 23 then (0x41531005 : M) else 0)
      else if isFixedB s b || isNoteB s b || b == 0 || b == 25 then do
        let dom : M := if b = 0 then 0x41530001 else if b = 25 then 0x41530002 else
          if isNoteB s b then 0x41530003 else 0
        let len : M := if b = 0 then 10 else if b = 25 then 20 else if isNoteB s b then 22 else 0
        let zi ← readCellM a r i
        mSub zi (if i = 14 then dom else if i = 15 then len else 0)
      else CostM.pure 0
    else CostM.pure 0
  else if i < 48 then
    if r / 16 < 57 ∧ r % 16 = 12 ∧ chunkB s (r / 16) ≤ i - 24 then
      readCellM a r (i - 24)
    else if 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1 then do
      let k := i - 24
      let z0 ← readCellM a r 0
      if k = 0 then do let bm1 ← mSub z0 1; mMul z0 bm1
      else if k ≤ 10 then do
        let o ← mSub 1 z0; let yk ← readCellM a (r + 1) (k - 1); let zk ← readCellM a r k
        let d ← mSub yk zk; mMul o d
      else if k ≤ 20 then do
        let yk ← readCellM a (r + 1) (k - 1); let zk ← readCellM a r (k - 10)
        let d ← mSub yk zk; mMul z0 d
      else CostM.pure 0
    else CostM.pure 0
  else if i < 84 then
    let k := i - 48
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then
      if k = 30 then do
        let z10 ← readCellM a r 10
        let v ← tabM fun j : Fin 30 =>
          if j.val < 10 then readCellM a r j.val
          else if j.val < 20 then readCellM a (r + 1) (j.val - 10)
          else readCellM a (r ^^^ 12) (j.val - 20)
        let bv ← binaryValueM v
        mSub z10 bv
      else if k = 31 then readCellM a (r + 1) 10
      else if k = 32 then readCellM a (r ^^^ 12) 10
      else if k < 30 then do
        let vj ← if k < 10 then readCellM a r k
          else if k < 20 then readCellM a (r + 1) (k - 10)
          else readCellM a (r ^^^ 12) (k - 20)
        let sq ← mMul vj vj
        mSub sq vj
      else CostM.pure 0
    else if r = 1014 then
      if k = 30 then do
        let z2 ← readCellM a r 2
        let v ← tabM fun j : Fin 30 =>
          if j.val < 16 then readCellM a r (3 + j.val)
          else readCellM a (r + 1) (j.val - 14)
        let bv ← binaryValueM v
        mSub z2 bv
      else if k = 33 then do
        let z0 ← readCellM a r 0; let z1 ← readCellM a r 1; let z2 ← readCellM a r 2
        let d ← mSub z0 z1; mSub d z2
      else if k = 34 then do
        let y0 ← readCellM a (r + 1) 0; let y1 ← readCellM a (r + 1) 1
        let d ← mSub y0 y1; mSub d s.fee
      else if k < 30 then do
        let vj ← if k < 16 then readCellM a r (3 + k) else readCellM a (r + 1) (k - 14)
        let sq ← mMul vj vj
        mSub sq vj
      else CostM.pure 0
    else CostM.pure 0
  else if h : i < 94 then do
    let k : Fin 10 := ⟨i - 84, by omega⟩
    let b := r / 16
    let l := r % 16
    let level := b - 34
    if l = 11 then do
      let zk ← readCellM a r k.val
      let t1 ← optSubM (b == 56) zk (s.anchor k)
      let t2 ← optSubM (b == 26) zk (s.nullifier k)
      let t3 ← optSubM (b == 28 && s.transfer) zk (s.recipient k)
      let t4 ← optSubM (b == 31) zk (s.change k)
      let t5 ← optSubM (b == 53) zk (s.nextRoot k)
      let t6 ← optSubM (decide (carryB s < 20) && (b == 33 + carryB s)) zk (s.after (carryB s) k)
      let s1 ← mAdd t1 t2; let s2 ← mAdd s1 t3; let s3 ← mAdd s2 t4
      let s4 ← mAdd s3 t5; mAdd s4 t6
    else if 34 ≤ b ∧ b < 54 then
      if s.appendIndex.testBit level then
        if l = 12 then do let zk ← readCellM a r k.val; mSub zk (s.frontier level k)
        else CostM.pure 0
      else if l = 0 then do
        let zk ← readCellM a r (10 + k.val)
        tickRead 1
        mSub zk (((emptyRoots[level]?.getD [])[k.val]?.getD 0 : ℕ) : M)
      else CostM.pure 0
    else CostM.pure 0
  else
    if i = 94 then
      if r = 44 then do let z7 ← readCellM a r 7; mSub z7 s.asset else CostM.pure 0
    else if r = 508 ∨ (s.transfer = true ∧ r = 460) then do
      let z7 ← readCellM a r 7; mSub z7 s.asset
    else if s.transfer = false ∧ r = 1010 then do
      let z10 ← readCellM a r 10; mSub z10 s.amount
    else CostM.pure 0

/-- Uniform upper bound per payment slot (dominated by the 30-bit binary sum slot `k = 30`). -/
def paymentSlotMaxCost : OpCost := ⟨30, 30, 0, 0, 91, 0⟩

private theorem le_paymentSlotMaxCost_of_small {c : OpCost}
    (h1 : c.fieldAdd ≤ 30) (h2 : c.fieldMul ≤ 30) (h3 : c.fieldInv = 0)
    (h4 : c.cmp = 0) (h5 : c.memRead ≤ 91) (h6 : c.trieStep = 0) :
    c ≤ paymentSlotMaxCost :=
  ⟨h1, h2, by omega, by omega, h5, by omega⟩

private theorem if_mSub_cost_le (P : Prop) [Decidable P] (x y : M) :
    (if P then mSub x y else CostM.pure 0).cost ≤ OpCost.ofAdd 1 := by
  split
  · exact OpCost.le_refl _
  · exact OpCost.zero_le _

theorem paymentSlotM_cost_le (s : Statement) (a : Witness M) (r i : ℕ) :
    (paymentSlotM s a r i).cost ≤ paymentSlotMaxCost := by
  unfold paymentSlotM
  by_cases hi24 : i < 24
  · simp only [hi24, ↓reduceIte]
    split_ifs <;>
      first
      | exact OpCost.zero_le _
      | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, mAdd, mSub, mMul];
         exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
  · simp only [hi24, ↓reduceIte]
    by_cases hi48 : i < 48
    · simp only [hi48, ↓reduceIte]
      split_ifs <;>
        first
        | exact OpCost.zero_le _
        | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, mAdd, mSub, mMul];
           exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
    · simp only [hi48, ↓reduceIte]
      by_cases hi84 : i < 84
      · simp only [hi84, ↓reduceIte]
        by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
        · simp only [hamt, ↓reduceIte]
          by_cases hk30 : i - 48 = 30
          · simp only [hk30, ↓reduceIte, bind_cost, readCellM_cost, tabM_cost, mSub]
            let vv := (tabM fun j : Fin 30 =>
              if j.val < 10 then readCellM a r j.val
              else if j.val < 20 then readCellM a (r + 1) (j.val - 10)
              else readCellM a (r ^^^ 12) (j.val - 20)).val
            have hv : sumFin (fun j : Fin 30 => (if j.val < 10 then readCellM a r j.val
                else if j.val < 20 then readCellM a (r + 1) (j.val - 10)
                else readCellM a (r ^^^ 12) (j.val - 20)).cost) ≤ 30 • OpCost.ofRead 1 :=
              sumFin_le_const fun j => by split_ifs <;> exact OpCost.le_refl _
            have hbv := binaryValueM_cost_le vv
            have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
              (OpCost.add_le_add hv (OpCost.add_le_add hbv (OpCost.le_refl (OpCost.ofAdd 1))))
            exact OpCost.le_trans htot ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          · simp only [hk30, ↓reduceIte]
            split_ifs <;>
              first
              | exact OpCost.zero_le _
              | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, mAdd, mSub, mMul];
                 exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
        · simp only [hamt, ↓reduceIte]
          by_cases hcons : r = 1014
          · rw [if_pos hcons]
            by_cases hk30 : i - 48 = 30
            · rw [if_pos hk30]
              rw [bind_cost, bind_cost, bind_cost, readCellM_cost, tabM_cost]
              dsimp only [mSub]
              let vv := (tabM fun j : Fin 30 =>
                if j.val < 16 then readCellM a r (3 + j.val)
                else readCellM a (r + 1) (j.val - 14)).val
              have hv : sumFin (fun j : Fin 30 => (if j.val < 16 then readCellM a r (3 + j.val)
                  else readCellM a (r + 1) (j.val - 14)).cost) ≤ 30 • OpCost.ofRead 1 :=
                sumFin_le_const fun j => by split_ifs <;> exact OpCost.le_refl _
              have hbv := binaryValueM_cost_le vv
              have htot := OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
                (OpCost.add_le_add hv (OpCost.add_le_add hbv (OpCost.le_refl (OpCost.ofAdd 1))))
              exact OpCost.le_trans htot ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            · simp only [hk30, ↓reduceIte]
              split_ifs <;>
                first
                | exact OpCost.zero_le _
                | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, mAdd, mSub, mMul];
                   exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
          · simp only [hcons, ↓reduceIte]; exact OpCost.zero_le _
      · simp only [hi84, ↓reduceIte]
        by_cases hi94 : i < 94
        · simp only [hi94, ↓reduceDIte]
          by_cases hl11 : r % 16 = 11
          · rw [if_pos hl11]
            rw [bind_cost, bind_cost, bind_cost, bind_cost, bind_cost, bind_cost, bind_cost,
              bind_cost, bind_cost, bind_cost, bind_cost, readCellM_cost]
            dsimp only [mAdd]
            let tailAdd : OpCost := OpCost.ofAdd 1 + (OpCost.ofAdd 1 + (OpCost.ofAdd 1 +
              (OpCost.ofAdd 1 + OpCost.ofAdd 1)))
            refine OpCost.le_trans
              (b := OpCost.ofRead 1 + (OpCost.ofAdd 1 + (OpCost.ofAdd 1 + (OpCost.ofAdd 1 +
                (OpCost.ofAdd 1 + (OpCost.ofAdd 1 + (OpCost.ofAdd 1 + tailAdd))))))) ?_
              ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            exact OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 1))
              (OpCost.add_le_add (optSubM_cost_le _ _ _)
                (OpCost.add_le_add (optSubM_cost_le _ _ _)
                  (OpCost.add_le_add (optSubM_cost_le _ _ _)
                    (OpCost.add_le_add (optSubM_cost_le _ _ _)
                      (OpCost.add_le_add (optSubM_cost_le _ _ _)
                        (OpCost.add_le_add (optSubM_cost_le _ _ _)
                          (OpCost.le_refl tailAdd)))))))
          · simp only [hl11, ↓reduceIte]
            split_ifs <;>
              first
              | exact OpCost.zero_le _
              | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, tickRead, mSub];
                 exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
        · simp only [hi94, ↓reduceDIte]
          split_ifs <;>
            first
            | exact OpCost.zero_le _
            | (simp only [bind_cost, mk_pure_cost, OpCost.add_zero, readCellM_cost, mSub];
               exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)

theorem paymentSlotM_spec (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) (r i : ℕ) :
    algebraMap M F (paymentSlotM s a r i).val =
      Payment.payment s r (Payment.cell (Payment.ordered D a) r)
        (Payment.cell (Payment.ordered D a) (r + 1))
        (Payment.cell (Payment.ordered D a) (r ^^^ 12)) i := by
  unfold paymentSlotM Payment.payment
  by_cases hi24 : i < 24
  · simp only [hi24, ↓reduceIte]
    by_cases hocc : r = 1017 ∨ r = 1018
    · simp only [hocc, ↓reduceIte, Payment.occupancy]
      split_ifs <;>
        simp [readCellM_val, mAdd, mSub, mMul, cell_ordered_eq D hb, map_sub, map_mul, map_one,
          map_zero]
    · by_cases hmod : r % 16 = 0
      · simp only [hocc, hmod, ↓reduceIte, Payment.initial]
        by_cases hn : Payment.node (r / 16)
        · have hnb : isNodeB (r / 16) = true := (isNodeB_iff _).mpr hn
          simp only [hn, hnb, ↓reduceIte]
          split_ifs <;>
            simp [readCellM_val, mSub, cell_ordered_eq D hb, map_sub, map_zero, map_ofNat]
        · have hnb : isNodeB (r / 16) = false := Bool.eq_false_iff.mpr fun h => hn ((isNodeB_iff _).mp h)
          simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
          by_cases hf : Payment.fixed s (r / 16) ∨ Payment.note s (r / 16) ∨ r / 16 = 0 ∨ r / 16 = 25
          · have hfb : (isFixedB s (r / 16) || isNoteB s (r / 16) || (r / 16 == 0) || (r / 16 == 25)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, isFixedB_iff, isNoteB_iff]; tauto
            simp only [hf, hfb, ↓reduceIte, bind_val, readCellM_val, mSub, map_sub, cell_ordered_eq D hb]
            by_cases hnote : Payment.note s (r / 16)
            · have hnoteb : isNoteB s (r / 16) = true := (isNoteB_iff _ _).mpr hnote
              simp only [hnote, hnoteb, ↓reduceIte]
              split_ifs <;> simp [map_ofNat, map_zero]
            · have hnoteb : isNoteB s (r / 16) = false := Bool.eq_false_iff.mpr fun h => hnote ((isNoteB_iff _ _).mp h)
              simp only [hnote, hnoteb, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> simp [map_ofNat, map_zero]
          · have hfb : (isFixedB s (r / 16) || isNoteB s (r / 16) || (r / 16 == 0) || (r / 16 == 25)) = false := by
              apply Bool.eq_false_iff.mpr; intro h
              simp only [Bool.or_eq_true, beq_iff_eq, isFixedB_iff, isNoteB_iff] at h; tauto
            simp only [hf, hfb, Bool.false_eq_true, ↓reduceIte, mk_pure_val, map_zero]
      · simp [hocc, hmod]
  · by_cases hi48 : i < 48
    · simp only [hi24, hi48, ↓reduceIte, chunkB_eq]
      by_cases hchk : r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk s (r / 16) ≤ i - 24
      · simp only [hchk, and_self, ↓reduceIte, readCellM_val, cell_ordered_eq D hb]
      · by_cases hpath : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
        · simp only [hchk, hpath, and_self, ↓reduceIte, Payment.path]
          split_ifs <;>
            simp [readCellM_val, mSub, mMul, cell_ordered_eq D hb, map_sub, map_mul, map_one,
              map_zero]
        · simp [hchk, hpath]
    · by_cases hi84 : i < 84
      · simp only [hi24, hi48, hi84, ↓reduceIte]
        by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
        · simp only [hamt, ↓reduceIte, Payment.amount, Payment.bits]
          by_cases hk30 : i - 48 = 30
          · simp only [hk30, ↓reduceIte, bind_val, readCellM_val, tabM_val, binaryValueM_val,
              mSub, map_sub, map_sum, map_mul, map_pow, map_ofNat, Payment.binaryValue,
              cell_ordered_eq D hb]
            apply congrArg₂ (· - ·) rfl
            refine Finset.sum_congr rfl fun j _ => ?_
            apply congrArg ((2 : F) ^ j.val * ·)
            split_ifs <;> simp [readCellM_val, cell_ordered_eq D hb]
          · by_cases hk31 : i - 48 = 31
            · simp [hk30, hk31, readCellM_val, cell_ordered_eq D hb]
            · by_cases hk32 : i - 48 = 32
              · simp [hk30, hk31, hk32, readCellM_val, cell_ordered_eq D hb]
              · by_cases hklt : i - 48 < 30
                · simp only [hk30, hk31, hk32, hklt, ↓reduceIte, bind_val, mMul, mSub, map_sub,
                    map_mul, sq]
                  split_ifs <;> simp [readCellM_val, cell_ordered_eq D hb]
                · simp [hk30, hk31, hk32, hklt]
        · simp only [hamt, ↓reduceIte]
          by_cases hcons : r = 1014
          · simp only [hcons, ↓reduceIte, Payment.conservation, Payment.bits]
            by_cases hk30 : i - 48 = 30
            · simp only [hk30, ↓reduceIte, bind_val, readCellM_val, tabM_val, binaryValueM_val,
                mSub, map_sub, map_sum, map_mul, map_pow, map_ofNat, Payment.binaryValue,
                cell_ordered_eq D hb]
              apply congrArg₂ (· - ·) rfl
              refine Finset.sum_congr rfl fun j _ => ?_
              apply congrArg ((2 : F) ^ j.val * ·)
              split_ifs <;> simp [readCellM_val, cell_ordered_eq D hb]
            · by_cases hk33 : i - 48 = 33
              · simp [hk30, hk33, readCellM_val, mSub, map_sub, cell_ordered_eq D hb]
              · by_cases hk34 : i - 48 = 34
                · simp [hk30, hk33, hk34, readCellM_val, mSub, map_sub, cell_ordered_eq D hb]
                · by_cases hklt : i - 48 < 30
                  · simp only [hk30, hk33, hk34, hklt, ↓reduceIte, bind_val, mMul, mSub, map_sub,
                      map_mul, sq]
                    split_ifs <;> simp [readCellM_val, cell_ordered_eq D hb]
                  · simp [hk30, hk33, hk34, hklt]
          · simp [hcons]
      · by_cases hi94 : i < 94
        · simp only [hi24, hi48, hi84, hi94, ↓reduceIte, ↓reduceDIte, Payment.digests]
          by_cases hl11 : r % 16 = 11
          · rw [if_pos hl11, if_pos hl11]
            simp only [bind_val, readCellM_val, mAdd, map_add, cell_ordered_eq D hb]
            have h1 := optSubM_val_map (r / 16 == 56) (r / 16 = 56) beq_iff_eq
              (cellM a r (i - 84)) (s.anchor ⟨i - 84, by omega⟩)
            have h2 := optSubM_val_map (r / 16 == 26) (r / 16 = 26) beq_iff_eq
              (cellM a r (i - 84)) (s.nullifier ⟨i - 84, by omega⟩)
            have h3 := optSubM_val_map (r / 16 == 28 && s.transfer) (r / 16 = 28 ∧ s.transfer = true)
              (by simp [Bool.and_eq_true, beq_iff_eq])
              (cellM a r (i - 84)) (s.recipient ⟨i - 84, by omega⟩)
            have h4 := optSubM_val_map (r / 16 == 31) (r / 16 = 31) beq_iff_eq
              (cellM a r (i - 84)) (s.change ⟨i - 84, by omega⟩)
            have h5 := optSubM_val_map (r / 16 == 53) (r / 16 = 53) beq_iff_eq
              (cellM a r (i - 84)) (s.nextRoot ⟨i - 84, by omega⟩)
            have h6 := optSubM_val_map (decide (carryB s < 20) && (r / 16 == 33 + carryB s))
              (Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s)
              (by rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, carryB_eq])
              (cellM a r (i - 84)) (s.after (carryB s) ⟨i - 84, by omega⟩)
            rw [h1, h2, h3, h4, h5, h6, carryB_eq]
          · simp only [hl11, ↓reduceIte]
            split_ifs <;>
              simp [readCellM_val, tickRead, mSub, cell_ordered_eq D hb, map_sub, map_natCast,
                map_zero]
        · simp only [hi24, hi48, hi84, hi94, ↓reduceIte, ↓reduceDIte, Payment.scalar]
          split_ifs <;>
            simp [readCellM_val, mSub, cell_ordered_eq D hb, map_sub, map_zero]

/-- Metered payment-lane check across all `96` unpacked slots at row `r`. -/
def checkPaymentRowM (s : Statement) (a : Witness M) (r : ℕ) : CostM Bool := do
  let oks ← tabM fun i : Fin 96 => do
    let v ← paymentSlotM s a r i.val
    mEq v 0
  CostM.pure ((List.ofFn oks).all id)

def checkPaymentRowCost : OpCost := 96 • (paymentSlotMaxCost + OpCost.ofCmp 1)

theorem checkPaymentRowM_cost_le (s : Statement) (a : Witness M) (r : ℕ) :
    (checkPaymentRowM s a r).cost ≤ checkPaymentRowCost := by
  simp only [checkPaymentRowM, bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost]
  exact sumFin_le_const fun i =>
    OpCost.add_le_add (paymentSlotM_cost_le s a r i.val) (OpCost.le_refl _)

theorem checkPaymentRowM_iff (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) (r : ℕ) :
    (checkPaymentRowM s a r).val = true ↔
      ∀ g : Fin 24, Payment.pack
        (Payment.payment s r (Payment.cell (Payment.ordered D a) r)
          (Payment.cell (Payment.ordered D a) (r + 1))
          (Payment.cell (Payment.ordered D a) (r ^^^ 12))) g.val = 0 := by
  simp only [checkPaymentRowM, bind_val, mk_pure_val, tabM_val, mEq, list_all_ofFn,
    decide_eq_true_eq]
  have hpack (g : Fin 24) :
      Payment.pack (Payment.payment s r (Payment.cell (Payment.ordered D a) r)
        (Payment.cell (Payment.ordered D a) (r + 1))
        (Payment.cell (Payment.ordered D a) (r ^^^ 12))) g.val =
      Payment.pack (fun k => algebraMap M F (paymentSlotM s a r k).val) g.val := by
    unfold Payment.pack
    exact Finset.sum_congr rfl fun t _ => by dsimp only; rw [paymentSlotM_spec D hb]
  constructor
  · intro hall g
    rw [hpack g, pack_eq_zero_iff]
    intro t
    exact hall ⟨4 * g.val + t.val, by omega⟩
  · intro hall i
    have hg := hall ⟨i.val / 4, by omega⟩
    rw [hpack _, pack_eq_zero_iff] at hg
    have hi := hg ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    have heq : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
    rwa [heq] at hi

/-! ### Metered 133-link copy check over `M` -/

theorem edge_widths_ok :
    ∀ i : Link, (edge i).src.width = (edge i).dst.width ∧ (edge i).src.width ≤ 24 := by
  decide

/-- Metered equality check for copy link `i : Fin 133` directly over `M`. -/
def checkOneLinkM (s : Statement) (a : Witness M) (i : Link) : CostM Bool := do
  tickCmp 1
  if enabled s i then do
    let e := edge i
    let oks ← tabM fun k : Fin 24 =>
      if k.val < e.src.width then do
        let u ← readCellM a e.src.r (e.src.start + k.val)
        let v ← readCellM a e.dst.r (e.dst.start + k.val)
        mEq u v
      else CostM.pure true
    CostM.pure ((List.ofFn oks).all id)
  else CostM.pure true

def checkOneLinkCost : OpCost := OpCost.ofCmp 1 + 24 • ⟨0, 0, 0, 1, 2, 0⟩

theorem checkOneLinkM_cost_le (s : Statement) (a : Witness M) (i : Link) :
    (checkOneLinkM s a i).cost ≤ checkOneLinkCost := by
  unfold checkOneLinkM
  simp only [bind_cost, tickCmp]
  apply OpCost.add_le_add (OpCost.le_refl _)
  split
  · simp only [bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost]
    exact sumFin_le_const fun k => by
      split
      · simp only [bind_cost, readCellM_cost, mEq]; exact OpCost.le_refl _
      · exact OpCost.zero_le _
  · exact OpCost.zero_le _

theorem checkOneLinkM_iff (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) (i : Link) :
    (checkOneLinkM s a i).val = true ↔ (Payment.relation s D).copies a i = 0 := by
  have ⟨hw_eq, hw_le⟩ := edge_widths_ok i
  unfold checkOneLinkM
  simp only [Payment.relation, Payment.difference, Payment.links, Finset.mem_filter,
    Finset.mem_univ, true_and, bind_val]
  by_cases hon : enabled s i = true
  · simp only [hon, ↓reduceIte, bind_val, mk_pure_val, tabM_val, list_all_ofFn, sub_eq_zero]
    constructor
    · intro hall
      apply Polynomial.ext
      intro n
      cases n with
      | zero => rw [Payment.constant, Payment.constant]
      | succ k =>
        by_cases hk : k < (edge i).src.width
        · have hk' : k < (edge i).dst.width := hw_eq ▸ hk
          rw [Payment.coefficient _ i (edge i).src k hk, Payment.coefficient _ i (edge i).dst k hk',
            cell_ordered_eq D hb, cell_ordered_eq D hb]
          have hok := hall ⟨k, by omega⟩
          simp only [hk, ↓reduceIte, bind_val] at hok
          dsimp only [readCellM, readAt, mEq] at hok
          rw [decide_eq_true_eq] at hok
          rw [hok]
        · have hk' : ¬ k < (edge i).dst.width := hw_eq ▸ hk
          have h0 (e : Endpoint) (hge : ¬ k < e.width) :
              (Payment.pattern (Payment.ordered D a) i e).coeff (k + 1) = 0 := by
            rw [Payment.pattern, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, finsetSum_coeff]
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [coeff_C_mul_X_pow, if_neg]
            have := Finset.mem_range.mp hj; omega
          rw [h0 _ hk, h0 _ hk']
    · intro heq k
      split
      · rename_i hk
        have hk' : k.val < (edge i).dst.width := hw_eq ▸ hk
        have hc := congrArg (fun p : F[X] => p.coeff (k.val + 1)) heq
        rw [Payment.coefficient _ i (edge i).src k.val hk,
          Payment.coefficient _ i (edge i).dst k.val hk',
          cell_ordered_eq D hb, cell_ordered_eq D hb] at hc
        simp only [bind_val]
        dsimp only [readCellM, readAt, mEq]
        rw [decide_eq_true_eq]
        exact (algebraMap M F).injective hc
      · rfl
  · simp [hon]

/-! ### Complete metered witness relation check (`checkWitnessM`) -/

def checkWitnessM (s : Statement) (a : Witness M) : CostM Bool := do
  let rowOK ← tabM fun r : Fin 1024 => do
    let pOK ← checkPoseidonRowM a r.val
    let sOK ← checkPaymentRowM s a r.val
    CostM.pure (pOK && sOK)
  let linkOK ← tabM fun i : Link => checkOneLinkM s a i
  CostM.pure ((List.ofFn rowOK).all id && (List.ofFn linkOK).all id)

/-- Closed-form worst-case cost bound for checking `Payment.relation` over `M`:
- `1024` rows × (`checkPoseidonRowCost` + `checkPaymentRowCost`), plus
- `133` copy links × `checkOneLinkCost`. -/
def checkWitnessCost : OpCost :=
  1024 • (checkPoseidonRowCost + checkPaymentRowCost) + 133 • checkOneLinkCost

theorem checkWitnessM_cost_le (s : Statement) (a : Witness M) :
    (checkWitnessM s a).cost ≤ checkWitnessCost := by
  rw [checkWitnessM, bind_cost, bind_cost, mk_pure_cost, OpCost.add_zero, tabM_cost, tabM_cost]
  have hr : sumFin (fun r : Fin 1024 => (do
      let pOK ← checkPoseidonRowM a r.val
      let sOK ← checkPaymentRowM s a r.val
      CostM.pure (pOK && sOK)).cost) ≤ 1024 • (checkPoseidonRowCost + checkPaymentRowCost) :=
    sumFin_le_const fun r => by
      rw [bind_cost, bind_cost, mk_pure_cost, OpCost.add_zero]
      exact OpCost.add_le_add (checkPoseidonRowM_cost_le a r.val)
        (checkPaymentRowM_cost_le s a r.val)
  have hl : sumFin (fun i : Link => (checkOneLinkM s a i).cost) ≤ 133 • checkOneLinkCost :=
    sumFin_le_const fun i => checkOneLinkM_cost_le s a i
  exact OpCost.add_le_add hr hl

theorem checkWitnessM_iff_valid (D : Geometry M F G) (hb : D.b = algebraMap M F)
    (s : Statement) (a : Witness M) :
    (checkWitnessM s a).val = true ↔ Valid (Payment.relation s D) a := by
  simp only [checkWitnessM, bind_val, mk_pure_val, tabM_val, Bool.and_eq_true, list_all_ofFn,
    Valid]
  constructor
  · rintro ⟨hrows, hlinks⟩
    refine ⟨fun i j => ?_, fun i => (checkOneLinkM_iff D hb s a i).mp (hlinks i)⟩
    have ⟨hp, hs⟩ := hrows (Payment.number i)
    simp only [Payment.relation, Payment.lanes]
    by_cases hj : j.val < 7
    · simp only [hj, ↓reduceIte]
      exact (checkPoseidonRowM_iff D hb a (Payment.number i).val).mp hp ⟨j.val, hj⟩
    · simp only [hj, ↓reduceIte]
      exact (checkPaymentRowM_iff D hb s a (Payment.number i).val).mp hs ⟨j.val - 7, by omega⟩
  · rintro ⟨hlanes, hcopies⟩
    refine ⟨fun r => ?_, fun i => (checkOneLinkM_iff D hb s a i).mpr (hcopies i)⟩
    have hr : (Payment.number (Payment.number.symm r)).val = r.val := by
      simp [Equiv.apply_symm_apply]
    constructor
    · rw [checkPoseidonRowM_iff D hb]
      intro g
      have h := hlanes (Payment.number.symm r) ⟨g.val, by omega⟩
      simp only [Payment.relation, Payment.lanes, hr, g.isLt, ↓reduceIte] at h
      exact h
    · rw [checkPaymentRowM_iff D hb]
      intro g
      have h := hlanes (Payment.number.symm r) ⟨g.val + 7, by omega⟩
      simp only [Payment.relation, Payment.lanes, hr, show ¬(g.val + 7 < 7) by omega, ↓reduceIte,
        Nat.add_sub_cancel] at h
      exact h

#print axioms externalM_cost
#print axioms externalCost_fieldOps
#print axioms fullM_cost
#print axioms partialRoundM_cost_le
#print axioms partialRoundCost_fieldOps
#print axioms poseidonStepM_cost_le
#print axioms checkPoseidonRowM_cost_le
#print axioms checkPoseidonRowM_iff
#print axioms checkPaymentRowM_cost_le
#print axioms checkPaymentRowM_iff
#print axioms checkOneLinkM_cost_le
#print axioms checkOneLinkM_iff
#print axioms checkWitnessM_cost_le
#print axioms checkWitnessM_iff_valid
end V2.Cost
