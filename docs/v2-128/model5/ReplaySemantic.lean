import model5.ReplayTables

/-!
# Frozen PIN-3 Withdrawal Semantic Sumcheck Verification (`V2Model.Model5.Replay`)

Proves `withdrawal_semantic`:
  `Chain (fun i => (wMsg.semantic i).val) (wAtt.w .masked) wMsg.total
    (terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded wAtt.w wMsg.answers)`

Uses `IOP.Sequential.boundaries` (`P9/Rounds.lean`) and the precomputed literal tables from
`model5.ReplayTables` (`ans0..3Lit`, `selBucketsLit`, `locSelLit`, `blkSelLit`), so the final
`decide +kernel` endpoint check executes ~3,000 `F5N` multiplications with zero table recomputation.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open Polynomial Finset
open V2 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Refine.Fwd8 V2Model V2Model.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] Withdrawal.view

/-! ### 1. Sparse linear walk over `selBucketsLit` (32 buckets × 32 entries) -/

def sparseDotChunk (xs : List F5N) (base : ℕ) (f : ℕ → F5N) : F5N :=
  (xs.zipIdx base).foldl (fun acc p =>
    let v := f p.2
    if v == F5N.zero then acc else F5N.add acc (F5N.mul p.1 v)) F5N.zero

def sparseDotSel (f : ℕ → F5N) : F5N :=
  F5N.sumList (List.ofFn fun b : Fin 32 =>
    sparseDotChunk (selBucketsLit.getD b.val []) (32 * b.val) f)

private theorem sparseDotChunk_aux (f : ℕ → F5N) :
    ∀ (xs : List F5N) (k : ℕ) (init : F5N),
      ((xs.zipIdx k).foldl (fun acc p =>
        let v := f p.2
        if v == F5N.zero then acc else F5N.add acc (F5N.mul p.1 v)) init).toF =
      init.toF + ∑ i ∈ Finset.range xs.length, (xs.getD i F5N.zero).toF * (f (k + i)).toF
  | [], k, init => by simp
  | a :: rest, k, init => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [sparseDotChunk_aux f rest (k + 1)]
    have hstep : (if (f k == F5N.zero) = true then init else F5N.add init (F5N.mul a (f k))).toF =
        init.toF + a.toF * (f k).toF := by
      by_cases h0 : f k = F5N.zero
      · simp [h0, F5N.toF_zero]
      · have hne : (f k == F5N.zero) = false := beq_false_of_ne h0
        simp [hne, F5N.toF_add, F5N.toF_mul]
    rw [hstep]
    have hshift : (∑ i ∈ Finset.range rest.length, (rest.getD i F5N.zero).toF * (f (k + 1 + i)).toF) =
        ∑ i ∈ Finset.range rest.length, (rest.getD i F5N.zero).toF * (f (k + (i + 1))).toF := by
      apply Finset.sum_congr rfl; intro i _
      have he : k + 1 + i = k + (i + 1) := by omega
      rw [he]
    rw [hshift]; ring

private theorem selBucketsLit_chunk_len :
    (List.range 32).all (fun b => decide ((selBucketsLit.getD b []).length = 32)) = true := by
  decide +kernel

section SemanticProofs
attribute [local irreducible] selBucketsLit locSelLit blkSelLit ans0Lit ans1Lit ans2Lit ans3Lit

theorem sparseDotSel_toF (f : ℕ → F5N) :
    (sparseDotSel f).toF = ∑ r : Fin 1024, Payment.selector (wAtt.w .masked) r.val * (f r.val).toF := by
  unfold sparseDotSel
  rw [← F5N.toF_sum_fin]
  have hblk (b : Fin 32) :
      (sparseDotChunk (selBucketsLit.getD b.val []) (32 * b.val) f).toF =
        ∑ j : Fin 32, Payment.selector (wAtt.w .masked) (32 * b.val + j.val) * (f (32 * b.val + j.val)).toF := by
    have hlen : (selBucketsLit.getD b.val []).length = 32 :=
      of_decide_eq_true (List.all_eq_true.mp selBucketsLit_chunk_len b.val (List.mem_range.mpr b.isLt))
    unfold sparseDotChunk
    rw [sparseDotChunk_aux, F5N.toF_zero, zero_add, hlen, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    have hlt : 32 * b.val + j.val < 1024 := by have := b.isLt; have := j.isLt; omega
    have hdiv : (32 * b.val + j.val) / 32 = b.val := by have := j.isLt; omega
    have hmod : (32 * b.val + j.val) % 32 = j.val := by have := j.isLt; omega
    have hsel := selLit_toF (32 * b.val + j.val) hlt
    unfold bucketAt at hsel
    rw [hdiv, hmod] at hsel
    rw [hsel]
  simp_rw [hblk]
  let e : Fin 32 × Fin 32 ≃ Fin 1024 :=
    { toFun := fun p => ⟨32 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun r => (⟨r.val / 32, by omega⟩, ⟨r.val % 32, by omega⟩)
      left_inv := fun p => by
        have := p.2.isLt
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun r => Fin.ext (by dsimp; omega) }
  set xm : Fin 10 → F := wAtt.w .masked
  change ∑ x : Fin 32, ∑ j : Fin 32, Payment.selector xm (32 * x.val + j.val) * (f (32 * x.val + j.val)).toF =
    ∑ r : Fin 1024, Payment.selector xm r.val * (f r.val).toF
  have hp := Fintype.sum_prod_type (fun p : Fin 32 × Fin 32 =>
    Payment.selector xm (32 * p.1.val + p.2.val) * (f (32 * p.1.val + p.2.val)).toF)
  dsimp only at hp
  rw [← hp]
  exact Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)

def listDotSel (rs : List ℕ) (f : ℕ → F5N) : F5N :=
  F5N.sumList (rs.map fun r => F5N.mul (bucketAt selBucketsLit r) (f r))

theorem listDotSel_toF (rs : List ℕ) (f : ℕ → F5N)
    (hnd : rs.Nodup) (hlt : ∀ r ∈ rs, r < 1024)
    (hzero : ∀ r : Fin 1024, r.val ∉ rs → (f r.val).toF = 0) :
    (listDotSel rs f).toF = ∑ r : Fin 1024, Payment.selector (wAtt.w .masked) r.val * (f r.val).toF := by
  unfold listDotSel
  rw [F5N.toF_sumList, List.map_map]
  have hfn : (F5N.toF ∘ fun r => F5N.mul (bucketAt selBucketsLit r) (f r)) =
      fun r => (bucketAt selBucketsLit r).toF * (f r).toF := funext fun r => F5N.toF_mul _ _
  rw [hfn, ← List.sum_toFinset _ hnd]
  have hsub : rs.toFinset.sum (fun r => (bucketAt selBucketsLit r).toF * (f r).toF) =
      rs.toFinset.sum (fun r => Payment.selector (wAtt.w .masked) r * (f r).toF) := by
    apply Finset.sum_congr rfl; intro r hr
    rw [selLit_toF r (hlt r (List.mem_toFinset.mp hr))]
  rw [hsub]
  set xm : Fin 10 → F := wAtt.w .masked
  change ∑ r ∈ rs.toFinset, Payment.selector xm r * (f r).toF =
    ∑ r : Fin 1024, Payment.selector xm r.val * (f r.val).toF
  let S : Finset (Fin 1024) := Finset.univ.filter (fun r : Fin 1024 => r.val ∈ rs)
  have h1 : ∑ r ∈ rs.toFinset, Payment.selector xm r * (f r).toF =
      ∑ r ∈ S, Payment.selector xm r.val * (f r.val).toF := by
    symm
    refine Finset.sum_nbij (fun r : Fin 1024 => r.val) ?_ ?_ ?_ ?_
    · intro r hr; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hr).2
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr
      have hrm : r ∈ rs := List.mem_toFinset.mp hr
      exact ⟨⟨r, hlt r hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
    · intro _ _; rfl
  rw [h1]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
  have hnr : r.val ∉ rs := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  rw [hzero r hnr, mul_zero]

/-! ### 2. 10-round skip-linear semantic sumcheck running value -/

def semStepN (cur : F5N) (val : ℕ) (x : F5N) : F5N :=
  let c0 := readF5N val 0
  let raw : List F5N := List.ofFn fun k : Fin 27 => readF5N val (20 * k.val)
  let bnd := F5N.add c0 (F5N.sumList raw)
  let c1 := F5N.sub cur bnd
  let poly : List F5N := c0 :: c1 :: (List.ofFn fun k : Fin 26 => readF5N val (20 * (k.val + 1)))
  F5N.horner poly x

theorem restore_sem_eval_packed (cur : F5N) (val : ℕ) (x : F5N) :
    (IOP.Sequential.restore (Sequential.sem (Withdrawal.packed 540 val).data) cur.toF).val.eval x.toF =
      (semStepN cur val x).toF := by
  unfold IOP.Sequential.restore Sequential.sem IOP.Sequential.skip semStepN
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let g : Fin 28 → F5N := fun j =>
    if j.val = 1 then F5N.zero else readF5N val (20 * (j.val - 1))
  have hg : (fun j : Fin 28 =>
      if j.val = 1 then (0 : F)
      else Sequential.readF (Withdrawal.packed 540 val).data (j.val - 1)) =
      fun j : Fin 28 => (g j).toF := by
    funext j; dsimp only [g]
    split
    · exact F5N.toF_zero.symm
    · exact readF_packed 540 val (j.val - 1) (by have := j.isLt; omega)
  rw [hg]
  have hraw_eval (z : F5N) :
      (Polynomial.ofFn 28 fun j => (g j).toF).eval z.toF =
        (F5N.horner (List.ofFn g) z).toF := F5N.toF_ofFn_eval g z
  have hg_at (i : ℕ) (hi : i < 28) :
      (List.ofFn g).getD i F5N.zero = if i = 1 then F5N.zero else readF5N val (20 * (i - 1)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, g]
  have hbnd : IOP.boundary (Polynomial.ofFn 28 fun j => (g j).toF) =
      (F5N.add (readF5N val 0) (F5N.sumList (List.ofFn fun k : Fin 27 => readF5N val (20 * k.val)))).toF := by
    unfold IOP.boundary
    rw [← F5N.toF_zero, ← F5N.toF_one, hraw_eval F5N.zero, hraw_eval F5N.one,
      F5N.toF_horner, F5N.toF_horner, F5N.toF_add, ← F5N.toF_sum_fin]
    simp only [List.length_ofFn, F5N.toF_zero, F5N.toF_one, one_pow, mul_one]
    have he0 : (∑ i ∈ Finset.range 28, ((List.ofFn g).getD i F5N.zero).toF * (0 : F) ^ i) =
        (readF5N val 0).toF := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
        zero_add, hg_at 0 (by decide), show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte, Nat.zero_sub]
    have he1 : (∑ i ∈ Finset.range 28, ((List.ofFn g).getD i F5N.zero).toF) =
        ∑ k : Fin 27, (readF5N val (20 * k.val)).toF := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Fin.sum_univ_succ]
      simp only [hg_at 0 (by decide), hg_at 1 (by decide), show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte,
        Nat.zero_sub, F5N.toF_zero, add_zero, Fin.val_zero, Fin.val_succ]
      have h26 : (∑ i ∈ Finset.range 26, ((List.ofFn g).getD (i + 1 + 1) F5N.zero).toF) =
          ∑ k : Fin 26, (readF5N val (20 * (k.val + 1))).toF := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (readF5N val (20 * (k + 1))).toF) 26]
        apply Finset.sum_congr rfl; intro i hi
        have hlt : i < 26 := Finset.mem_range.mp hi
        rw [hg_at (i + 1 + 1) (by omega)]
        simp only [show ¬ (i + 1 + 1) = 1 by omega, ↓reduceIte, show i + 1 + 1 - 1 = i + 1 by omega]
      rw [h26, add_comm]
    rw [he0, he1]
  rw [hbnd, hraw_eval x, F5N.toF_horner, F5N.toF_horner]
  let c1 := cur.sub ((readF5N val 0).add (F5N.sumList (List.ofFn fun k : Fin 27 => readF5N val (20 * k.val))))
  let poly : List F5N := readF5N val 0 :: c1 :: List.ofFn fun k : Fin 26 => readF5N val (20 * (k.val + 1))
  have hlen1 : (List.ofFn g).length = 28 := List.length_ofFn
  have hlen2 : poly.length = 28 := by simp [poly]
  change (∑ i ∈ Finset.range (List.ofFn g).length, ((List.ofFn g).getD i F5N.zero).toF * x.toF ^ i) +
      (cur.toF - ((readF5N val 0).add (F5N.sumList (List.ofFn fun k : Fin 27 => readF5N val (20 * k.val)))).toF) * x.toF =
    ∑ i ∈ Finset.range poly.length, (poly.getD i F5N.zero).toF * x.toF ^ i
  rw [hlen1, hlen2, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 1 < 28)),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 1 < 28))]
  have hrest :
      (∑ i ∈ (Finset.range 28).erase 1, ((List.ofFn g).getD i F5N.zero).toF * x.toF ^ i) =
      ∑ i ∈ (Finset.range 28).erase 1, (poly.getD i F5N.zero).toF * x.toF ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hne : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hlt : i < 28 := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    rw [hg_at i hlt, ite_eq_right hne]
    refine congrArg (· * x.toF ^ i) (congrArg F5N.toF ?_)
    match i with
    | 0 => rfl
    | 1 => exact absurd rfl hne
    | k + 2 =>
      have hk : k < 26 := by omega
      dsimp only [poly]
      rw [List.getD_cons_succ, List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some,
        show k + 2 - 1 = k + 1 by omega]
  rw [hrest, hg_at 1 (by decide), ite_eq_left rfl, F5N.toF_zero, zero_mul, zero_add]
  have hp1 : (poly.getD 1 F5N.zero).toF =
      cur.toF - ((readF5N val 0).add (F5N.sumList (List.ofFn fun k : Fin 27 => readF5N val (20 * k.val)))).toF := by
    simp only [poly, List.getD_cons_succ, List.getD_cons_zero, c1, F5N.toF_sub]
  rw [hp1, pow_one, add_comm]

def runningSemAt : ℕ → F5N
  | 0 => readF5N (piecesValNat 16 20) 0
  | i + 1 => semStepN (runningSemAt i) (piecesValNat (17 + i) 540) (coinF5N (53 + 3 * i))

def runningSemN : F5N := runningSemAt 10

theorem running_sem_eq (k : ℕ) (hk : k ≤ 10) :
    IOP.Sequential.running
      (fun j : Fin 10 => Sequential.sem (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .masked j.val))
      (wAtt.w .masked) wMsg.total k = (runningSemAt k).toF := by
  induction k with
  | zero =>
    change Sequential.readF (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .eta 0) 0 = _
    rw [body_eta]
    exact readF_packed 20 (piecesValNat 16 20) 0 (by decide)
  | succ k ih =>
    have hlt : k < 10 := by omega
    set xm : Fin 10 → F := wAtt.w .masked
    change IOP.Sequential.running
      (fun j : Fin 10 => Sequential.sem (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .masked j.val))
      xm wMsg.total (k + 1) = (runningSemAt (k + 1)).toF
    rw [IOP.Sequential.running.eq_def]
    dsimp only
    rw [runningSemAt, dite_eq_left hlt, ih (by omega),
      body_masked ⟨k, hlt⟩, show xm ⟨k, hlt⟩ = (coinF5N (53 + 3 * k)).toF from by
        change (wAtt.w .masked : Fin 10 → F) ⟨k, hlt⟩ = _
        rw [w_masked withdrawalLeaves ⟨k, hlt⟩, ← coinF5N_toF]]
    exact restore_sem_eval_packed _ _ _

/-! ### 3. `blkN`, `activeAtN`, and literal `stLit` -/

def blkN : F5N := F5N.sumList ((List.range 57).map fun r => blkSelLit.getD r F5N.zero)

theorem blkN_toF : blkN.toF = Payment.block (wAtt.w .masked) := by
  unfold blkN Payment.block
  rw [← F5N.toF_sum_range, Fin.sum_univ_eq_sum_range (fun r => Payment.blockSelector (wAtt.w .masked) r) 57]
  apply Finset.sum_congr rfl; intro r hr
  exact blkSelLit_toF r (by have := Finset.mem_range.mp hr; omega)

def activeAtN : F5N :=
  sparseDotSel (fun r => if Pin3.inactive (V2.ZK.Concrete.row r) then F5N.zero else F5N.one)

theorem activeAtN_toF : activeAtN.toF = Pin3.activeAt (wAtt.w .masked) := by
  unfold activeAtN Pin3.activeAt
  rw [sparseDotSel_toF]
  apply Finset.sum_congr rfl; intro r _
  split
  · rw [F5N.toF_zero, mul_zero]
  · rw [F5N.toF_one, mul_one]

def stLit (b : Fin 4) (k : ℕ) : F5N :=
  (match b.val with | 0 => ans0Lit | 1 => ans1Lit | 2 => ans2Lit | _ => ans3Lit).getD (k % 27) F5N.zero

theorem stLit_toF (b : Fin 4) (k : ℕ) :
    (stLit b k).toF = wMsg.answers (Fin.castLE (by decide) b) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩) := by
  exact ansLit_toF b (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)

/-! ### 4. Lanes 0..6: Computable `evaluatePoseidon24Quad` -/

def pack4N (f : ℕ → F5N) (g : ℕ) : F5N :=
  let v0 := f (4 * g)
  let v1 := f (4 * g + 1)
  let v2 := f (4 * g + 2)
  let v3 := f (4 * g + 3)
  if v0 == F5N.zero && v1 == F5N.zero && v2 == F5N.zero && v3 == F5N.zero then F5N.zero
  else F5N.horner [v0, v1, v2, v3] F5N.alpha

theorem pack4N_toF (f : ℕ → F5N) (g : ℕ) :
    (pack4N f g).toF = Payment.pack (fun i => (f i).toF) g := by
  unfold pack4N Payment.pack
  dsimp only
  have hhor : (F5N.horner [f (4 * g), f (4 * g + 1), f (4 * g + 2), f (4 * g + 3)] F5N.alpha).toF =
      ∑ i : Fin 4, (AdjoinRoot.root quintic) ^ i.val * (f (4 * g + i.val)).toF := by
    rw [Fin.sum_univ_four]
    simp only [F5N.horner, List.foldr_cons, List.foldr_nil, F5N.toF_add, F5N.toF_mul,
      F5N.toF_zero, F5N.toF_alpha, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.add_zero]
    ring
  split
  · rename_i hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    rw [Fin.sum_univ_four, F5N.toF_zero]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      h0, h1, h2, h3, F5N.toF_zero, mul_zero, add_zero]
  · exact hhor

private def mix4N (z : ℕ → F5N) (k : ℕ) : F5N :=
  let j := 4 * (k / 4)
  let a := z j; let b := z (j + 1); let c := z (j + 2); let d := z (j + 3)
  match k % 4 with
  | 0 => F5N.add (F5N.add (F5N.mulM 2 a) (F5N.mulM 3 b)) (F5N.add c d)
  | 1 => F5N.add (F5N.add a (F5N.mulM 2 b)) (F5N.add (F5N.mulM 3 c) d)
  | 2 => F5N.add (F5N.add a b) (F5N.add (F5N.mulM 2 c) (F5N.mulM 3 d))
  | _ => F5N.add (F5N.add (F5N.mulM 3 a) b) (F5N.add c (F5N.mulM 2 d))

private theorem mix4N_toF (z : ℕ → F5N) (k : ℕ) :
    (mix4N z k).toF =
      match k % 4 with
      | 0 => 2 * (z (4 * (k / 4))).toF + 3 * (z (4 * (k / 4) + 1)).toF + (z (4 * (k / 4) + 2)).toF + (z (4 * (k / 4) + 3)).toF
      | 1 => (z (4 * (k / 4))).toF + 2 * (z (4 * (k / 4) + 1)).toF + 3 * (z (4 * (k / 4) + 2)).toF + (z (4 * (k / 4) + 3)).toF
      | 2 => (z (4 * (k / 4))).toF + (z (4 * (k / 4) + 1)).toF + 2 * (z (4 * (k / 4) + 2)).toF + 3 * (z (4 * (k / 4) + 3)).toF
      | _ => 3 * (z (4 * (k / 4))).toF + (z (4 * (k / 4) + 1)).toF + (z (4 * (k / 4) + 2)).toF + 2 * (z (4 * (k / 4) + 3)).toF := by
  unfold mix4N; dsimp only
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    simp only [h, F5N.toF_add, F5N.toF_mulM, Nat.cast_ofNat, map_ofNat] <;> ring

def externalN (z : ℕ → F5N) : List F5N :=
  let mixed : List F5N := List.ofFn fun i : Fin 24 => mix4N z i.val
  let sums : List F5N := List.ofFn fun r : Fin 4 =>
    F5N.sumList (List.ofFn fun g : Fin 6 => mixed.getD (4 * g.val + r.val) F5N.zero)
  List.ofFn fun i : Fin 24 => F5N.add (mixed.getD i.val F5N.zero) (sums.getD (i.val % 4) F5N.zero)

theorem externalN_toF (z : ℕ → F5N) (i : ℕ) (hi : i < 24) :
    ((externalN z).getD i F5N.zero).toF = Payment.external (fun k => (z k).toF) i := by
  unfold externalN Payment.external
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, Nat.mod_lt i (by decide : 0 < 4),
    ↓reduceDIte, Option.getD_some, F5N.toF_add]
  rw [← F5N.toF_sum_fin, mix4N_toF z i]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun g _ => ?_)
  have hlt : 4 * g.val + i % 4 < 24 := by have := g.isLt; omega
  simp only [hlt, ↓reduceDIte, Option.getD_some]
  exact mix4N_toF z (4 * g.val + i % 4)

def externalRoundN (c z : ℕ → F5N) : List F5N :=
  externalN (fun i => F5N.pow5 (F5N.add (z i) (c i)))

theorem externalRoundN_toF (c z : ℕ → F5N) (i : ℕ) (hi : i < 24) :
    ((externalRoundN c z).getD i F5N.zero).toF =
      Payment.externalRound (fun k => (c k).toF) (fun k => (z k).toF) i := by
  unfold externalRoundN Payment.externalRound
  rw [externalN_toF _ i hi]
  congr 1; funext k
  rw [F5N.toF_pow5, F5N.toF_add]

def internalRoundN (c : F5N) (z : ℕ → F5N) (u : F5N) : List F5N :=
  let y0 := F5N.pow5 (F5N.add u c)
  let ys : List F5N := y0 :: List.ofFn fun i : Fin 23 => z (i.val + 1)
  let s := F5N.sumList ys
  List.ofFn fun i : Fin 24 =>
    if i.val = 0 then F5N.sub s (F5N.mulM 2 y0)
    else F5N.add s (F5N.mulM (2 ^ (i.val - 1)) (z i.val))

theorem internalRoundN_toF (c : F5N) (z : ℕ → F5N) (u : F5N) (i : ℕ) (hi : i < 24) :
    ((internalRoundN c z u).getD i F5N.zero).toF =
      Payment.internalRound c.toF (fun k => (z k).toF) u.toF i := by
  unfold internalRoundN Payment.internalRound
  dsimp only
  have hsum : (F5N.sumList (F5N.pow5 (F5N.add u c) :: List.ofFn fun i : Fin 23 => z (i.val + 1))).toF =
      ∑ j : Fin 24, if j.val = 0 then (u.toF + c.toF) ^ 5 else (z j.val).toF := by
    rw [F5N.toF_sumList, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Function.comp_apply,
      show ∀ k : Fin 23, ¬ (k.val + 1 = 0) by intro k; omega, F5N.toF_pow5, F5N.toF_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  split
  · simp only [↓reduceIte, F5N.toF_sub, F5N.toF_mulM, F5N.toF_pow5, F5N.toF_add, hsum,
      Nat.cast_ofNat, map_ofNat]
  · simp only [F5N.toF_add, F5N.toF_mulM, hsum, Nat.cast_pow, Nat.cast_ofNat,
      map_pow, map_ofNat]

def extRCN (r i : ℕ) : ℕ := (Payment.fullConstants[r]?.getD [])[i]?.getD 0
def intRCN (r : ℕ) : ℕ := Payment.partialConstants[r]?.getD 0

theorem extRCN_toF (r i : ℕ) : (F5N.ofM (extRCN r i)).toF = Payment.extRC r i := by
  rw [F5N.toF_ofM]; unfold extRCN Payment.extRC; simp

theorem intRCN_toF (r : ℕ) : (F5N.ofM (intRCN r)).toF = Payment.intRC r := by
  rw [F5N.toF_ofM]; unfold intRCN Payment.intRC; simp

def p24FullRC0N (l : ℕ → F5N) (i : ℕ) : F5N :=
  F5N.add (F5N.add (F5N.mulM (extRCN 2 i) (l 1)) (F5N.mulM (extRCN 4 i) (l 9)))
    (F5N.mulM (extRCN 6 i) (l 10))

def p24FullRC1N (l : ℕ → F5N) (i : ℕ) : F5N :=
  F5N.add (F5N.add (F5N.mulM (extRCN 3 i) (l 1)) (F5N.mulM (extRCN 5 i) (l 9)))
    (F5N.mulM (extRCN 7 i) (l 10))

def p24QuadRCN (l : ℕ → F5N) (d : ℕ) : F5N :=
  F5N.add (F5N.add (F5N.mulM (intRCN d) (l 2)) (F5N.mulM (intRCN (4 + d)) (l 3)))
    (F5N.add (F5N.mulM (intRCN (8 + d)) (l 4)) (F5N.mulM (intRCN (12 + d)) (l 5)))

def p24DblRCN (l : ℕ → F5N) (d : ℕ) : F5N :=
  F5N.add (F5N.add (F5N.mulM (intRCN (16 + d)) (l 6)) (F5N.mulM (intRCN (18 + d)) (l 7)))
    (F5N.mulM (intRCN (20 + d)) (l 8))

def p24S0N (z flp : ℕ → F5N) : List F5N :=
  let s0a := externalN fun i => if i < 14 then F5N.add (z i) (flp i) else z i
  let s0b := externalRoundN (fun i => F5N.ofM (extRCN 0 i)) (fun i => s0a.getD i F5N.zero)
  externalRoundN (fun i => F5N.ofM (extRCN 1 i)) (fun i => s0b.getD i F5N.zero)

def p24S1N (l z : ℕ → F5N) : List F5N :=
  let s1a := externalRoundN (p24FullRC0N l) z
  externalRoundN (p24FullRC1N l) (fun i => s1a.getD i F5N.zero)

def p24S2N (l z : ℕ → F5N) : List F5N :=
  let s2a := internalRoundN (p24DblRCN l 0) z (z 0)
  internalRoundN (p24DblRCN l 1) (fun i => s2a.getD i F5N.zero) (s2a.getD 0 F5N.zero)

def p24QuadN (l z : ℕ → F5N) : List F5N × (ℕ → F5N) :=
  let u := internalRoundN (p24QuadRCN l 0) z (z 0)
  let v := internalRoundN (p24QuadRCN l 1) (fun k => u.getD k F5N.zero) (z 24)
  let w := internalRoundN (p24QuadRCN l 2) (fun k => v.getD k F5N.zero) (z 25)
  let q1 := internalRoundN (p24QuadRCN l 3) (fun k => w.getD k F5N.zero) (z 26)
  let q2 (i : ℕ) := match i with
    | 0 => F5N.sub (z 24) (u.getD 0 F5N.zero)
    | 1 => F5N.sub (z 25) (v.getD 0 F5N.zero)
    | 2 => F5N.sub (z 26) (w.getD 0 F5N.zero)
    | _ => F5N.zero
  (q1, q2)

def p24LanesGen (l : ℕ → F5N) (blk : F5N) (z nxt flp : ℕ → F5N) : List F5N :=
  let (q1, q2) := p24QuadN l z
  let wSum := F5N.add (F5N.add (l 2) (l 3)) (F5N.add (l 4) (l 5))
  let s0 := p24S0N z flp
  let s1 := p24S1N l z
  let s2 := p24S2N l z
  let c1910 := F5N.add (F5N.add (l 1) (l 9)) (l 10)
  let c678 := F5N.add (F5N.add (l 6) (l 7)) (l 8)
  List.ofFn fun g : Fin 7 =>
    if g.val < 6 then
      let pn := pack4N nxt g.val
      let t0 := F5N.mul (l 0) (F5N.sub pn (pack4N (fun i => s0.getD i F5N.zero) g.val))
      let t1 := F5N.mul c1910 (F5N.sub pn (pack4N (fun i => s1.getD i F5N.zero) g.val))
      let t2 := F5N.mul wSum (F5N.sub pn (pack4N (fun i => q1.getD i F5N.zero) g.val))
      let t3 := F5N.mul c678 (F5N.sub pn (pack4N (fun i => s2.getD i F5N.zero) g.val))
      F5N.mul blk (F5N.add (F5N.add t0 t1) (F5N.add t2 t3))
    else
      F5N.mul blk (F5N.mul wSum (pack4N q2 0))

-- Compute all 7 Poseidon24 quad lanes in ONE shared pass (zero repeated rounds!)
def p24LanesN : List F5N :=
  p24LanesGen (fun r => locSelLit.getD r F5N.zero) blkN (stLit 0) (stLit 1) (stLit 2)

private theorem hint_congr {c₁ c₂ u₁ u₂ : F} {z₁ z₂ : State} (hc : c₁ = c₂) (hu : u₁ = u₂)
    (hz : ∀ k < 24, z₁ k = z₂ k) (i : ℕ) (hi : i < 24) :
    Payment.internalRound c₁ z₁ u₁ i = Payment.internalRound c₂ z₂ u₂ i := by
  unfold Payment.internalRound
  dsimp only
  have hy : ∀ k < 24, (if k = 0 then (u₁ + c₁) ^ 5 else z₁ k) =
      (if k = 0 then (u₂ + c₂) ^ 5 else z₂ k) := fun k hk => by
    split
    · rw [hu, hc]
    · exact hz k hk
  have hs : (∑ j : Fin 24, if j.val = 0 then (u₁ + c₁) ^ 5 else z₁ j.val) =
      ∑ j : Fin 24, if j.val = 0 then (u₂ + c₂) ^ 5 else z₂ j.val :=
    Finset.sum_congr rfl fun j _ => hy j.val j.isLt
  rw [hs]
  split
  · simp only [↓reduceIte, hu, hc]
  · rw [hz i hi]

private theorem hext_congr {z₁ z₂ : State} (hz : ∀ k < 24, z₁ k = z₂ k) (i : ℕ) (hi : i < 24) :
    Payment.external z₁ i = Payment.external z₂ i := by
  unfold Payment.external
  dsimp only
  have hm (k : ℕ) (hk : k < 24) :
      (match k % 4 with
        | 0 => 2 * z₁ (4 * (k / 4)) + 3 * z₁ (4 * (k / 4) + 1) + z₁ (4 * (k / 4) + 2) + z₁ (4 * (k / 4) + 3)
        | 1 => z₁ (4 * (k / 4)) + 2 * z₁ (4 * (k / 4) + 1) + 3 * z₁ (4 * (k / 4) + 2) + z₁ (4 * (k / 4) + 3)
        | 2 => z₁ (4 * (k / 4)) + z₁ (4 * (k / 4) + 1) + 2 * z₁ (4 * (k / 4) + 2) + 3 * z₁ (4 * (k / 4) + 3)
        | _ => 3 * z₁ (4 * (k / 4)) + z₁ (4 * (k / 4) + 1) + z₁ (4 * (k / 4) + 2) + 2 * z₁ (4 * (k / 4) + 3)) =
      (match k % 4 with
        | 0 => 2 * z₂ (4 * (k / 4)) + 3 * z₂ (4 * (k / 4) + 1) + z₂ (4 * (k / 4) + 2) + z₂ (4 * (k / 4) + 3)
        | 1 => z₂ (4 * (k / 4)) + 2 * z₂ (4 * (k / 4) + 1) + 3 * z₂ (4 * (k / 4) + 2) + z₂ (4 * (k / 4) + 3)
        | 2 => z₂ (4 * (k / 4)) + z₂ (4 * (k / 4) + 1) + 2 * z₂ (4 * (k / 4) + 2) + 3 * z₂ (4 * (k / 4) + 3)
        | _ => 3 * z₂ (4 * (k / 4)) + z₂ (4 * (k / 4) + 1) + z₂ (4 * (k / 4) + 2) + 2 * z₂ (4 * (k / 4) + 3)) := by
    rw [hz (4 * (k / 4)) (by omega), hz (4 * (k / 4) + 1) (by omega),
      hz (4 * (k / 4) + 2) (by omega), hz (4 * (k / 4) + 3) (by omega)]
  exact congrArg₂ (· + ·) (hm i hi)
    (Finset.sum_congr rfl fun gr _ => hm (4 * gr.val + i % 4) (by have := gr.isLt; omega))

private theorem hextr_congr {c₁ c₂ z₁ z₂ : State} (hc : ∀ k < 24, c₁ k = c₂ k) (hz : ∀ k < 24, z₁ k = z₂ k)
    (i : ℕ) (hi : i < 24) :
    Payment.externalRound c₁ z₁ i = Payment.externalRound c₂ z₂ i := by
  unfold Payment.externalRound
  exact hext_congr (fun k hk => by rw [hz k hk, hc k hk]) i hi

private theorem list_ofFn_getD {α : Type*} {n : ℕ} (f : Fin n → α) (g : Fin n) (d : α) :
    (List.ofFn f).getD g.val d = f g := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, g.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

private theorem p24FullRC0N_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r) (i : ℕ) :
    (p24FullRC0N l i).toF = Payment.fullRC lF 0 i := by
  unfold p24FullRC0N Payment.fullRC
  simp only [F5N.toF_add, F5N.toF_mulM, hl 1 (by decide), hl 9 (by decide), hl 10 (by decide)]
  rw [← F5N.toF_ofM, ← F5N.toF_ofM, ← F5N.toF_ofM, extRCN_toF, extRCN_toF, extRCN_toF]; ring

private theorem p24FullRC1N_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r) (i : ℕ) :
    (p24FullRC1N l i).toF = Payment.fullRC lF 1 i := by
  unfold p24FullRC1N Payment.fullRC
  simp only [F5N.toF_add, F5N.toF_mulM, hl 1 (by decide), hl 9 (by decide), hl 10 (by decide)]
  rw [← F5N.toF_ofM, ← F5N.toF_ofM, ← F5N.toF_ofM, extRCN_toF, extRCN_toF, extRCN_toF]; ring

private theorem p24QuadRCN_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r) (d : ℕ) :
    (p24QuadRCN l d).toF = Payment.quadRC lF d := by
  unfold p24QuadRCN Payment.quadRC
  simp only [F5N.toF_add, F5N.toF_mulM, hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide)]
  rw [← F5N.toF_ofM, ← F5N.toF_ofM, ← F5N.toF_ofM, ← F5N.toF_ofM, intRCN_toF, intRCN_toF, intRCN_toF, intRCN_toF]; ring

private theorem p24DblRCN_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r) (d : ℕ) :
    (p24DblRCN l d).toF = Payment.doubleRC lF d := by
  unfold p24DblRCN Payment.doubleRC
  simp only [F5N.toF_add, F5N.toF_mulM, hl 6 (by decide), hl 7 (by decide), hl 8 (by decide)]
  rw [← F5N.toF_ofM, ← F5N.toF_ofM, ← F5N.toF_ofM, intRCN_toF, intRCN_toF, intRCN_toF]; ring

private theorem p24S0N_toF (z flp : ℕ → F5N) (i : ℕ) (hi : i < 24) :
    ((p24S0N z flp).getD i F5N.zero).toF =
      (Payment.step 0 (fun k => (z k).toF) (fun k => (flp k).toF)).1 i := by
  unfold p24S0N Payment.step Payment.full
  dsimp only
  have hs0a : ∀ j < 24, ((externalN fun k => if k < 14 then F5N.add (z k) (flp k) else z k).getD j F5N.zero).toF =
      Payment.external (fun k => if k < 14 then (z k).toF + (flp k).toF else (z k).toF) j :=
    fun j hj => (externalN_toF _ j hj).trans (hext_congr (fun k _ => by split <;> simp [F5N.toF_add]) j hj)
  have hs0b : ∀ j < 24, ((externalRoundN (fun k => F5N.ofM (extRCN 0 k)) _).getD j F5N.zero).toF =
      Payment.externalRound (Payment.extRC 0)
        (Payment.external fun k => if k < 14 then (z k).toF + (flp k).toF else (z k).toF) j :=
    fun j hj => (externalRoundN_toF _ _ j hj).trans (hextr_congr (fun k _ => extRCN_toF 0 k) hs0a j hj)
  exact (externalRoundN_toF _ _ i hi).trans (hextr_congr (fun k _ => extRCN_toF 1 k) hs0b i hi)

private theorem p24S1N_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r)
    (z : ℕ → F5N) (i : ℕ) (hi : i < 24) :
    ((p24S1N l z).getD i F5N.zero).toF =
      Payment.externalRound (Payment.fullRC lF 1)
        (Payment.externalRound (Payment.fullRC lF 0) (fun k => (z k).toF)) i := by
  unfold p24S1N
  dsimp only
  have hs1a : ∀ j < 24, ((externalRoundN (p24FullRC0N l) z).getD j F5N.zero).toF =
      Payment.externalRound (Payment.fullRC lF 0) (fun k => (z k).toF) j :=
    fun j hj => (externalRoundN_toF _ _ j hj).trans (hextr_congr (fun k _ => p24FullRC0N_toF l lF hl k) (fun _ _ => rfl) j hj)
  exact (externalRoundN_toF _ _ i hi).trans (hextr_congr (fun k _ => p24FullRC1N_toF l lF hl k) hs1a i hi)

private theorem p24S2N_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r)
    (z : ℕ → F5N) (i : ℕ) (hi : i < 24) :
    ((p24S2N l z).getD i F5N.zero).toF =
      Payment.twoRounds (Payment.doubleRC lF) (fun k => (z k).toF) i := by
  unfold p24S2N Payment.twoRounds
  dsimp only
  have hs2a : ∀ j < 24, ((internalRoundN (p24DblRCN l 0) z (z 0)).getD j F5N.zero).toF =
      Payment.internalRound (Payment.doubleRC lF 0) (fun k => (z k).toF) (z 0).toF j :=
    fun j hj => (internalRoundN_toF _ _ _ j hj).trans (hint_congr (p24DblRCN_toF l lF hl 0) rfl (fun _ _ => rfl) j hj)
  exact (internalRoundN_toF _ _ _ i hi).trans (hint_congr (p24DblRCN_toF l lF hl 1) (hs2a 0 (by decide)) hs2a i hi)

private theorem p24QuadN_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r)
    (z : ℕ → F5N) :
    (∀ i < 24, (((p24QuadN l z).1).getD i F5N.zero).toF =
      (Payment.fourRounds (Payment.quadRC lF) (fun k => (z k).toF)).1 i) ∧
    (∀ k < 4, (((p24QuadN l z).2) k).toF =
      (Payment.fourRounds (Payment.quadRC lF) (fun k => (z k).toF)).2 k) := by
  unfold p24QuadN Payment.fourRounds
  dsimp only
  have hu : ∀ i < 24, ((internalRoundN (p24QuadRCN l 0) z (z 0)).getD i F5N.zero).toF =
      Payment.internalRound (Payment.quadRC lF 0) (fun k => (z k).toF) (z 0).toF i :=
    fun i hi => (internalRoundN_toF _ _ _ i hi).trans (hint_congr (p24QuadRCN_toF l lF hl 0) rfl (fun _ _ => rfl) i hi)
  have hv : ∀ i < 24, ((internalRoundN (p24QuadRCN l 1) _ (z 24)).getD i F5N.zero).toF =
      Payment.internalRound (Payment.quadRC lF 1) _ (z 24).toF i :=
    fun i hi => (internalRoundN_toF _ _ _ i hi).trans (hint_congr (p24QuadRCN_toF l lF hl 1) rfl hu i hi)
  have hw : ∀ i < 24, ((internalRoundN (p24QuadRCN l 2) _ (z 25)).getD i F5N.zero).toF =
      Payment.internalRound (Payment.quadRC lF 2) _ (z 25).toF i :=
    fun i hi => (internalRoundN_toF _ _ _ i hi).trans (hint_congr (p24QuadRCN_toF l lF hl 2) rfl hv i hi)
  constructor
  · exact fun i hi => (internalRoundN_toF _ _ _ i hi).trans (hint_congr (p24QuadRCN_toF l lF hl 3) rfl hw i hi)
  · intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · simp only [F5N.toF_sub, hu 0 (by decide)]
    · simp only [F5N.toF_sub, hv 0 (by decide)]
    · simp only [F5N.toF_sub, hw 0 (by decide)]
    · exact F5N.toF_zero

private theorem p24LanesGen_toF (l : ℕ → F5N) (lF : ℕ → F) (hl : ∀ r < 16, (l r).toF = lF r)
    (blk : F5N) (blkF : F) (hblk : blk.toF = blkF)
    (z nxt flp : ℕ → F5N) (g : Fin 7) :
    ((p24LanesGen l blk z nxt flp).getD g.val F5N.zero).toF =
      Payment.evaluatePoseidon24Quad lF blkF
        (fun k => (z k).toF) (fun k => (nxt k).toF) (fun k => (flp k).toF) g.val := by
  have hpack_congr (f₁ f₂ : ℕ → F) (g' : ℕ) (h : ∀ k < 4, f₁ (4 * g' + k) = f₂ (4 * g' + k)) :
      Payment.pack f₁ g' = Payment.pack f₂ g' := by
    unfold Payment.pack; apply Finset.sum_congr rfl; intro i _; rw [h i.val i.isLt]
  have hq := p24QuadN_toF l lF hl z
  unfold p24LanesGen Payment.evaluatePoseidon24Quad
  dsimp only
  rw [list_ofFn_getD]
  split
  · rename_i hg6
    have hp0 : Payment.pack (fun i => ((p24S0N z flp).getD i F5N.zero).toF) g.val =
        Payment.pack (Payment.step 0 (fun k => (z k).toF) (fun k => (flp k).toF)).1 g.val :=
      hpack_congr _ _ g.val (fun k hk => p24S0N_toF z flp (4 * g.val + k) (by omega))
    have hp1 : Payment.pack (fun i => ((p24S1N l z).getD i F5N.zero).toF) g.val =
        Payment.pack (Payment.externalRound (Payment.fullRC lF 1)
          (Payment.externalRound (Payment.fullRC lF 0) (fun k => (z k).toF))) g.val :=
      hpack_congr _ _ g.val (fun k hk => p24S1N_toF l lF hl z (4 * g.val + k) (by omega))
    have hp2 : Payment.pack (fun i => (((p24QuadN l z).1).getD i F5N.zero).toF) g.val =
        Payment.pack (Payment.fourRounds (Payment.quadRC lF) (fun k => (z k).toF)).1 g.val :=
      hpack_congr _ _ g.val (fun k hk => hq.1 (4 * g.val + k) (by omega))
    have hp3 : Payment.pack (fun i => ((p24S2N l z).getD i F5N.zero).toF) g.val =
        Payment.pack (Payment.twoRounds (Payment.doubleRC lF) (fun k => (z k).toF)) g.val :=
      hpack_congr _ _ g.val (fun k hk => p24S2N_toF l lF hl z (4 * g.val + k) (by omega))
    simp only [F5N.toF_mul, F5N.toF_add, F5N.toF_sub, hblk, pack4N_toF,
      hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), hl 4 (by decide),
      hl 5 (by decide), hl 6 (by decide), hl 7 (by decide), hl 8 (by decide), hl 9 (by decide),
      hl 10 (by decide), hp0, hp1, hp2, hp3, add_assoc]
  · have hpq : Payment.pack (fun i => ((p24QuadN l z).2 i).toF) 0 =
        Payment.pack (Payment.fourRounds (Payment.quadRC lF) (fun k => (z k).toF)).2 0 :=
      hpack_congr _ _ 0 (fun k hk => by simpa using hq.2 k hk)
    simp only [F5N.toF_mul, F5N.toF_add, hblk, pack4N_toF,
      hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide), hpq, add_assoc]

theorem p24LanesN_toF (g : Fin 7) :
    (p24LanesN.getD g.val F5N.zero).toF =
      Payment.evaluatePoseidon24Quad (Payment.localSelector (wAtt.w .masked)) (Payment.block (wAtt.w .masked))
        (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) g.val := by
  have hst0 : (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 0 k).toF :=
    funext fun k => (stLit_toF 0 k).symm
  have hst1 : (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 1 k).toF :=
    funext fun k => (stLit_toF 1 k).symm
  have hst2 : (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 2 k).toF :=
    funext fun k => (stLit_toF 2 k).symm
  rw [hst0, hst1, hst2]
  exact p24LanesGen_toF (fun r => locSelLit.getD r F5N.zero) (Payment.localSelector (wAtt.w .masked))
    locSelLit_toF blkN (Payment.block (wAtt.w .masked)) blkN_toF (stLit 0) (stLit 1) (stLit 2) g

/-! ### 5. Lanes 7..30: Computable `Payment.Pin3.payment` -/

def anchorN : List ℕ :=
  [1188737977, 640975658, 590911107, 1729738859, 2010054925, 769252732, 1403231030, 293573392, 1586397670, 938817671]
def nullifierN : List ℕ :=
  [2068612944, 505673134, 1442374026, 2010532533, 693608785, 475082671, 69322343, 2016404648, 1605029935, 1363652594]
def changeN : List ℕ :=
  [1636582291, 2029407534, 665401711, 982884652, 1280348569, 1306207552, 167688182, 189020189, 533783403, 1769567162]
def nextRootN : List ℕ :=
  [1860012783, 717808831, 1661513428, 1611068054, 237581337, 1678462973, 1635598500, 1386437783, 789347419, 1614756681]
def frontier0N : List ℕ :=
  [872537860, 393824850, 1851263627, 1184476242, 50649320, 1155887480, 1824773148, 102693941, 689530214, 1867819406]
def frontier2N : List ℕ :=
  [154851181, 243945977, 2029773705, 1243645020, 766505728, 915297840, 1030131388, 542576955, 551972422, 416997391]
def after1N : List ℕ :=
  [1222258324, 71282257, 900081419, 610551689, 1747175124, 397885312, 653585951, 85697806, 2141211200, 428540218]

private theorem stmt_anchor (k : Fin 10) : (anchorN.getD k.val 0 : M) = Withdrawal.stmt.anchor k := by fin_cases k <;> rfl
private theorem stmt_nullifier (k : Fin 10) : (nullifierN.getD k.val 0 : M) = Withdrawal.stmt.nullifier k := by fin_cases k <;> rfl
private theorem stmt_change (k : Fin 10) : (changeN.getD k.val 0 : M) = Withdrawal.stmt.change k := by fin_cases k <;> rfl
private theorem stmt_nextRoot (k : Fin 10) : (nextRootN.getD k.val 0 : M) = Withdrawal.stmt.nextRoot k := by fin_cases k <;> rfl
private theorem stmt_frontier0 (k : Fin 10) : (frontier0N.getD k.val 0 : M) = Withdrawal.stmt.frontier 0 k := by fin_cases k <;> rfl
private theorem stmt_frontier2 (k : Fin 10) : (frontier2N.getD k.val 0 : M) = Withdrawal.stmt.frontier 2 k := by fin_cases k <;> rfl
private theorem stmt_after1 (k : Fin 10) : (after1N.getD k.val 0 : M) = Withdrawal.stmt.after 1 k := by fin_cases k <;> rfl
private theorem stmt_carry : Payment.carry Withdrawal.stmt = 1 := by decide

def emptyRootN (lv k : ℕ) : ℕ := (Payment.emptyRoots[lv]?.getD [])[k]?.getD 0

def sNodeB (b : ℕ) : Bool := (4 ≤ b && b < 25) || (33 ≤ b && b < 57)
def sFixedB (b : ℕ) : Bool := b == 3 || b == 29 || b == 32 || b == 27 || b == 28
def sNoteB (b : ℕ) : Bool := b == 1 || b == 30
def sChunkN (b : ℕ) : ℕ :=
  if sFixedB b then 0 else if b == 26 then 6 else if b == 2 || b == 31 || b == 28 then 8
  else if b == 0 || sNodeB b then 10 else 14

def binaryValN (v : ℕ → F5N) : F5N :=
  F5N.sumList (List.ofFn fun i : Fin 30 => F5N.mulM (2 ^ i.val) (v i.val))

theorem binaryValN_toF (v : ℕ → F5N) :
    (binaryValN v).toF = Payment.binaryValue (fun j => (v j).toF) := by
  unfold binaryValN Payment.binaryValue
  rw [← F5N.toF_sum_fin]
  apply Finset.sum_congr rfl; intro i _
  rw [F5N.toF_mulM, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]

def pin3PaymentN (r i : ℕ) : F5N :=
  let z (k : ℕ) := stLit 0 k
  let y (k : ℕ) := stLit 1 k
  let x (k : ℕ) := stLit 2 k
  if r = 1019 then
    if i = 14 then F5N.sub (F5N.mul (z 0) (z 1)) F5N.one
    else if i = 15 then F5N.sub (F5N.mul (z 2) (z 3)) F5N.one
    else F5N.zero
  else if i < 24 then
    if r = 1017 ∨ r = 1018 then
      let bit := z 0
      if i = 0 then F5N.mul bit (F5N.sub bit F5N.one)
      else if i = 1 then F5N.sub (F5N.mul (z 11) (z 1)) bit
      else if i < 13 then F5N.mul (F5N.sub F5N.one bit) (z (i - 1))
      else if i = 13 then
        if r = 1017 then F5N.mul (z 12) (F5N.sub F5N.one bit) else bit
      else F5N.zero
    else if r % 16 = 0 then
      let b := r / 16
      if sNodeB b then
        if 10 ≤ i ∧ i < 20 then F5N.zero
        else F5N.sub (z i) (if i = 23 then F5N.ofM 0x41531005 else F5N.zero)
      else if sFixedB b || sNoteB b || b == 0 || b == 25 then
        let dom := if b = 0 then 0x41530001 else if b = 25 then 0x41530002 else if sNoteB b then 0x41530003 else 0
        let ln := if b = 0 then 10 else if b = 25 then 20 else if sNoteB b then 22 else 0
        F5N.sub (z i) (if i = 14 then F5N.ofM dom else if i = 15 then F5N.ofM ln else F5N.zero)
      else F5N.zero
    else F5N.zero
  else if i < 48 then
    let j := i - 24
    if r / 16 < 57 ∧ r % 16 = 12 ∧ sChunkN (r / 16) ≤ j then z j
    else if 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1 then
      if j = 0 then F5N.mul (z 0) (F5N.sub (z 0) F5N.one)
      else if j ≤ 10 then F5N.mul (F5N.sub F5N.one (z 0)) (F5N.sub (y (j - 1)) (z j))
      else if j ≤ 20 then F5N.mul (z 0) (F5N.sub (y (j - 1)) (z (j - 10)))
      else F5N.zero
    else F5N.zero
  else if i < 84 then
    let j := i - 48
    if r = 1008 ∨ r = 1010 ∨ r = 1012 then
      let v (k : ℕ) := if k < 10 then z k else if k < 20 then y (k - 10) else x (k - 20)
      if j = 30 then F5N.sub (z 10) (binaryValN v)
      else if j = 31 then y 10
      else if j = 32 then x 10
      else if j < 30 then F5N.sub (F5N.mul (v j) (v j)) (v j)
      else F5N.zero
    else if r = 1014 then
      let v (k : ℕ) := if k < 16 then z (3 + k) else y (k - 14)
      if j = 30 then F5N.sub (z 2) (binaryValN v)
      else if j = 33 then F5N.sub (F5N.sub (z 0) (z 1)) (z 2)
      else if j = 34 then F5N.sub (F5N.sub (y 0) (y 1)) (F5N.ofM 37)
      else if j < 30 then F5N.sub (F5N.mul (v j) (v j)) (v j)
      else F5N.zero
    else F5N.zero
  else if i < 94 then
    let k := i - 84
    let b := r / 16
    let l := r % 16
    if l = 11 then
      if b = 56 then F5N.sub (z k) (F5N.ofM (anchorN.getD k 0))
      else if b = 26 then F5N.sub (z k) (F5N.ofM (nullifierN.getD k 0))
      else if b = 31 then F5N.sub (z k) (F5N.ofM (changeN.getD k 0))
      else if b = 53 then F5N.sub (z k) (F5N.ofM (nextRootN.getD k 0))
      else if b = 34 then F5N.sub (z k) (F5N.ofM (after1N.getD k 0))
      else F5N.zero
    else if 34 ≤ b ∧ b < 54 then
      let lv := b - 34
      if lv = 0 ∨ lv = 2 then
        if l = 12 then
          F5N.sub (z k) (F5N.ofM (if lv = 0 then frontier0N.getD k 0 else frontier2N.getD k 0))
        else F5N.zero
      else if l = 0 then F5N.sub (z (10 + k)) (F5N.ofM (emptyRootN lv k))
      else F5N.zero
    else F5N.zero
  else
    if i = 94 then if r = 44 then F5N.sub (z 7) (F5N.ofM 77) else F5N.zero
    else if r = 508 then F5N.sub (z 7) (F5N.ofM 77)
    else if r = 1010 then F5N.sub (z 10) (F5N.ofM 700)
    else F5N.zero

private theorem sNodeB_iff (b : ℕ) : sNodeB b = true ↔ Payment.node b := by
  unfold sNodeB Payment.node; simp

private theorem sFixedB_iff (b : ℕ) : sFixedB b = true ↔ Payment.fixed Withdrawal.stmt b := by
  unfold sFixedB Payment.fixed
  have htr : Withdrawal.stmt.transfer = false := rfl
  rw [htr]; simp; tauto

private theorem sNoteB_iff (b : ℕ) : sNoteB b = true ↔ Payment.note Withdrawal.stmt b := by
  unfold sNoteB Payment.note
  have htr : Withdrawal.stmt.transfer = false := rfl
  rw [htr]; simp

private theorem sChunkN_eq (b : ℕ) : sChunkN b = Payment.chunk Withdrawal.stmt b := by
  unfold sChunkN Payment.chunk
  by_cases hf : Payment.fixed Withdrawal.stmt b
  · rw [ite_eq_left ((sFixedB_iff b).mpr hf), ite_eq_left hf]
  · have hf' : sFixedB b = false := by cases hc : sFixedB b <;> simp_all [sFixedB_iff]
    rw [hf', ite_eq_right (by decide), ite_eq_right hf]
    by_cases h26 : b = 26
    · subst h26; rfl
    · have h26' : (b == 26) = false := beq_false_of_ne h26
      rw [h26', ite_eq_right (by decide), ite_eq_right h26]
      by_cases h8 : b = 2 ∨ b = 31 ∨ b = 28
      · have h8' : (b == 2 || b == 31 || b == 28) = true := by
          rcases h8 with rfl | rfl | rfl <;> rfl
        rw [h8', ite_eq_left rfl, ite_eq_left h8]
      · have h8' : (b == 2 || b == 31 || b == 28) = false := by
          cases hc : (b == 2 || b == 31 || b == 28) with
          | false => rfl
          | true => simp [Bool.or_eq_true, beq_iff_eq] at hc; exact absurd (by tauto) h8
        rw [h8', ite_eq_right (by decide), ite_eq_right h8]
        by_cases h10 : b = 0 ∨ Payment.node b
        · have h10' : (b == 0 || sNodeB b) = true := by
            rcases h10 with rfl | hn
            · rfl
            · rw [(sNodeB_iff b).mpr hn]; simp
          rw [h10', ite_eq_left rfl, ite_eq_left h10]
        · have h10' : (b == 0 || sNodeB b) = false := by
            cases hc : (b == 0 || sNodeB b) with
            | false => rfl
            | true =>
              simp only [Bool.or_eq_true, beq_iff_eq, sNodeB_iff] at hc
              exact absurd hc h10
          rw [h10', ite_eq_right (by decide), ite_eq_right h10]

theorem pin3PaymentN_toF (r i : ℕ) :
    (pin3PaymentN r i).toF =
      Pin3.payment Withdrawal.stmt r
        (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
        (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) i := by
  have hst0 : (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 0 k).toF :=
    funext fun k => (stLit_toF 0 k).symm
  have hst1 : (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 1 k).toF :=
    funext fun k => (stLit_toF 1 k).symm
  have hst2 : (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)) = fun k => (stLit 2 k).toF :=
    funext fun k => (stLit_toF 2 k).symm
  rw [hst0, hst1, hst2]
  have htr : Withdrawal.stmt.transfer = false := rfl
  have happ : Withdrawal.stmt.appendIndex = 5 := rfl
  unfold pin3PaymentN Pin3.payment
  by_cases hr1019 : r = 1019
  · simp only [hr1019, ↓reduceIte, Pin3.sentinel]
    split_ifs <;> simp [F5N.toF_sub, F5N.toF_mul, F5N.toF_one, F5N.toF_zero]
  simp only [hr1019, ↓reduceIte, Payment.payment]
  by_cases hi24 : i < 24
  · simp only [hi24, ↓reduceIte]
    by_cases hocc : r = 1017 ∨ r = 1018
    · simp only [hocc, ↓reduceIte, Payment.occupancy, htr]
      rcases hocc with rfl | rfl <;>
        (split_ifs <;> simp_all [F5N.toF_mul, F5N.toF_sub, F5N.toF_one, F5N.toF_zero])
    · simp only [hocc, ↓reduceIte]
      by_cases hm16 : r % 16 = 0
      · simp only [hm16, ↓reduceIte, Payment.initial]
        set b := r / 16
        by_cases hn : Payment.node b
        · simp only [(sNodeB_iff b).mpr hn, hn, ↓reduceIte]
          split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero, Nat.cast_ofNat, map_ofNat]
        · have hn' : sNodeB b = false := by cases hc : sNodeB b <;> simp_all [sNodeB_iff]
          simp only [hn', hn, Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : Payment.fixed Withdrawal.stmt b ∨ Payment.note Withdrawal.stmt b ∨ b = 0 ∨ b = 25
          · have hcond' : (sFixedB b || sNoteB b || b == 0 || b == 25) = true := by
              simp only [Bool.or_eq_true, sFixedB_iff, sNoteB_iff, beq_iff_eq]; tauto
            simp only [hcond', hcond, ↓reduceIte]
            by_cases hb0 : b = 0
            · simp only [hb0, ↓reduceIte]
              split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero, Nat.cast_ofNat, map_ofNat]
            · by_cases hb25 : b = 25
              · simp only [hb25, ↓reduceIte]
                split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero, Nat.cast_ofNat, map_ofNat]
              · by_cases hnt : Payment.note Withdrawal.stmt b
                · simp only [hb0, hb25, hnt, (sNoteB_iff b).mpr hnt, ↓reduceIte]
                  split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero, Nat.cast_ofNat, map_ofNat]
                · have hnt' : sNoteB b = false := by cases hc : sNoteB b <;> simp_all [sNoteB_iff]
                  simp only [hb0, hb25, hnt, hnt', Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero]
          · have hcond' : (sFixedB b || sNoteB b || b == 0 || b == 25) = false := by
              cases hc : (sFixedB b || sNoteB b || b == 0 || b == 25) with
              | false => rfl
              | true =>
                simp only [Bool.or_eq_true, sFixedB_iff, sNoteB_iff, beq_iff_eq] at hc
                exact absurd (by tauto) hcond
            simp [hcond', hcond, F5N.toF_zero]
      · simp [hm16, F5N.toF_zero]
  simp only [hi24, ↓reduceIte]
  by_cases hi48 : i < 48
  · simp only [hi48, ↓reduceIte, sChunkN_eq, Payment.path]
    have h10 : (i - 24 ≤ 10) ↔ (i ≤ 34) := by omega
    have h20 : (i - 24 ≤ 20) ↔ (i ≤ 44) := by omega
    simp only [h10, h20]
    split_ifs <;> simp [F5N.toF_mul, F5N.toF_sub, F5N.toF_one, F5N.toF_zero]
  simp only [hi48, ↓reduceIte]
  by_cases hi84 : i < 84
  · simp only [hi84, ↓reduceIte]
    by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
    · simp only [hamt, ↓reduceIte, Payment.amount, Payment.bits]
      have hv_eq : (fun j => if j < 10 then (stLit 0 j).toF else if j < 20 then (stLit 1 (j - 10)).toF else (stLit 2 (j - 20)).toF) =
          fun j => (if j < 10 then stLit 0 j else if j < 20 then stLit 1 (j - 10) else stLit 2 (j - 20)).toF := by
        funext j; split_ifs <;> rfl
      rw [hv_eq, ← binaryValN_toF]
      split_ifs <;> simp [F5N.toF_sub, F5N.toF_mul, F5N.toF_zero, sq]
    · simp only [hamt, ↓reduceIte]
      by_cases hcon : r = 1014
      · simp only [hcon, ↓reduceIte, Payment.conservation, Payment.bits]
        have hv_eq : (fun j => if j < 16 then (stLit 0 (3 + j)).toF else (stLit 1 (j - 14)).toF) =
            fun j => (if j < 16 then stLit 0 (3 + j) else stLit 1 (j - 14)).toF := by
          funext j; split_ifs <;> rfl
        have hfee : Withdrawal.stmt.fee = (37 : M) := rfl
        rw [hv_eq, ← binaryValN_toF, hfee]
        split_ifs <;> simp [F5N.toF_sub, F5N.toF_mul, F5N.toF_ofM, F5N.toF_zero, sq]
      · simp [hcon, F5N.toF_zero]
  simp only [hi84, ↓reduceIte]
  by_cases hi94 : i < 94
  · simp only [hi94, ↓reduceIte, ↓reduceDIte, Payment.digests, htr, stmt_carry, happ]
    set k : Fin 10 := ⟨i - 84, by omega⟩
    set b := r / 16
    set l := r % 16
    by_cases hl11 : l = 11
    · simp only [hl11, ↓reduceIte, show 1 < 20 by decide, show 33 + 1 = 34 by decide, Bool.false_eq_true, and_false, true_and]
      by_cases hb56 : b = 56
      · simp only [hb56, ↓reduceIte, show ¬ (56 : ℕ) = 26 by decide, show ¬ (56 : ℕ) = 31 by decide,
          show ¬ (56 : ℕ) = 53 by decide, show ¬ (56 : ℕ) = 34 by decide, add_zero, F5N.toF_sub, F5N.toF_ofM]
        rw [← stmt_anchor k]
      by_cases hb26 : b = 26
      · simp only [hb26, ↓reduceIte, show ¬ (26 : ℕ) = 56 by decide, show ¬ (26 : ℕ) = 31 by decide,
          show ¬ (26 : ℕ) = 53 by decide, show ¬ (26 : ℕ) = 34 by decide, zero_add, add_zero, F5N.toF_sub, F5N.toF_ofM]
        rw [← stmt_nullifier k]
      by_cases hb31 : b = 31
      · simp only [hb31, ↓reduceIte, show ¬ (31 : ℕ) = 56 by decide, show ¬ (31 : ℕ) = 26 by decide,
          show ¬ (31 : ℕ) = 53 by decide, show ¬ (31 : ℕ) = 34 by decide, zero_add, add_zero, F5N.toF_sub, F5N.toF_ofM]
        rw [← stmt_change k]
      by_cases hb53 : b = 53
      · simp only [hb53, ↓reduceIte, show ¬ (53 : ℕ) = 56 by decide, show ¬ (53 : ℕ) = 26 by decide,
          show ¬ (53 : ℕ) = 31 by decide, show ¬ (53 : ℕ) = 34 by decide, zero_add, add_zero, F5N.toF_sub, F5N.toF_ofM]
        rw [← stmt_nextRoot k]
      by_cases hb34 : b = 34
      · simp only [hb34, ↓reduceIte, show ¬ (34 : ℕ) = 56 by decide, show ¬ (34 : ℕ) = 26 by decide,
          show ¬ (34 : ℕ) = 31 by decide, show ¬ (34 : ℕ) = 53 by decide, zero_add, add_zero, F5N.toF_sub, F5N.toF_ofM]
        rw [← stmt_after1 k]
      simp [hb56, hb26, hb31, hb53, hb34, F5N.toF_zero]
    · simp only [hl11, ↓reduceIte]
      by_cases hb34 : 34 ≤ b ∧ b < 54
      · simp only [hb34, and_self, ↓reduceIte]
        have htb : ((5 : ℕ).testBit (b - 34) = true) ↔ (b - 34 = 0 ∨ b - 34 = 2) := by
          have : b - 34 < 20 := by omega
          interval_cases (b - 34) <;> decide
        by_cases h02 : b - 34 = 0 ∨ b - 34 = 2
        · simp only [h02, htb.mpr h02, ↓reduceIte]
          by_cases hl12 : l = 12
          · rcases h02 with h0 | h2
            · simp only [hl12, h0, ↓reduceIte, F5N.toF_sub, F5N.toF_ofM]; rw [← stmt_frontier0 k]
            · simp only [hl12, h2, show ¬ (2 : ℕ) = 0 by decide, ↓reduceIte, F5N.toF_sub, F5N.toF_ofM]; rw [← stmt_frontier2 k]
          · simp [hl12, F5N.toF_zero]
        · have htb' : (5 : ℕ).testBit (b - 34) = false := by
            cases hc : (5 : ℕ).testBit (b - 34) with
            | false => rfl
            | true => exact absurd (htb.mp hc) h02
          simp only [h02, htb', Bool.false_eq_true, ↓reduceIte]
          by_cases hl0 : l = 0
          · simp [hl0, F5N.toF_sub, F5N.toF_ofM, emptyRootN]
          · simp [hl0, F5N.toF_zero]
      · simp [hb34, F5N.toF_zero]
  · simp only [hi94, ↓reduceIte, ↓reduceDIte, Payment.scalar, htr, Bool.false_eq_true, false_and,
      or_false, true_and]
    have hass : Withdrawal.stmt.asset = (77 : M) := rfl
    have hamt : Withdrawal.stmt.amount = (700 : M) := rfl
    rw [hass, hamt]
    split_ifs <;> simp [F5N.toF_sub, F5N.toF_ofM, F5N.toF_zero]

/-! ### 6. Lanes 31..32: Computable `Payment.Pin3.helperAt` (139 edges) -/

def recOffN : List ℕ :=
  [0x7bdadee9, 0x3be856f4, 0x2bc8f149, 0x5ee51f40, 0x0472058a,
   0x35aff69e, 0x630ea046, 0x30f37b3c, 0x09bdd504, 0x520438da]

private theorem recOffN_cast (k : Fin 10) : (recOffN.getD k.val 0 : M) = recipientSaltOffset24 k := by
  fin_cases k <;> rfl

def edgeEnabledN (e : Edge) : Bool :=
  match e.kind with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => !((5 : ℕ).testBit e.level)
  | _ => (5 : ℕ).testBit e.level

private theorem edgeEnabledN_eq (i : Link3) :
    edgeEnabledN (Pin3.edge i) = Pin3.enabled Withdrawal.stmt i := by
  unfold edgeEnabledN Pin3.enabled
  have htr : Withdrawal.stmt.transfer = false := rfl
  have happ : Withdrawal.stmt.appendIndex = 5 := rfl
  rw [htr, happ]
  dsimp only
  cases (Pin3.edge i).kind <;> rfl

def edgeOffsetN (idx row_r k : ℕ) : ℕ :=
  if idx = 135 ∧ row_r = 492 then recOffN.getD (k % 10) 0
  else if idx = 136 ∧ row_r = 508 then recOffN.getD ((4 + k) % 10) 0
  else 0

theorem edgeOffsetN_toF (i : Link3) (e : Endpoint) (k : ℕ) :
    (F5N.ofM (edgeOffsetN i.val e.r k)).toF = Pin3.offset i e k := by
  unfold edgeOffsetN Pin3.offset
  split_ifs
  · rw [F5N.toF_ofM, recOffN_cast ⟨k % 10, Nat.mod_lt _ (by decide)⟩]
  · rw [F5N.toF_ofM, recOffN_cast ⟨(4 + k) % 10, Nat.mod_lt _ (by decide)⟩]
  · exact F5N.toF_zero

def patternEvalN (idx : ℕ) (e : Endpoint) (z0 : F5N) : F5N :=
  let cs : List F5N :=
    F5N.ofM (0x44000000 + idx) ::
      List.ofFn fun k : Fin e.width => F5N.add (stLit 0 (e.start + k.val)) (F5N.ofM (edgeOffsetN idx e.r k.val))
  F5N.horner cs z0

theorem patternEvalN_toF (i : Link3) (e : Endpoint) (z0 : F5N) :
    (patternEvalN i.val e z0).toF =
      (Pin3.pattern (fun c _ => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol c)) i e).eval z0.toF := by
  unfold patternEvalN Pin3.pattern Pin3.tag
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, F5N.horner, List.foldr_cons, F5N.toF_add,
    F5N.toF_mul, F5N.toF_ofM]
  refine congrArg (algebraMap M F ((0x44000000 + i.val : ℕ) : M) + z0.toF * ·) ?_
  rw [show (List.ofFn fun k : Fin e.width =>
      F5N.add (stLit 0 (e.start + k.val)) (F5N.ofM (edgeOffsetN i.val e.r k.val))).foldr
      (fun c acc => F5N.add c (F5N.mul z0 acc)) F5N.zero =
    F5N.horner (List.ofFn fun k : Fin e.width =>
      F5N.add (stLit 0 (e.start + k.val)) (F5N.ofM (edgeOffsetN i.val e.r k.val))) z0 from rfl]
  rw [F5N.toF_horner, List.length_ofFn]
  apply Finset.sum_congr rfl; intro k hk
  have hlt : k < e.width := Finset.mem_range.mp hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
    F5N.toF_add, edgeOffsetN_toF, stLit_toF]
  rfl

def atSlotValFold (selB : List (List F5N)) (patN : ℕ → Endpoint → F5N)
    (side : Edge → Endpoint) (slot : ℕ) (es : List Edge) (k : ℕ) (acc : F5N) : F5N :=
  (es.zipIdx k).foldl (fun (a : F5N) (p : Edge × ℕ) =>
    let ep := side p.1
    if ep.slot == slot then F5N.add a (F5N.mul (bucketAt selB ep.r) (patN p.2 ep)) else a) acc

def atSlotEnFold (selB : List (List F5N)) (enN : Edge → Bool)
    (side : Edge → Endpoint) (slot : ℕ) (es : List Edge) (acc : F5N) : F5N :=
  es.foldl (fun (a : F5N) (e : Edge) =>
    let ep := side e
    if ep.slot == slot then if enN e then F5N.add a (bucketAt selB ep.r) else a else a) acc

def atSlotN (side : Edge → Endpoint) (slot : ℕ) (z0 z1 : F5N) : F5N × F5N :=
  (F5N.sub z1 (atSlotValFold selBucketsLit (fun idx ep => patternEvalN idx ep z0) side slot Pin3.edges 0 F5N.zero),
   atSlotEnFold selBucketsLit edgeEnabledN side slot Pin3.edges F5N.zero)

private theorem edges_r_lt :
    Pin3.edges.all (fun e => decide (e.src.r < 1024) && decide (e.dst.r < 1024)) = true := by
  decide +kernel

private theorem atSlotValFold_aux (selB : List (List F5N)) (selF : ℕ → F)
    (hsel : ∀ r < 1024, (bucketAt selB r).toF = selF r)
    (patN : ℕ → Endpoint → F5N) (side : Edge → Endpoint) (slot : ℕ) :
    ∀ (es : List Edge) (k : ℕ) (acc : F5N),
      (∀ e ∈ es, (side e).r < 1024) →
      (atSlotValFold selB patN side slot es k acc).toF = acc.toF + ∑ i ∈ Finset.range es.length,
        let e := es.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e).slot = slot then selF (side e).r * (patN (k + i) (side e)).toF else 0 := by
  intro es
  induction es with
  | nil => intro k acc _; simp [atSlotValFold]
  | cons e rest ih =>
    intro k acc hr
    have hr0 : (side e).r < 1024 := hr e List.mem_cons_self
    have hr' : ∀ e' ∈ rest, (side e').r < 1024 := fun e' he' => hr e' (List.mem_cons_of_mem _ he')
    simp only [atSlotValFold, List.zipIdx_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    let acc1 : F5N :=
      if ((side e).slot == slot) = true then acc.add ((bucketAt selB (side e).r).mul (patN k (side e))) else acc
    have hnext := ih (k + 1) acc1 hr'
    unfold atSlotValFold at hnext
    dsimp only at hnext ⊢
    rw [hnext]
    dsimp only [acc1]
    have hshift1 : (∑ i ∈ Finset.range rest.length,
        let e' := rest.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e').slot = slot then selF (side e').r * (patN (k + 1 + i) (side e')).toF else 0) =
      ∑ i ∈ Finset.range rest.length,
        let e' := rest.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e').slot = slot then selF (side e').r * (patN (k + (i + 1)) (side e')).toF else 0 := by
      apply Finset.sum_congr rfl; intro i _
      have he : k + 1 + i = k + (i + 1) := by omega
      rw [he]
    rw [hshift1]
    by_cases hs : (side e).slot = slot
    · simp only [hs, beq_self_eq_true, ↓reduceIte, F5N.toF_add, F5N.toF_mul, hsel _ hr0]; ring
    · have hsf : ((side e).slot == slot) = false := beq_false_of_ne hs
      simp only [hs, hsf, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem atSlotEnFold_aux (selB : List (List F5N)) (selF : ℕ → F)
    (hsel : ∀ r < 1024, (bucketAt selB r).toF = selF r)
    (enN : Edge → Bool) (side : Edge → Endpoint) (slot : ℕ) :
    ∀ (es : List Edge) (acc : F5N),
      (∀ e ∈ es, (side e).r < 1024) →
      (atSlotEnFold selB enN side slot es acc).toF = acc.toF + ∑ i ∈ Finset.range es.length,
        let e := es.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e).slot = slot then if enN e then selF (side e).r else 0 else 0 := by
  intro es
  induction es with
  | nil => intro acc _; simp [atSlotEnFold]
  | cons e rest ih =>
    intro acc hr
    have hr0 : (side e).r < 1024 := hr e List.mem_cons_self
    have hr' : ∀ e' ∈ rest, (side e').r < 1024 := fun e' he' => hr e' (List.mem_cons_of_mem _ he')
    simp only [atSlotEnFold, List.foldl_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ]
    let acc1 : F5N :=
      if ((side e).slot == slot) = true then if enN e = true then acc.add (bucketAt selB (side e).r) else acc else acc
    have hnext := ih acc1 hr'
    unfold atSlotEnFold at hnext
    dsimp only at hnext ⊢
    rw [hnext]
    dsimp only [acc1]
    by_cases hs : (side e).slot = slot
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      cases enN e
      · simp
      · simp [F5N.toF_add, hsel _ hr0]; ring
    · have hsf : ((side e).slot == slot) = false := beq_false_of_ne hs
      simp only [hs, hsf, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem atSlot_range_bridge (xm : Fin 10 → F) (stmt : Payment.Statement) (ans : Fin 4 → Fin 30 → F)
    (z0 z1 : F) (side : Edge → Endpoint) (slot : ℕ)
    (f1 f2 : ℕ → F)
    (h1 : ∀ i : Link3, f1 i.val =
      if (side (Pin3.edge i)).slot = slot then
        Payment.selector xm (side (Pin3.edge i)).r *
          (Pin3.pattern (fun c _ => ans 0 (baseCol c)) i (side (Pin3.edge i))).eval z0
      else 0)
    (h2 : ∀ i : Link3, f2 i.val =
      if (side (Pin3.edge i)).slot = slot then
        if Pin3.enabled stmt i then Payment.selector xm (side (Pin3.edge i)).r else 0
      else 0) :
    let v := Pin3.atSlot stmt xm ans side slot (z0, z1)
    (z1 - ∑ i ∈ Finset.range 139, f1 i) = v.1 ∧ (∑ i ∈ Finset.range 139, f2 i) = v.2 := by
  unfold Pin3.atSlot
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  constructor
  · apply congrArg (z1 - ·); apply Finset.sum_congr rfl; intro i _; exact h1 i
  · apply Finset.sum_congr rfl; intro i _; exact h2 i

private theorem atSlotN_toF_gen (xm : Fin 10 → F)
    (patN : ℕ → Endpoint → F5N) (enN : Edge → Bool)
    (stmt : Payment.Statement) (ans : Fin 4 → Fin 30 → F) (z0 z1 : F5N)
    (hpat : ∀ (i : Link3) (e : Endpoint),
      (patN i.val e).toF = (Pin3.pattern (fun c _ => ans 0 (baseCol c)) i e).eval z0.toF)
    (hen : ∀ i : Link3, enN (Pin3.edge i) = Pin3.enabled stmt i)
    (es : List Edge) (hlen : es.length = 139)
    (hedge : ∀ i : Link3, es.getD i.val ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩ = Pin3.edge i)
    (side : Edge → Endpoint) (slot : ℕ)
    (u1 u2 : F5N)
    (hu1 : u1.toF = F5N.zero.toF + ∑ i ∈ Finset.range es.length,
        let e := es.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e).slot = slot then Payment.selector xm (side e).r * (patN (0 + i) (side e)).toF else 0)
    (hu2 : u2.toF = F5N.zero.toF + ∑ i ∈ Finset.range es.length,
        let e := es.getD i ⟨0, 0, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩
        if (side e).slot = slot then if enN e then Payment.selector xm (side e).r else 0 else 0) :
    let v := Pin3.atSlot stmt xm ans side slot (z0.toF, z1.toF)
    (F5N.sub z1 u1).toF = v.1 ∧ u2.toF = v.2 := by
  rw [F5N.toF_sub, hu1, hu2, F5N.toF_zero, zero_add, zero_add, hlen]
  refine atSlot_range_bridge xm stmt ans z0.toF z1.toF side slot _ _ ?_ ?_
  · intro i
    rw [hedge i]; dsimp only; rw [Nat.zero_add]
    by_cases hs : (side (Pin3.edge i)).slot = slot
    · simp only [hs, ↓reduceIte, hpat i]
    · simp only [hs, ↓reduceIte]
  · intro i
    rw [hedge i]; dsimp only; rw [hen i]

theorem atSlotN_toF (side : Edge → Endpoint) (hside : ∀ e ∈ Pin3.edges, (side e).r < 1024)
    (slot : ℕ) (z0 z1 : F5N) :
    let u := atSlotN side slot z0 z1
    let v := Pin3.atSlot Withdrawal.stmt (wAtt.w .masked) (fun b => wMsg.answers (Fin.castLE (by decide) b))
      side slot (z0.toF, z1.toF)
    u.1.toF = v.1 ∧ u.2.toF = v.2 :=
  atSlotN_toF_gen (wAtt.w .masked)
    (fun idx ep => patternEvalN idx ep z0) edgeEnabledN
    Withdrawal.stmt (fun b => wMsg.answers (Fin.castLE (by decide) b)) z0 z1
    (fun i e => patternEvalN_toF i e z0) edgeEnabledN_eq
    Pin3.edges Pin3.length_edges
    (fun i => by
      unfold Pin3.edge
      have hlen : i.val < Pin3.edges.length := by rw [Pin3.length_edges]; exact i.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some])
    side slot _ _
    (atSlotValFold_aux selBucketsLit (Payment.selector (wAtt.w .masked)) selLit_toF
      (fun idx ep => patternEvalN idx ep z0) side slot Pin3.edges 0 F5N.zero hside)
    (atSlotEnFold_aux selBucketsLit (Payment.selector (wAtt.w .masked)) selLit_toF
      edgeEnabledN side slot Pin3.edges F5N.zero hside)

def helperAtN (act z0 z1 h : F5N) : F5N :=
  let u := atSlotN Edge.src 0 z0 z1
  let v := atSlotN Edge.src 1 z0 z1
  let w := atSlotN Edge.dst 0 z0 z1
  let y := atSlotN Edge.dst 1 z0 z1
  let pd := F5N.mul u.1 v.1
  let cd := F5N.mul w.1 y.1
  let pn := F5N.add (F5N.mul u.2 v.1) (F5N.mul v.2 u.1)
  let cn := F5N.add (F5N.mul w.2 y.1) (F5N.mul y.2 w.1)
  F5N.mul act (F5N.mul (F5N.mul pd cd) (F5N.sub (F5N.mul pd (F5N.add (F5N.mul h cd) cn)) (F5N.mul cd pn)))

theorem helperAtN_toF (z0 z1 h : F5N) :
    (helperAtN activeAtN z0 z1 h).toF =
      Pin3.helperAt Withdrawal.stmt (wAtt.w .masked) (fun b => wMsg.answers (Fin.castLE (by decide) b))
        (z0.toF, z1.toF) h.toF := by
  have hsrc : ∀ e ∈ Pin3.edges, e.src.r < 1024 := fun e he => by
    have ha := List.all_eq_true.mp edges_r_lt e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
  have hdst : ∀ e ∈ Pin3.edges, e.dst.r < 1024 := fun e he => by
    have ha := List.all_eq_true.mp edges_r_lt e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.2
  have hu := atSlotN_toF Edge.src hsrc 0 z0 z1
  have hv := atSlotN_toF Edge.src hsrc 1 z0 z1
  have hw := atSlotN_toF Edge.dst hdst 0 z0 z1
  have hy := atSlotN_toF Edge.dst hdst 1 z0 z1
  unfold helperAtN Pin3.helperAt
  dsimp only at hu hv hw hy ⊢
  simp only [F5N.toF_mul, F5N.toF_add, F5N.toF_sub, activeAtN_toF, hu.1, hu.2, hv.1, hv.2, hw.1, hw.2, hy.1, hy.2]

/-! ### 7. Sparse support lists for `pin3PaymentN` and `withdrawal_semantic` -/

def payRows0 : List ℕ :=
  (List.range 57).map (fun b => 16 * b) ++ [1017, 1018, 1019]

def payRows1 : List ℕ :=
  (List.range 57).map (fun b => 16 * b + 12) ++ (List.range 24).map (fun l => 913 + 4 * l)

def payRows2 : List ℕ := [1008, 1010, 1012, 1014]

def payRows3 : List ℕ :=
  [44, 427, 507, 508, 555, 556, 560, 588, 592, 608, 624, 640, 656, 672,
   688, 704, 720, 736, 752, 768, 784, 800, 816, 832, 848, 859, 907, 1010]

def payRowsOf (g : ℕ) : List ℕ :=
  if g < 6 then payRows0
  else if g < 12 then payRows1
  else if g < 21 then payRows2
  else payRows3

private theorem payRows_meta :
    payRows0.Nodup ∧ payRows1.Nodup ∧ payRows2.Nodup ∧ payRows3.Nodup ∧
    payRows0.all (· < 1024) = true ∧ payRows1.all (· < 1024) = true ∧
    payRows2.all (· < 1024) = true ∧ payRows3.all (· < 1024) = true := by
  decide +kernel

private theorem payRows0_mem_mul16 (b : ℕ) (hb : b < 57) : 16 * b ∈ payRows0 := by
  unfold payRows0; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)

private theorem payRows1_mem_12 (b : ℕ) (hb : b < 57) : 16 * b + 12 ∈ payRows1 := by
  unfold payRows1; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)

private theorem payRows1_mem_path (l : ℕ) (hl : l < 24) : 913 + 4 * l ∈ payRows1 := by
  unfold payRows1; exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

private theorem payRows3_mem_dig (r : ℕ)
    (h : r ∈ [427, 507, 555, 859, 907, 556, 588, 44, 508, 1010] ∨
      (∃ b : Fin 20, b.val ≠ 0 ∧ b.val ≠ 2 ∧ r = 16 * (34 + b.val))) :
    r ∈ payRows3 := by
  rcases h with hm | ⟨b, h0, h2, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · fin_cases b <;> first | contradiction | decide

private theorem pin3PaymentN_zero_outside (g : Fin 24) (r : Fin 1024)
    (hnot : r.val ∉ payRowsOf g.val) (k : Fin 4) :
    pin3PaymentN r.val (4 * g.val + k.val) = F5N.zero := by
  have hk := k.isLt
  have hg := g.isLt
  unfold payRowsOf at hnot
  unfold pin3PaymentN
  by_cases h1019 : r.val = 1019
  · rw [ite_eq_left h1019]
    by_cases hg6 : g.val < 6
    · rw [ite_eq_left hg6] at hnot
      exact absurd (by rw [h1019]; unfold payRows0; simp) hnot
    · have hi1 : ¬ (4 * g.val + k.val = 14) := by omega
      have hi2 : ¬ (4 * g.val + k.val = 15) := by omega
      simp [hi1, hi2]
  rw [ite_eq_right h1019]
  by_cases hg6 : g.val < 6
  · rw [ite_eq_left hg6] at hnot
    rw [ite_eq_left (by omega : 4 * g.val + k.val < 24)]
    have h17 : r.val ≠ 1017 := fun h => hnot (by rw [h]; unfold payRows0; simp)
    have h18 : r.val ≠ 1018 := fun h => hnot (by rw [h]; unfold payRows0; simp)
    rw [ite_eq_right (by omega : ¬ (r.val = 1017 ∨ r.val = 1018))]
    by_cases hm16 : r.val % 16 = 0
    · rw [ite_eq_left hm16]
      have hge57 : 57 ≤ r.val / 16 := by
        by_contra hlt
        have hb : r.val / 16 < 57 := by omega
        have heq : r.val = 16 * (r.val / 16) := by omega
        exact hnot (heq ▸ payRows0_mem_mul16 (r.val / 16) hb)
      have hnf : sNodeB (r.val / 16) = false := by unfold sNodeB; simp; omega
      have hff : sFixedB (r.val / 16) = false := by unfold sFixedB; simp; omega
      have hntf : sNoteB (r.val / 16) = false := by unfold sNoteB; simp; omega
      have h0f : (r.val / 16 == 0) = false := beq_false_of_ne (by omega)
      have h25f : (r.val / 16 == 25) = false := beq_false_of_ne (by omega)
      simp [hnf, hff, hntf, h0f, h25f]
    · rw [ite_eq_right hm16]
  rw [ite_eq_right hg6] at hnot
  rw [ite_eq_right (by omega : ¬ 4 * g.val + k.val < 24)]
  by_cases hg12 : g.val < 12
  · rw [ite_eq_left hg12] at hnot
    rw [ite_eq_left (by omega : 4 * g.val + k.val < 48)]
    have h1 : ¬ (r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ sChunkN (r.val / 16) ≤ 4 * g.val + k.val - 24) := by
      rintro ⟨hb, hm, _⟩
      have heq : r.val = 16 * (r.val / 16) + 12 := by omega
      exact hnot (heq ▸ payRows1_mem_12 (r.val / 16) hb)
    have h2 : ¬ (57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1) := by
      rintro ⟨hlo, hhi, hm⟩
      have hl : (r.val - 913) / 4 < 24 := by omega
      have heq : r.val = 913 + 4 * ((r.val - 913) / 4) := by omega
      exact hnot (heq ▸ payRows1_mem_path _ hl)
    rw [ite_eq_right h1, ite_eq_right h2]
  rw [ite_eq_right hg12] at hnot
  rw [ite_eq_right (by omega : ¬ 4 * g.val + k.val < 48)]
  by_cases hg21 : g.val < 21
  · rw [ite_eq_left hg21] at hnot
    rw [ite_eq_left (by omega : 4 * g.val + k.val < 84)]
    have h1 : ¬ (r.val = 1008 ∨ r.val = 1010 ∨ r.val = 1012) := by
      rintro (h | h | h) <;> exact hnot (by rw [h]; unfold payRows2; simp)
    have h2 : r.val ≠ 1014 := fun h => hnot (by rw [h]; unfold payRows2; simp)
    rw [ite_eq_right h1, ite_eq_right h2]
  rw [ite_eq_right hg21] at hnot
  rw [ite_eq_right (by omega : ¬ 4 * g.val + k.val < 84)]
  by_cases hi94 : 4 * g.val + k.val < 94
  · rw [ite_eq_left hi94]
    by_cases hl11 : r.val % 16 = 11
    · rw [ite_eq_left hl11]
      have h56 : r.val / 16 ≠ 56 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 907 := (by omega); rw [he]; simp)))
      have h26 : r.val / 16 ≠ 26 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 427 := (by omega); rw [he]; simp)))
      have h31 : r.val / 16 ≠ 31 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 507 := (by omega); rw [he]; simp)))
      have h53 : r.val / 16 ≠ 53 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 859 := (by omega); rw [he]; simp)))
      have h34 : r.val / 16 ≠ 34 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 555 := (by omega); rw [he]; simp)))
      simp [h56, h26, h31, h53, h34]
    · rw [ite_eq_right hl11]
      by_cases hb34 : 34 ≤ r.val / 16 ∧ r.val / 16 < 54
      · rw [ite_eq_left hb34]
        by_cases h02 : r.val / 16 - 34 = 0 ∨ r.val / 16 - 34 = 2
        · rw [ite_eq_left h02]
          have h12 : r.val % 16 ≠ 12 := fun h => by
            rcases h02 with h0 | h2
            · exact hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 556 := (by omega); rw [he]; simp)))
            · exact hnot (payRows3_mem_dig r.val (Or.inl (by have he : r.val = 588 := (by omega); rw [he]; simp)))
          rw [ite_eq_right h12]
        · rw [ite_eq_right h02]
          have h0 : r.val % 16 ≠ 0 := fun h => by
            apply hnot
            refine payRows3_mem_dig r.val (Or.inr ⟨⟨r.val / 16 - 34, by omega⟩, ?_, ?_, ?_⟩)
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
          rw [ite_eq_right h0]
      · rw [ite_eq_right hb34]
  · rw [ite_eq_right hi94]
    have h44 : r.val ≠ 44 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by rw [h]; simp)))
    have h508 : r.val ≠ 508 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by rw [h]; simp)))
    have h1010 : r.val ≠ 1010 := fun h => hnot (payRows3_mem_dig r.val (Or.inl (by rw [h]; simp)))
    simp [h44, h508, h1010]

private theorem payLane_toF_gen (rs : List ℕ) (g : ℕ) (sel : ℕ → F)
    (payN : ℕ → ℕ → F5N) (payF : ℕ → ℕ → F)
    (hlist : (listDotSel rs (fun r => pack4N (payN r) g)).toF =
      ∑ r : Fin 1024, sel r.val * (pack4N (payN r.val) g).toF)
    (heq : ∀ r i, (payN r i).toF = payF r i) :
    (listDotSel rs (fun r => pack4N (payN r) g)).toF =
      ∑ r : Fin 1024, sel r.val * Payment.pack (payF r.val) g := by
  rw [hlist]
  apply Finset.sum_congr rfl; intro r _
  rw [pack4N_toF]
  refine congrArg (sel r.val * ·) ?_
  unfold Payment.pack
  apply Finset.sum_congr rfl; intro k _
  exact congrArg ((AdjoinRoot.root quintic) ^ k.val * ·) (heq r.val (4 * g + k.val))

private theorem payLane_toF (g : Fin 24) :
    (listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)).toF =
      ∑ r : Fin 1024, Payment.selector (wAtt.w .masked) r.val *
        Payment.pack (Pin3.payment Withdrawal.stmt r.val
          (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
          (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
          (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))) g.val := by
  have hnd : (payRowsOf g.val).Nodup := by
    unfold payRowsOf; split_ifs
    · exact payRows_meta.1
    · exact payRows_meta.2.1
    · exact payRows_meta.2.2.1
    · exact payRows_meta.2.2.2.1
  have hlt : ∀ r ∈ payRowsOf g.val, r < 1024 := fun r hr => by
    unfold payRowsOf at hr; split_ifs at hr
    · exact of_decide_eq_true (List.all_eq_true.mp payRows_meta.2.2.2.2.1 r hr)
    · exact of_decide_eq_true (List.all_eq_true.mp payRows_meta.2.2.2.2.2.1 r hr)
    · exact of_decide_eq_true (List.all_eq_true.mp payRows_meta.2.2.2.2.2.2.1 r hr)
    · exact of_decide_eq_true (List.all_eq_true.mp payRows_meta.2.2.2.2.2.2.2 r hr)
  have hzero : ∀ r : Fin 1024, r.val ∉ payRowsOf g.val → (pack4N (pin3PaymentN r.val) g.val).toF = 0 := fun r hr => by
    rw [pack4N_toF]; unfold Payment.pack
    apply Finset.sum_eq_zero; intro k _
    dsimp only
    rw [pin3PaymentN_zero_outside g r hr k, F5N.toF_zero, mul_zero]
  exact payLane_toF_gen (payRowsOf g.val) g.val (Payment.selector (wAtt.w .masked))
    pin3PaymentN
    (fun r => Pin3.payment Withdrawal.stmt r
      (fun k => wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
      (fun k => wMsg.answers (Fin.castLE (by decide) (1 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩))
      (fun k => wMsg.answers (Fin.castLE (by decide) (2 : Fin 4)) (baseCol ⟨k % 27, Nat.mod_lt _ (by decide)⟩)))
    (listDotSel_toF (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val) hnd hlt hzero)
    pin3PaymentN_toF

def atPointListN (act : F5N) : List F5N :=
  p24LanesN ++
  (List.ofFn fun g : Fin 24 => listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)) ++
  [helperAtN act (coinF5N 2) (coinF5N 5) (ans0Lit.getD 27 F5N.zero),
   helperAtN act (coinF5N 8) (coinF5N 11) (ans0Lit.getD 28 F5N.zero)]

theorem atPointListN_len (act : F5N) : (atPointListN act).length = 33 := by
  unfold atPointListN p24LanesN p24LanesGen
  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]

theorem atPointListN_toF (j : Fin 33) :
    ((atPointListN activeAtN).getD j.val F5N.zero).toF =
      Pin3.atPoint Withdrawal.stmt (wAtt.w .copy) (wAtt.w .masked)
        (fun b => wMsg.answers (Fin.castLE (by decide) b)) j := by
  have hp24_len : p24LanesN.length = 7 := by unfold p24LanesN p24LanesGen; simp
  have hpay_len : (List.ofFn fun g : Fin 24 =>
      listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)).length = 24 :=
    List.length_ofFn
  unfold atPointListN Pin3.atPoint
  by_cases h7 : j.val < 7
  · have hlt31 : j.val < (p24LanesN ++ List.ofFn fun g : Fin 24 =>
        listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)).length := by
      rw [List.length_append, hp24_len, hpay_len]; omega
    have hlt7 : j.val < p24LanesN.length := by rw [hp24_len]; exact h7
    simp only [h7, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt31, List.getElem?_append_left hlt7]
    exact p24LanesN_toF ⟨j.val, h7⟩
  simp only [h7, ↓reduceIte]
  by_cases h31 : j.val < 31
  · have hlt31 : j.val < (p24LanesN ++ List.ofFn fun g : Fin 24 =>
        listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)).length := by
      rw [List.length_append, hp24_len, hpay_len]; omega
    simp only [h31, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt31,
      List.getElem?_append_right (show p24LanesN.length ≤ j.val by omega), hp24_len,
      List.getElem?_ofFn, show j.val - 7 < 24 by omega, ↓reduceDIte, Option.getD_some]
    exact payLane_toF ⟨j.val - 7, by omega⟩
  simp only [h31, ↓reduceIte]
  have hcp : wAtt.w .copy = (((coinF5N 2).toF, (coinF5N 5).toF), ((coinF5N 8).toF, (coinF5N 11).toF)) := by
    rw [w_copy withdrawalLeaves]
    simp only [coinF5N_toF]; rfl
  rw [hcp]
  have hge31 : (p24LanesN ++ List.ofFn fun g : Fin 24 =>
      listDotSel (payRowsOf g.val) (fun r => pack4N (pin3PaymentN r) g.val)).length ≤ j.val := by
    rw [List.length_append, hp24_len, hpay_len]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge31,
    List.length_append, hp24_len, hpay_len]
  by_cases heq : j.val = 31
  · simp only [heq, ↓reduceIte, show 31 - (7 + 24) = 0 by decide, List.getElem?_cons_zero,
      Option.getD_some, helperAtN_toF]
    have ha : (ans0Lit.getD 27 F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) 27 :=
      ansLit_toF 0 27
    rw [← List.getD_eq_getElem?_getD, ha]
  · have hj32 : j.val = 32 := by have := j.isLt; omega
    simp only [hj32, show ¬ (32 : ℕ) = 31 by decide, ↓reduceIte, show 32 - (7 + 24) = 1 by decide,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, helperAtN_toF]
    have ha : (ans0Lit.getD 28 F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) 28 :=
      ansLit_toF 0 28
    rw [← List.getD_eq_getElem?_getD, ha]

def terminalAtN : F5N :=
  let act := activeAtN
  let eqVal := F5N.prodList (List.ofFn fun i : Fin 10 =>
    F5N.add (F5N.mul (F5N.sub F5N.one (wEqN i)) (F5N.sub F5N.one (wMaskedN i)))
      (F5N.mul (wEqN i) (wMaskedN i)))
  let comp := F5N.horner (atPointListN act) (coinF5N 14)
  let mu := coinF5N 47
  let mu2 := F5N.mul mu mu
  let eta := coinF5N 50
  F5N.add (ans3Lit.getD 29 F5N.zero)
    (F5N.mul eta
      (F5N.add (F5N.mul eqVal comp)
        (F5N.mul (F5N.add mu (F5N.mul mu2 (F5N.sub F5N.one act)))
          (F5N.add (ans0Lit.getD 27 F5N.zero) (F5N.mul mu2 (ans0Lit.getD 28 F5N.zero))))))

end SemanticProofs

private theorem sem_endpoint_check : runningSemN = terminalAtN := by decide +kernel

theorem withdrawal_semantic :
    Chain (fun i => (wMsg.semantic i).val) (wAtt.w .masked) wMsg.total
      (terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
        Record.excluded wAtt.w wMsg.answers) := by
  have hch := IOP.Sequential.boundaries
    (fun j : Fin 10 => Sequential.sem (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .masked j.val))
    (wAtt.w .masked) wMsg.total
  have hend : IOP.Sequential.running
      (fun j : Fin 10 => Sequential.sem (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .masked j.val))
      (wAtt.w .masked) wMsg.total 10 =
      terminal v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
        Record.excluded wAtt.w wMsg.answers := by
    rw [running_sem_eq 10 le_rfl]
    change runningSemN.toF = _
    rw [sem_endpoint_check]
    unfold terminal terminalAtN Payment.Pin3.completeAir Pin3.terminalAt
    dsimp only
    have hcomp : (Polynomial.ofFn 33 (Pin3.atPoint pay.toStatement (wAtt.w .copy) (wAtt.w .masked)
        (fun i => wMsg.answers (Fin.castLE (by decide) i)))).eval (show F from wAtt.w .theta) =
        (F5N.horner (atPointListN activeAtN) (coinF5N 14)).toF := by
      rw [w_theta withdrawalLeaves, ← coinF5N_toF 14, F5N.toF_horner, atPointListN_len,
        Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.eval_monomial, atPointListN_toF j]
    have heqP : (∏ i : Fin 10, ((1 - (wAtt.w .equality : Fin 10 → F) i) * (1 - (wAtt.w .masked : Fin 10 → F) i) +
        (wAtt.w .equality : Fin 10 → F) i * (wAtt.w .masked : Fin 10 → F) i)) =
        (F5N.prodList (List.ofFn fun i : Fin 10 =>
          F5N.add (F5N.mul (F5N.sub F5N.one (wEqN i)) (F5N.sub F5N.one (wMaskedN i)))
            (F5N.mul (wEqN i) (wMaskedN i)))).toF := by
      rw [← F5N.toF_prod_fin]
      apply Finset.prod_congr rfl; intro i _
      rw [w_equality withdrawalLeaves i, w_masked withdrawalLeaves i]
      simp only [wEqN, wMaskedN, F5N.toF_add, F5N.toF_mul, F5N.toF_sub, F5N.toF_one, coinF5N_toF]
    have ha3 : (ans3Lit.getD 29 F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) (3 : Fin 4)) 29 :=
      ansLit_toF 3 29
    have ha07 : (ans0Lit.getD 27 F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) 27 :=
      ansLit_toF 0 27
    have ha08 : (ans0Lit.getD 28 F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) (0 : Fin 4)) 28 :=
      ansLit_toF 0 28
    have hmu : (wAtt.w .mu : F) = (coinF5N 47).toF := by rw [w_mu withdrawalLeaves, ← coinF5N_toF 47]
    have heta : (wAtt.w .eta : F) = (coinF5N 50).toF := by rw [w_eta withdrawalLeaves, ← coinF5N_toF 50]
    rw [hcomp, heqP, hmu, heta, ← activeAtN_toF, ← ha3, ← ha07, ← ha08]
    simp only [F5N.toF_add, F5N.toF_mul, F5N.toF_sub, F5N.toF_one]
    ring
  rw [← hend]
  exact hch

#print axioms withdrawal_semantic
end V2Model.Model5.Replay
