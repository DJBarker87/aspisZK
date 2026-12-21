import d1replay.Geometry
import d1replay.Bytes
import d1replay.Field
import d1replay.LastWeight
import d1replay.Terminal

/-!
# Shared replay assembly lemmas for Aspis V2 PIN-4 / D1

Bridges concrete computable data (bytes, digests, `F5`/`G10` values, binary-doubling geometry
points, scan-ordered 21-tuples, Merkle layers, openings) to the formal model verifier predicates
`Run.Recorded`, `Run.Online.readCoins`, `traceScanTuple`, `Run.Nodes`, `OrderedAccept`, and
`V2.Campaign.Pin3.accepts`.
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Geom V2.Sound.GeomDec V2.Sound.Concrete V2.Cost V2.Cost2
open V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

attribute [local irreducible] Record.excluded Partial.outside Partial.scan

/-! ### Part 1: Fast byte-list to `packed` equivalence -/

def checkPackedBytes (bs : List UInt8) (n : ℕ) : Bool :=
  (List.range bs.length).all fun i =>
    bs[i]?.getD 0 == (n / 2 ^ (8 * i)).toUInt8

theorem eq_packed_of_check (bs : List UInt8) (len n : ℕ)
    (hlen : bs.length = len) (h : checkPackedBytes bs n = true) :
    bs = (D1Inst.T.packed len n).data := by
  apply List.ext_getElem
  · rw [hlen, (D1Inst.T.packed len n).size]
  · intro i hi1 hi2
    have hmem : i ∈ List.range bs.length := List.mem_range.mpr hi1
    have hall := List.all_eq_true.mp h i hmem
    simp only [beq_iff_eq, List.getElem?_eq_getElem hi1, Option.getD_some] at hall
    rw [hall, packed_getElem len n i (by omega), Nat.shiftRight_eq_div_pow]

theorem blob_data_cat {a b : ℕ} (x : D1Inst.T.Blob a) (y : D1Inst.T.Blob b) :
    (D1Inst.T.cat x y).data = x.data ++ y.data := rfl

theorem packed_split (m n x lo hi : ℕ)
    (hlo : x % 2 ^ (8 * m) = lo) (hhi : (x / 2 ^ (8 * m)) % 2 ^ (8 * n) = hi) :
    (D1Inst.T.packed (m + n) x).data =
      (D1Inst.T.packed m lo).data ++ (D1Inst.T.packed n hi).data := by
  symm
  refine packed_append m n lo hi x ?_
  rw [← hlo, ← hhi, Nat.mod_mod, Nat.mod_mod,
    show 8 * (m + n) = 8 * m + 8 * n by omega, pow_add, mul_comm _ (2 ^ (8 * m))]
  exact Nat.mod_mul.symm

theorem packed_append_k {m n k x y z : ℕ}
    (hk : m + n = k)
    (hz : x % 2 ^ (8 * m) + (y % 2 ^ (8 * n)) * 2 ^ (8 * m) = z % 2 ^ (8 * k)) :
    (D1Inst.T.packed m x).data ++ (D1Inst.T.packed n y).data = (D1Inst.T.packed k z).data := by
  subst hk; exact packed_append m n x y z hz

theorem packed_append_head {m n k x y z : ℕ} {rest : Bytes}
    (hk : m + n = k)
    (hz : x % 2 ^ (8 * m) + (y % 2 ^ (8 * n)) * 2 ^ (8 * m) = z % 2 ^ (8 * k)) :
    (D1Inst.T.packed m x).data ++ ((D1Inst.T.packed n y).data ++ rest) =
      (D1Inst.T.packed k z).data ++ rest := by
  rw [← List.append_assoc, packed_append_k hk hz]

theorem packed_split_k {m n k x lo hi : ℕ}
    (hk : m + n = k) (hlo : x % 2 ^ (8 * m) = lo) (hhi : (x / 2 ^ (8 * m)) % 2 ^ (8 * n) = hi) :
    (D1Inst.T.packed k x).data =
      (D1Inst.T.packed m lo).data ++ (D1Inst.T.packed n hi).data := by
  subst hk; exact packed_split m n x lo hi hlo hhi

theorem packed_split_head {m n k x lo hi : ℕ} {rest : Bytes}
    (hk : m + n = k) (hlo : x % 2 ^ (8 * m) = lo) (hhi : (x / 2 ^ (8 * m)) % 2 ^ (8 * n) = hi) :
    (D1Inst.T.packed k x).data ++ rest =
      (D1Inst.T.packed m lo).data ++ ((D1Inst.T.packed n hi).data ++ rest) := by
  rw [packed_split_k hk hlo hhi, List.append_assoc]

theorem packed_split_snd_end {a b m n k x lo hi : ℕ}
    (hk : m + n = k) (hlo : x % 2 ^ (8 * m) = lo) (hhi : (x / 2 ^ (8 * m)) % 2 ^ (8 * n) = hi) :
    (D1Inst.T.packed a b).data ++ (D1Inst.T.packed k x).data =
      (D1Inst.T.packed a b).data ++ ((D1Inst.T.packed m lo).data ++ (D1Inst.T.packed n hi).data) := by
  rw [packed_split_k hk hlo hhi]

theorem packed_split_snd {a b m n k x lo hi : ℕ} {rest : Bytes}
    (hk : m + n = k) (hlo : x % 2 ^ (8 * m) = lo) (hhi : (x / 2 ^ (8 * m)) % 2 ^ (8 * n) = hi) :
    (D1Inst.T.packed a b).data ++ ((D1Inst.T.packed k x).data ++ rest) =
      (D1Inst.T.packed a b).data ++
        ((D1Inst.T.packed m lo).data ++ ((D1Inst.T.packed n hi).data ++ rest)) := by
  rw [packed_split_head hk hlo hhi]

/-! ### Part 2: Geometry point equalities from `Geometry.lean`'s `factored` proofs -/

theorem fibrePt_of_factored (i : Line₁) {x y : ℕ}
    (h : V2.ZK.Honest.Trial.Domain.factored (Exchange.line i).val = point x y) :
    fibrePt i = ((x : M), (y : M)) := by
  rw [fibrePt_eq_factored, h]; rfl

theorem lineX_of_factored (v : Line₂) {a b : ℕ}
    (h : V2.ZK.Honest.Trial.Domain.factored (Exchange.line (v, 0)).val = point a b) :
    lineX v = 2 * (a : M) ^ 2 - 1 := by
  unfold lineX yNode
  rw [fibrePt_of_factored (v, 0) h]

theorem lineY_of_factored (v : Line₂) {c d : ℕ}
    (h : V2.ZK.Honest.Trial.Domain.factored (Exchange.line (v, 3)).val = point c d) :
    lineY v = 2 * (c : M) ^ 2 - 1 := by
  unfold lineY yNode
  rw [fibrePt_of_factored (v, 3) h]

theorem lineZ_of_lineX (v : Line₂) {lx : M} (h : lineX v = lx) :
    lineZ v = 2 * lx ^ 2 - 1 := by
  unfold lineZ; rw [h]

theorem zNode_of_lineZ (v : Line₂) {lz : M} (h : lineZ v = lz) :
    zNode v = 2 * lz ^ 2 - 1 := by
  unfold zNode; rw [h]

/-! ### Part 3: Coin reduction, OOD exclusion, and 3-block scan -/

theorem reduce_v2EquivF_comp (d : RO.Digest) :
    RO.reduce v2EquivF_comp d = (f5OfBaseP (d.val % p ^ 5)).toF := by
  unfold RO.reduce v2EquivF_comp
  simp only [Equiv.trans_apply, finCongr_apply, f5EquivFin, f5EquivF, Equiv.coe_fn_mk]
  change (f5OfBaseP (d.val % RO.orderF)).toF = (f5OfBaseP (d.val % p ^ 5)).toF
  rw [orderF_eq_p5]

theorem not_mem_excluded_of_c1_ne_zero (a : F5) (h : a.c1 ≠ 0) :
    a.toF ∉ Record.excluded := by
  intro hm
  unfold Record.excluded at hm
  rw [Finset.mem_image] at hm
  obtain ⟨m, _, heq⟩ := hm
  have heq' : (F5.ofM m).toF = a.toF := (f5_ofM_toF m).trans heq
  have h1 := congrArg F5.c1 (F5.toF_injective heq')
  exact h h1.symm

theorem outside_zero_eq_poly {X Y : Type} (s : Finset Y) (g : X → Y) {n : ℕ}
    {f : Fin (n + 1) → Option X} {d : X} {y : Y}
    (h0 : f 0 = some d) (hg : g d = y) (hnot : y ∉ s) :
    Partial.outside s g (n + 1) f = some ⟨y, hnot⟩ := by
  unfold Partial.outside
  rw [h0]
  simp only [Option.bind_eq_bind, Option.bind_some, hg]
  rw [dite_eq_right hnot]

theorem outside_zero_eq {f : Fin 16 → Option RO.Digest} {d : RO.Digest} {a : F5}
    (h0 : f 0 = some d) (hred : RO.reduce v2EquivF_comp d = a.toF) (hc1 : a.c1 ≠ 0) :
    Partial.outside Record.excluded (RO.reduce v2EquivF_comp) 16 f =
      some ⟨a.toF, not_mem_excluded_of_c1_ne_zero a hc1⟩ :=
  outside_zero_eq_poly Record.excluded (RO.reduce v2EquivF_comp) h0 hred
    (not_mem_excluded_of_c1_ne_zero a hc1)

/-- Computable extraction of one `Line₁` from a 256-bit digest at 32-bit lane `k : Fin 8`. -/
def unpackWord (u : RO.Digest) (k : Fin 8) : Line₁ :=
  let w := (u.val / (2 ^ 32) ^ k.val) % 2 ^ 21
  (⟨w / 4, by omega⟩, ⟨w % 4, by omega⟩)

private theorem sum_base_u32 (f : Fin 8 → Fin (2 ^ 32)) :
    ∀ (k : ℕ) (hk : k < 8),
      ((∑ i : Fin 8, (f i).val * (2 ^ 32) ^ i.val) / (2 ^ 32) ^ k) % 2 ^ 32 = (f ⟨k, hk⟩).val := by
  intro k hk
  have h232pos : 0 < 2 ^ 32 := by norm_num
  have hsplit : ∑ i : Fin 8, (f i).val * (2 ^ 32) ^ i.val =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < k), (f i).val * (2 ^ 32) ^ i.val) +
      (f ⟨k, hk⟩).val * (2 ^ 32) ^ k +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => k < i.val), (f i).val * (2 ^ 32) ^ i.val) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 8 => i.val < k)
      (fun i => (f i).val * (2 ^ 32) ^ i.val)).symm
    have h2 : Finset.univ.filter (fun i : Fin 8 => ¬ i.val < k) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 8 => k < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin 8) ∉ Finset.univ.filter (fun i : Fin 8 => k < i.val) := by simp
    rw [h1, h2, Finset.sum_insert hnotmem, add_assoc]
  have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < k), (f i).val * (2 ^ 32) ^ i.val < (2 ^ 32) ^ k := by
    have hsum_le : ∀ (m : ℕ), m ≤ 8 →
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < m), (f i).val * (2 ^ 32) ^ i.val < (2 ^ 32) ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hfset : Finset.univ.filter (fun i : Fin 8 => i.val < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin 8 => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnm : (⟨m, by omega⟩ : Fin 8) ∉ Finset.univ.filter (fun i : Fin 8 => i.val < m) := by simp
        rw [hfset, Finset.sum_insert hnm]
        dsimp only
        have hlt1 := ih (by omega)
        have hlt2 : (f ⟨m, by omega⟩).val ≤ 2 ^ 32 - 1 := Nat.le_pred_of_lt (f _).isLt
        have hmul : (f ⟨m, by omega⟩).val * (2 ^ 32) ^ m ≤ (2 ^ 32 - 1) * (2 ^ 32) ^ m :=
          Nat.mul_le_mul_right _ hlt2
        have hpow : (2 ^ 32) ^ (m + 1) = (2 ^ 32 - 1) * (2 ^ 32) ^ m + (2 ^ 32) ^ m := by
          rw [pow_succ', Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h232pos)]
        omega
    exact hsum_le k (by omega)
  have hdvd : (2 ^ 32) ^ (k + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => k < i.val), (f i).val * (2 ^ 32) ^ i.val := by
    apply Finset.dvd_sum
    intro i hi
    have hki : k + 1 ≤ i.val := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 ^ 32) hki) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hsplit, hq]
  have hpow : (2 ^ 32) ^ (k + 1) = (2 ^ 32) ^ k * 2 ^ 32 := by rw [pow_succ]
  rw [hpow, show (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < k), (f i).val * (2 ^ 32) ^ i.val) +
      (f ⟨k, hk⟩).val * (2 ^ 32) ^ k + (2 ^ 32) ^ k * 2 ^ 32 * q =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.val < k), (f i).val * (2 ^ 32) ^ i.val) +
      (2 ^ 32) ^ k * ((f ⟨k, hk⟩).val + 2 ^ 32 * q) by ring]
  rw [Nat.add_mul_div_left _ _ (pow_pos h232pos k), Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f _).isLt]

private theorem unpackWord_eq (u : RO.Digest) (k : Fin 8) :
    (Exchange.word.symm ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm u k)).1 =
      unpackWord u k := by
  let u' : Fin ((2 ^ 32) ^ 8) := u
  set f : Fin 8 → Fin (2 ^ 32) := (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm u'
  have hu : u' = finFunctionFinEquiv (m := 2 ^ 32) (n := 8) f :=
    ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).apply_symm_apply u').symm
  have hu_val : u.val = ∑ i : Fin 8, (f i).val * (2 ^ 32) ^ i.val := by
    change u'.val = _
    rw [hu, finFunctionFinEquiv_apply]
  have hw0 : (f k).val = (u.val / (2 ^ 32) ^ k.val) % 2 ^ 32 := by
    rw [hu_val, sum_base_u32 f k.val k.isLt]
  have hmod : (f k).val % 2 ^ 21 = (u.val / (2 ^ 32) ^ k.val) % 2 ^ 21 := by
    rw [hw0]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 11, by norm_num⟩
  have hline : (Exchange.line (Exchange.word.symm (f k)).1).val = (f k).val % 2 ^ 21 := by
    have hlow := Exchange.low (Exchange.word.symm (f k))
    rw [Equiv.apply_symm_apply] at hlow
    exact hlow.symm
  have hline' : ((Exchange.word.symm (f k)).1.2.val + 4 * (Exchange.word.symm (f k)).1.1.val) =
      (u.val / (2 ^ 32) ^ k.val) % 2 ^ 21 := by
    rw [← hmod, ← hline]
    simp [Exchange.line, finProdFinEquiv]
  have hs := (Exchange.word.symm (f k)).1.2.isLt
  unfold unpackWord
  change (Exchange.word.symm (f k)).1 = _
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

theorem partial_unpack_eq {f : Fin 8 → Option RO.Digest} {i : Fin 64} {u : RO.Digest}
    (hf : f ⟨i.val / 8, by have := i.isLt; omega⟩ = some u) :
    Partial.unpack f i = some (unpackWord u ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩) := by
  unfold Partial.unpack
  dsimp only
  have hfst : ((finProdFinEquiv (m := 8) (n := 8)).symm i).1 = ⟨i.val / 8, by have := i.isLt; omega⟩ := rfl
  have hsnd : ((finProdFinEquiv (m := 8) (n := 8)).symm i).2 = ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ := rfl
  rw [hfst, hsnd, hf]
  exact congrArg some (unpackWord_eq u _)

/-- Computable 3-block ordered scan on 24 unpacked lines from 3 digests. -/
def scanLines3 (d0 d1 d2 : RO.Digest) : List Line₁ :=
  let lineAt (idx : ℕ) : Line₁ :=
    let d := if idx < 8 then d0 else if idx < 16 then d1 else d2
    unpackWord d ⟨idx % 8, Nat.mod_lt _ (by decide)⟩
  (List.range 24).foldl (fun acc idx =>
    if acc.length = 21 then acc
    else
      let u := lineAt idx
      if u ∈ acc then acc else acc ++ [u]) []

private theorem partialScanOrdered_done :
    ∀ (m : ℕ) (x : Fin m → Option Line₁) (acc : List Line₁),
      acc.length = 21 → partialScanOrdered m x acc = some acc
  | 0, _, _, _ => rfl
  | m + 1, x, acc, h => by unfold partialScanOrdered; rw [ite_eq_left h]

private theorem partialScanOrdered_prefix :
    ∀ (m n : ℕ) (hmn : m ≤ n) (x : Fin n → Option Line₁) (y : Fin m → Option Line₁)
      (acc ls : List Line₁),
      (∀ i : Fin m, x ⟨i.val, by omega⟩ = y i) →
      partialScanOrdered m y acc = some ls →
      ls.length = 21 →
      partialScanOrdered n x acc = some ls
  | 0, n, _, x, _, acc, ls, _, hok, hlen => by
    unfold partialScanOrdered at hok
    obtain rfl := Option.some.inj hok
    exact partialScanOrdered_done n x acc hlen
  | m + 1, 0, hmn, _, _, _, _, _, _, _ => by omega
  | m + 1, n + 1, hmn, x, y, acc, ls, hagree, hok, hlen => by
    unfold partialScanOrdered at hok ⊢
    by_cases ha : acc.length = 21
    · rw [ite_eq_left ha] at hok ⊢; exact hok
    · rw [ite_eq_right ha] at hok ⊢
      have h0 : x 0 = y 0 := hagree 0
      rw [h0]
      cases hy : y 0 with
      | none => simp [hy] at hok
      | some u =>
        simp only [hy, Option.bind_eq_bind, Option.bind_some] at hok ⊢
        exact partialScanOrdered_prefix m n (by omega) (Fin.tail x) (Fin.tail y) _ ls
          (fun i => hagree i.succ) hok hlen

private theorem foldl_range_step (f : ℕ → Line₁) :
    ∀ (m start : ℕ) (acc : List Line₁),
      partialScanOrdered m (fun i : Fin m => some (f (start + i.val))) acc =
        some ((List.range' start m).foldl (fun a idx =>
          if a.length = 21 then a
          else if f idx ∈ a then a else a ++ [f idx]) acc) := by
  intro m
  induction m with
  | zero => intro start acc; rfl
  | succ m ih =>
    intro start acc
    rw [List.range'_succ, List.foldl_cons]
    unfold partialScanOrdered
    by_cases ha : acc.length = 21
    · rw [ite_eq_left ha, ite_eq_left ha]
      have hconst : ∀ (l : List ℕ) (a : List Line₁), a.length = 21 →
          l.foldl (fun a idx => if a.length = 21 then a else if f idx ∈ a then a else a ++ [f idx]) a = a := by
        intro l
        induction l with
        | nil => intro a _; rfl
        | cons x xs ihl =>
          intro a ha'
          rw [List.foldl_cons, ite_eq_left ha']
          exact ihl a ha'
      rw [hconst _ acc ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
      simp only [Fin.val_zero, Nat.add_zero, Option.bind_eq_bind, Option.bind_some]
      have htail : Fin.tail (fun i : Fin (m + 1) => some (f (start + i.val))) =
          fun i : Fin m => some (f ((start + 1) + i.val)) := by
        funext i; simp only [Fin.tail, Fin.val_succ]; congr 2; omega
      rw [htail]
      by_cases hm : f start ∈ acc
      · rw [ite_eq_left hm, ite_eq_left hm]; exact ih (start + 1) acc
      · rw [ite_eq_right hm, ite_eq_right hm]; exact ih (start + 1) (acc ++ [f start])

theorem scan_3blocks {f : Fin 8 → Option RO.Digest} {d0 d1 d2 : RO.Digest}
    (h0 : f 0 = some d0) (h1 : f 1 = some d1) (h2 : f 2 = some d2)
    (hlen : (scanLines3 d0 d1 d2).length = 21)
    (hnd : (scanLines3 d0 d1 d2).Nodup) :
    let ls := scanLines3 d0 d1 d2
    partialScanOrdered 64 (Partial.unpack f) [] = some ls ∧
    Partial.scan 64 (Partial.unpack f) ∅ = some ls.toFinset ∧
    ls.toFinset.card = 21 := by
  intro ls
  let lineAt (idx : ℕ) : Line₁ :=
    let d := if idx < 8 then d0 else if idx < 16 then d1 else d2
    unpackWord d ⟨idx % 8, Nat.mod_lt _ (by decide)⟩
  let y : Fin 24 → Option Line₁ := fun i => some (lineAt (0 + i.val))
  have hagree : ∀ i : Fin 24, Partial.unpack f ⟨i.val, by omega⟩ = y i := by
    intro i
    dsimp only [y, lineAt]
    have h0i : 0 + i.val = i.val := Nat.zero_add i.val
    rw [h0i]
    by_cases h8 : i.val < 8
    · have hd : (⟨i.val / 8, by omega⟩ : Fin 8) = 0 := Fin.ext (by dsimp; omega)
      rw [partial_unpack_eq (by rw [hd]; exact h0), ite_eq_left h8]
    · by_cases h16 : i.val < 16
      · have hd : (⟨i.val / 8, by omega⟩ : Fin 8) = 1 := Fin.ext (by dsimp; omega)
        rw [partial_unpack_eq (by rw [hd]; exact h1), ite_eq_right h8, ite_eq_left h16]
      · have hd : (⟨i.val / 8, by omega⟩ : Fin 8) = 2 := Fin.ext (by dsimp; omega)
        rw [partial_unpack_eq (by rw [hd]; exact h2), ite_eq_right h8, ite_eq_right h16]
  have h24 : partialScanOrdered 24 y [] = some ls := by
    have h := foldl_range_step lineAt 24 0 []
    rw [show List.range' 0 24 = List.range 24 by decide] at h
    exact h
  have h64 : partialScanOrdered 64 (Partial.unpack f) [] = some ls :=
    partialScanOrdered_prefix 24 64 (by decide) (Partial.unpack f) y [] ls hagree h24 hlen
  have hscan : Partial.scan 64 (Partial.unpack f) ∅ = some ls.toFinset := by
    have h := partialScanOrdered_to_scan 64 (Partial.unpack f) [] ls List.nodup_nil h64
    have h1 : @List.toFinset Line₁ (Classical.decEq Line₁) [] = ∅ := by ext x; simp
    have h2 : @List.toFinset Line₁ (Classical.decEq Line₁) ls = ls.toFinset := by ext x; simp
    rw [h1, h2] at h
    exact h
  have hcard : ls.toFinset.card = 21 := (List.toFinset_card_of_nodup hnd).trans hlen
  exact ⟨h64, hscan, hcard⟩

theorem traceScanTuple_of_partial {Q : ℕ} {e : Fin orderF ≃ F} {t : Exchange.Trace} {pos : Fin Q}
    {ls : List Line₁} (hps : partialScanOrdered 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) [] = some ls)
    (hlen : ls.length = 21) :
    traceScanTuple e t pos = some (fun i : Fin 21 => ls[i.val]'(by omega)) := by
  unfold traceScanTuple
  rw [hps]
  simp only [hlen, ↓reduceDIte]

/-! ### Part 4: `readStream` uniqueness and `readCoins` extraction -/

theorem readStream_unique {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (pos : Fin Q)
    (i : Test) {v₁ v₂ : Fin (v2 e i).count → (v2 e i).Y}
    (h₁ : readStream e t pos i v₁) (h₂ : readStream e t pos i v₂) : v₁ = v₂ := by
  cases i
  case ood =>
    funext k
    exact Option.some.inj ((h₁ k).symm.trans (h₂ k))
  case queries =>
    funext k
    change Fin 1 at k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst hk
    exact Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
  all_goals
    funext k
    obtain ⟨y₁, hp₁, hr₁⟩ := h₁ k
    obtain ⟨y₂, hp₂, hr₂⟩ := h₂ k
    have hy : y₁ = y₂ := Option.some.inj (hp₁.symm.trans hp₂)
    rw [← hr₁, ← hr₂, hy]

theorem issued_eq_some {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D Record.excluded)) (t : Exchange.Trace)
    {l : List (Fin Q)} (log : Recorded t e l) (i : Test)
    (v : Fin (v2 e i).count → (v2 e i).Y)
    (h : readStream e t (script log i 0).pos i v) :
    Online.issued e D packing t log i = some (packing i v) := by
  unfold Online.issued
  have hex : ∃ w, readStream e t (script log i 0).pos i w := ⟨v, h⟩
  rw [dite_eq_left hex]
  congr 1
  exact congrArg (packing i) (readStream_unique e t _ i hex.choose_spec h)

theorem readCoins_nonRound_eq {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
    (packing : Packing (v2 e) (Game D Record.excluded)) (t : Exchange.Trace)
    {l : List (Fin Q)} (log : Recorded t e l) (i : Test)
    (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    (v : Fin (v2 e i).count → (v2 e i).Y)
    (h : readStream e t (script log i 0).pos i v) :
    Online.readCoins e D packing t log i = some (packing i v) := by
  have heq : Online.readCoins e D packing t log i = Online.issued e D packing t log i := by
    cases i <;> first | contradiction | rfl
  rw [heq]
  exact issued_eq_some e D packing t log i v h

theorem collect_eq_some {n : ℕ} (e : Fin orderF ≃ F) (v : Fin n → Option RO.Digest)
    (d : Fin n → RO.Digest) (h : ∀ i, v i = some (d i)) :
    Online.collect e v = some (fun i => RO.reduce e (d i)) := by
  unfold Online.collect
  have hsome : ∀ i, (v i).isSome := fun i => by rw [h i]; rfl
  rw [dite_eq_left hsome]
  congr 1; funext i
  simp [h i]

/-! ### Part 5: `Run.Nodes` reindexing (erasing `enumSet`) -/

theorem active_reindex (u : Locations) (e : Fin 21 ≃ Fin 21) (n : ℕ) :
    Run.active (fun j => u (e j)) n = Run.active u n := by
  unfold Run.active
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨k, hk⟩ => ⟨e.symm k, by simp [hk]⟩⟩

theorem siblings_reindex (u : Locations) (e : Fin 21 ≃ Fin 21) (a : Layers) :
    Run.siblings (fun j => u (e j)) a = Run.siblings u a := by
  unfold Run.siblings
  apply congrArg (fun f => (List.range 21).flatMap f)
  funext n
  rw [active_reindex u e n]

theorem merge_reindex {t : Exchange.Trace} {u : Locations} {data : Fin 21 → Bytes}
    {root : RO.Digest} {a : Layers} (e : Fin 21 ≃ Fin 21)
    (h : Run.Merge t u data root a) :
    Run.Merge t (fun j => u (e j)) (fun j => data (e j)) root a where
  range j := h.range (e j)
  leaves j := h.leaves (e j)
  parents n hn i hi := h.parents n hn i (by rwa [active_reindex] at hi)
  top := h.top

/-- Build `Leaves Bytes` directly from `ord : Fin 21 → Line₁` and proof bytes `x`. -/
noncomputable def leavesOfOrd (x : Bytes) (ord : Fin 21 → Line₁) : Leaves Bytes where
  first i := if h : ∃ j : Fin 21, ord j = i then (openingsAt x h.choose).1 else []
  second i := if h : ∃ j : Fin 21, ord j = i then (openingsAt x h.choose).2.1 else []
  folded v := if h : ∃ j : Fin 21, (ord j).1 = v then (openingsAt x h.choose).2.2 else []

theorem leavesOfOrd_at (x : Bytes) (ord : Fin 21 → Line₁)
    (hinj1 : Function.Injective ord)
    (hinj2 : Function.Injective (fun j => (ord j).1)) (j : Fin 21) :
    (leavesOfOrd x ord).first (ord j) = (openingsAt x j).1 ∧
    (leavesOfOrd x ord).second (ord j) = (openingsAt x j).2.1 ∧
    (leavesOfOrd x ord).folded (ord j).1 = (openingsAt x j).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leavesOfOrd; dsimp only
    have hex : ∃ k : Fin 21, ord k = ord j := ⟨j, rfl⟩
    rw [dite_eq_left hex, hinj1 hex.choose_spec]
  · unfold leavesOfOrd; dsimp only
    have hex : ∃ k : Fin 21, ord k = ord j := ⟨j, rfl⟩
    rw [dite_eq_left hex, hinj1 hex.choose_spec]
  · unfold leavesOfOrd; dsimp only
    have hex : ∃ k : Fin 21, (ord k).1 = (ord j).1 := ⟨j, rfl⟩
    rw [dite_eq_left hex, hinj2 hex.choose_spec]

/-- Assemble `∃ perm c₁ c₂ v, Run.Nodes v2Geometry t a x perm c₁ c₂ v` completely in `ord` order,
eliminating `enumSet` via `perm := (order (a.w .queries)).trans e_ord.symm`. -/
theorem nodes_of_ord {Q : ℕ} {t : Exchange.Trace} {a : Attempt v2Geometry Q}
    {x : Bytes} {ord : Fin 21 → Line₁} {c₁ c₂ v : Layers}
    (hset : (a.w .queries : Sample).val = (Finset.univ.image ord))
    (hinj1 : Function.Injective ord)
    (hinj2 : Function.Injective (fun j => (ord j).1))
    (hleaves : a.leaves = leavesOfOrd x ord)
    (hm1 : Run.Merge t (fun k => (Exchange.line (ord k)).val) (fun k => (openingsAt x k).1)
      (a.script .copy 0).root c₁)
    (hm2 : Run.Merge t (fun k => (Exchange.line (ord k)).val) (fun k => (openingsAt x k).2.1)
      (a.script .theta 0).root c₂)
    (hmf : Run.Merge t (fun k => (ord k).1.val) (fun k => (openingsAt x k).2.2)
      (a.script .fold₁ 0).root v)
    (hroots : octets (a.script .copy 0).root = slice x 16 32 ∧
      octets (a.script .theta 0).root = slice x 73 32 ∧
      octets (a.script .fold₁ 0).root = slice x 10120 32)
    (hslots : Run.area x 32440 347 (Run.siblings (fun k => (Exchange.line (ord k)).val) c₁) ∧
      Run.area x 43544 347 (Run.siblings (fun k => (Exchange.line (ord k)).val) c₂) ∧
      Run.area x 54648 307 (Run.siblings (fun k => (ord k).1.val) v))
    (hhints : Run.hints x ord) :
    ∃ perm c₁' c₂' v', Run.Nodes v2Geometry t a x perm c₁' c₂' v' := by
  let e_ord : Fin 21 ≃ ↥(a.w .queries : Sample).val :=
    Equiv.ofBijective (fun k : Fin 21 => ⟨ord k, by rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun k₁ k₂ h => hinj1 (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
        rw [hset, Finset.mem_image] at hu
        obtain ⟨k, _, rfl⟩ := hu
        exact ⟨k, rfl⟩⟩
  let perm : Fin 21 ≃ Fin 21 := (IOP.order (a.w .queries)).trans e_ord.symm
  have hix : ∀ j : Fin 21, IOP.index v2Geometry Record.excluded a.w j = ord (perm j) := by
    intro j
    have h1 : e_ord (perm j) = IOP.order (a.w .queries) j := by
      simp [perm]
    exact (congrArg Subtype.val h1).symm
  have hloc : Run.loc v2Geometry a = fun j => (Exchange.line (ord (perm j))).val := by
    funext j; unfold Run.loc; rw [hix j]
  have hfloc : Run.foldedLoc v2Geometry a = fun j => (ord (perm j)).1.val := by
    funext j; unfold Run.foldedLoc; rw [hix j]
  have hrow : Run.rowIndex v2Geometry a perm = ord := by
    funext j; unfold Run.rowIndex; rw [hix (perm.symm j), perm.apply_symm_apply]
  refine ⟨perm, c₁, c₂, v, ?_, ?_, ?_, ?_, hroots, ?_, ?_⟩
  · intro j
    dsimp only
    rw [hix j, hleaves]
    obtain ⟨h1, h2, h3⟩ := leavesOfOrd_at x ord hinj1 hinj2 (perm j)
    rw [h1, h2, h3]
  · rw [hloc]; exact merge_reindex perm hm1
  · rw [hloc]; exact merge_reindex perm hm2
  · rw [hfloc]; exact merge_reindex perm hmf
  · rw [hloc, hfloc]
    have hs1 := siblings_reindex (fun k => (Exchange.line (ord k)).val) perm c₁
    have hs2 := siblings_reindex (fun k => (Exchange.line (ord k)).val) perm c₂
    have hs3 := siblings_reindex (fun k => (ord k).1.val) perm v
    rw [hs1, hs2, hs3]
    exact hslots
  · rw [hrow]; exact hhints

/-! ### Part 6: Per-query opening (`left = 0` and `rightValue = rv`) in `G10` -/

theorem decodeFAt_eq (bs : Bytes) (off : ℕ) (a : F5)
    (h0 : (Exchange.Payload.word bs off : M) = a.c0)
    (h1 : (Exchange.Payload.word bs (off + 4) : M) = a.c1)
    (h2 : (Exchange.Payload.word bs (off + 8) : M) = a.c2)
    (h3 : (Exchange.Payload.word bs (off + 12) : M) = a.c3)
    (h4 : (Exchange.Payload.word bs (off + 16) : M) = a.c4) :
    Geom.decodeFAt bs off = a.toF := by
  rw [← decodeF5M_toF]
  congr 1
  cases a
  simp only [decodeF5M, CostM.bind_val, decodeM31M_val]
  rw [h0, h1, h2, h3, h4]
  rfl

theorem decodeGAt_eq (bs : Bytes) (off : ℕ) (z : G10)
    (hlo : Geom.decodeFAt bs off = z.lo.toF)
    (hhi : Geom.decodeFAt bs (off + 20) = z.hi.toF) :
    Geom.decodeGAt bs off = z.toG := by
  rw [← decodeG10M_toG]
  congr 1
  cases z
  simp only [decodeG10M, CostM.bind_val]
  exact congrArg₂ G10.mk
    (F5.toF_injective ((decodeF5M_toF bs off).trans hlo))
    (F5.toF_injective ((decodeF5M_toF bs (off + 20)).trans hhi))

/-- Prove `left = 0` and `rightValue = rv.toG` for one queried fibre `u = ord j`. -/
theorem opening_left_right_G10
    (T : Messages M F G) (leaves : Leaves Bytes) (w : Coins v2Geometry Record.excluded)
    (u : Line₁) (g : Fin 29 → G10) (a0 a1 : G10)
    (xu yu invX invY lx ly lz invLX invLY invLZ : M)
    (cols : Lane → Fin 30 → F5) (flds : Lane → G10) (rv : G10)
    (hg : ∀ k : Fin 29, (w .affineBatch : Coeff G) k = (g k).toG)
    (ha0 : (w .fold₀ : G) = a0.toG)
    (ha1 : (w .fold₁ : G) = a1.toG)
    (hpt : fibrePt u = (xu, yu)) (hx : xu * invX = 1) (hy : yu * invY = 1)
    (hlx : lineX u.1 = lx) (hly : lineY u.1 = ly) (hlz : lineZ u.1 = lz)
    (hix : lx * invLX = 1) (hiy : ly * invLY = 1) (hiz : lz * invLZ = 1)
    (hraw : ∀ (s : Lane) (c : Col), rawWord leaves (u, s) c = (cols s c).toF)
    (hfld : ∀ (s : Lane), v2ScaledLayout.fold u.1 (leaves.folded u.1) s = (flds s).toG)
    (hleft :
      let b (s : Lane) := batchG10 g (cols s)
      let phi := rawFoldPhiG10 invX invY (b 0) (b 1) (b 2) (b 3)
      gEval [phi 0, phi 1, phi 2, phi 3] a0 = flds u.2)
    (hright :
      let inv := inv1G10 invLX invLY invLZ (flds 0) (flds 1) (flds 2) (flds 3)
      gEval [inv 0, inv 1, inv 2, inv 3] a1 = rv) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w u = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w u = rv.toG := by
  have hb (s : Lane) : rawBword leaves w (u, s) = (batchG10 g (cols s)).toG := by
    unfold rawBword
    have hg' : (w .affineBatch : Coeff G) = fun k => (g k).toG := funext hg
    have hc' : (fun c : Col => eHom (rawWord leaves (u, s) c)) = fun c => algebraMap F G (cols s c).toF :=
      funext fun c => by rw [hraw s c]
    rw [hg', hc', ← batchG10_toG]
  have hU (k : Lane) :
      IOP.U v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w k u =
        (rawFoldPhiG10 invX invY (batchG10 g (cols 0)) (batchG10 g (cols 1))
          (batchG10 g (cols 2)) (batchG10 g (cols 3)) k).toG := by
    rw [v2ScaledLayout_U_eq_raw_phi]
    have hfun : (fun s => rawBword leaves w (u, s)) = fun s => (batchG10 g (cols s)).toG := funext hb
    rw [hfun]
    exact rawFoldPhiG10_toG u xu yu invX invY hpt hx hy (fun s => batchG10 g (cols s)) k
  have hV (k : Lane) :
      IOP.Vchan v2Geometry (scaledFill v2ScaledLayout T leaves) k u.1 =
        (inv1G10 invLX invLY invLZ (flds 0) (flds 1) (flds 2) (flds 3) k).toG := by
    unfold IOP.Vchan IOP.channels
    have hfun : (fun s => (scaledFill v2ScaledLayout T leaves).V (u.1, s)) =
        fun s => (flds s).toG := funext hfld
    rw [hfun]
    exact inv1G10_toG u.1 lx ly lz invLX invLY invLZ hlx hly hlz hix hiy hiz flds k
  refine ⟨?_, ?_⟩
  · unfold IOP.left
    rw [ha0, mix_eq_gEval _ a0 u _ hU]
    change (gEval _ a0).toG - v2ScaledLayout.fold u.1 (leaves.folded u.1) u.2 = 0
    rw [hfld u.2, hleft, sub_self]
  · unfold IOP.rightValue
    rw [ha1, mix_eq_gEval _ a1 u.1 _ hV, hright]

/-! ### Part 7: `MerkleEntry`, `keySig` non-Merkle separation, and O(N) sorted injectivity -/

inductive MerkleEntry where
  | branch (l r d : RO.Digest)
  | leaf546 (x : Bytes) (hlen : x.length = 546) (h0 : x[0]? = some 0x10) (d : RO.Digest)
  | leaf194 (x : Bytes) (hlen : x.length = 194) (h0 : x[0]? = some 0x10) (d : RO.Digest)

def MerkleEntry.toPair : MerkleEntry → Bytes × RO.Digest
  | .branch l r d => (Exchange.branch l r, d)
  | .leaf546 x _ _ d => (x, d)
  | .leaf194 x _ _ d => (x, d)

theorem isMerkleShape_branch (l r : RO.Digest) : isMerkleShape (Exchange.branch l r) := by
  left
  refine ⟨?_, ?_⟩
  · simp [Exchange.branch, octets]
  · simp [Exchange.branch]

theorem MerkleEntry.isMerkleShape_toPair (e : MerkleEntry) : isMerkleShape e.toPair.1 := by
  cases e with
  | branch l r d => exact isMerkleShape_branch l r
  | leaf546 x hlen h0 d => exact Or.inr ⟨Or.inr hlen, h0⟩
  | leaf194 x hlen h0 d => exact Or.inr ⟨Or.inl hlen, h0⟩

theorem not_merkle_of_keySig {x y : Bytes} (hm : isMerkleShape x)
    (h1 : (keySig y).1 ≠ 66 ∨ (keySig y).2.1 ≠ 0x52)
    (h2 : ((keySig y).1 ≠ 194 ∧ (keySig y).1 ≠ 546) ∨ (keySig y).2.1 ≠ 0x10) : x ≠ y := by
  refine not_merkle_of_ne hm ⟨?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr fun h0 => h (by simp [keySig, h0])
  · rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr fun h0 => h (by simp [keySig, h0])

/-- O(N) injectivity certificate via a sorted index ordering `ord` with left inverse `rank`. -/
theorem injective_of_sorted_nat {N : ℕ} (f : Fin N → ℕ) (ord rank : Fin N → Fin N)
    (hinv : ∀ i : Fin N, ord (rank i) = i)
    (hmono : ∀ k : Fin (N - 1), f (ord ⟨k.val, by omega⟩) < f (ord ⟨k.val + 1, by omega⟩)) :
    Function.Injective f := by
  have hlt : ∀ (a b : Fin N), a.val < b.val → f (ord a) < f (ord b) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    induction d generalizing b with
    | zero =>
      have hb : b = ⟨a.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by omega)
      rw [hb]
      exact hmono ⟨a.val, by have := b.isLt; omega⟩
    | succ d ih =>
      have hmid : a.val < a.val + 1 + d := by omega
      have h1 := ih ⟨a.val + 1 + d, by have := b.isLt; omega⟩ hmid (by dsimp; omega)
      have h2 := hmono ⟨a.val + 1 + d, by have := b.isLt; omega⟩
      have hb : b = ⟨(a.val + 1 + d) + 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb]
      exact lt_trans h1 h2
  intro i j hij
  by_contra hne
  have hne' : rank i ≠ rank j := fun h => hne (by rw [← hinv i, ← hinv j, h])
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt' | hgt'
  · have := hlt (rank i) (rank j) hlt'
    rw [hinv i, hinv j, hij] at this
    exact lt_irrefl _ this
  · have := hlt (rank j) (rank i) hgt'
    rw [hinv i, hinv j, hij] at this
    exact lt_irrefl _ this

/-- Pack `keySig x` into a single `Nat` (base 256 for the 9 bytes + shifted length) for O(N) sorting. -/
def keySigNat (x : Bytes) : ℕ :=
  let s := keySig x
  s.1 * 2 ^ 72 +
  s.2.1.toNat * 2 ^ 64 + s.2.2.1.toNat * 2 ^ 56 + s.2.2.2.1.toNat * 2 ^ 48 +
  s.2.2.2.2.1.toNat * 2 ^ 40 + s.2.2.2.2.2.1.toNat * 2 ^ 32 +
  s.2.2.2.2.2.2.1.toNat * 2 ^ 24 + s.2.2.2.2.2.2.2.1.toNat * 2 ^ 16 +
  s.2.2.2.2.2.2.2.2.1.toNat * 2 ^ 8 + s.2.2.2.2.2.2.2.2.2.toNat

theorem key_ne_of_sigNat_ne {x y : Bytes} (h : keySigNat x ≠ keySigNat y) : x ≠ y :=
  fun eq => h (congrArg keySigNat eq)

private theorem keySig_byte_lt (b : UInt8) : b.toNat < 256 := UInt8.toNat_lt b

private theorem keySigNat_div_72 (x : Bytes) : keySigNat x / 2 ^ 72 = (keySig x).1 := by
  unfold keySigNat
  dsimp only
  set s := keySig x
  have h0 := keySig_byte_lt s.2.1
  have h1 := keySig_byte_lt s.2.2.1
  have h2 := keySig_byte_lt s.2.2.2.1
  have h3 := keySig_byte_lt s.2.2.2.2.1
  have h4 := keySig_byte_lt s.2.2.2.2.2.1
  have h5 := keySig_byte_lt s.2.2.2.2.2.2.1
  have h6 := keySig_byte_lt s.2.2.2.2.2.2.2.1
  have h7 := keySig_byte_lt s.2.2.2.2.2.2.2.2.1
  have h8 := keySig_byte_lt s.2.2.2.2.2.2.2.2.2
  omega

private theorem keySigNat_b0 (x : Bytes) : (keySigNat x / 2 ^ 64) % 256 = (keySig x).2.1.toNat := by
  unfold keySigNat
  dsimp only
  set s := keySig x
  have h0 := keySig_byte_lt s.2.1
  have h1 := keySig_byte_lt s.2.2.1
  have h2 := keySig_byte_lt s.2.2.2.1
  have h3 := keySig_byte_lt s.2.2.2.2.1
  have h4 := keySig_byte_lt s.2.2.2.2.2.1
  have h5 := keySig_byte_lt s.2.2.2.2.2.2.1
  have h6 := keySig_byte_lt s.2.2.2.2.2.2.2.1
  have h7 := keySig_byte_lt s.2.2.2.2.2.2.2.2.1
  have h8 := keySig_byte_lt s.2.2.2.2.2.2.2.2.2
  omega

theorem not_merkle_of_keySigNat {x y : Bytes} (hm : isMerkleShape x)
    (h1 : keySigNat y / 2 ^ 72 ≠ 66 ∨ (keySigNat y / 2 ^ 64) % 256 ≠ 0x52)
    (h2 : (keySigNat y / 2 ^ 72 ≠ 194 ∧ keySigNat y / 2 ^ 72 ≠ 546) ∨ (keySigNat y / 2 ^ 64) % 256 ≠ 0x10) :
    x ≠ y := by
  rw [keySigNat_div_72, keySigNat_b0] at h1 h2
  refine not_merkle_of_keySig hm ?_ ?_
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr fun heq => h (by rw [heq]; rfl)
  · rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr fun heq => h (by rw [heq]; rfl)

theorem keySigNat_octets_short (d : Digest) (s : Bytes) (hs : s.length ≤ 4) :
    keySigNat (octets d ++ s) =
      (32 + s.length) * 2 ^ 72 +
      (d.val % 256) * 2 ^ 64 + ((d.val / 256) % 256) * 2 ^ 56 +
      ((d.val / 65536) % 256) * 2 ^ 48 + ((d.val / 16777216) % 256) * 2 ^ 40 +
      (s[0]?.getD 0).toNat * 2 ^ 32 + (s[1]?.getD 0).toNat * 2 ^ 24 +
      (s[2]?.getD 0).toNat * 2 ^ 16 + (s[3]?.getD 0).toNat * 2 ^ 8 + 0 := by
  unfold keySigNat keySig
  have hlen : (octets d ++ s).length = 32 + s.length := by rw [List.length_append, octets_len]
  have hlt (k : ℕ) (hk : k < 32) : (octets d ++ s)[k]? = some (d.val / 2 ^ (8 * k)).toUInt8 := by
    rw [List.getElem?_append_left (by rw [octets_len]; exact hk), octets_getElem? d k hk]
  have hge (k : ℕ) : (octets d ++ s)[32 + k]? = s[k]? := by
    rw [List.getElem?_append_right (by rw [octets_len]; omega), octets_len, Nat.add_sub_cancel_left]
  have h88 : (octets d ++ s)[88]? = none := List.getElem?_eq_none (by rw [hlen]; omega)
  simp only [hlen, hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide),
    hge 0, hge 1, hge 2, hge 3, h88, Option.getD_some, Option.getD_none, toNat_toUInt8,
    Nat.mul_zero, pow_zero, Nat.div_one, show (0 : UInt8).toNat = 0 from rfl]
  rfl

theorem keySigNat_octets_frame (d : Digest) (f : Bytes) (n : ℕ) (b0 b1 b2 b3 b56 : UInt8)
    (hlen : f.length = n) (h0 : f[0]?.getD 0 = b0) (h1 : f[1]?.getD 0 = b1)
    (h2 : f[2]?.getD 0 = b2) (h3 : f[3]?.getD 0 = b3) (h56 : f[56]?.getD 0 = b56) :
    keySigNat (octets d ++ f) =
      (32 + n) * 2 ^ 72 +
      (d.val % 256) * 2 ^ 64 + ((d.val / 256) % 256) * 2 ^ 56 +
      ((d.val / 65536) % 256) * 2 ^ 48 + ((d.val / 16777216) % 256) * 2 ^ 40 +
      b0.toNat * 2 ^ 32 + b1.toNat * 2 ^ 24 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 8 + b56.toNat := by
  unfold keySigNat keySig
  have hl : (octets d ++ f).length = 32 + n := by rw [List.length_append, octets_len, hlen]
  have hlt (k : ℕ) (hk : k < 32) : (octets d ++ f)[k]? = some (d.val / 2 ^ (8 * k)).toUInt8 := by
    rw [List.getElem?_append_left (by rw [octets_len]; exact hk), octets_getElem? d k hk]
  have hge (k : ℕ) : (octets d ++ f)[32 + k]? = f[k]? := by
    rw [List.getElem?_append_right (by rw [octets_len]; omega), octets_len, Nat.add_sub_cancel_left]
  simp only [hl, hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide),
    hge 0, hge 1, hge 2, hge 3, hge 56, h0, h1, h2, h3, h56, Option.getD_some, toNat_toUInt8,
    Nat.mul_zero, pow_zero, Nat.div_one]
  rfl

theorem keySigNat_reseed (d : Digest) :
    keySigNat (reseed ++ octets d) =
      66 * 2 ^ 72 +
      85 * 2 ^ 64 + 78 * 2 ^ 56 + 80 * 2 ^ 48 + 82 * 2 ^ 40 +
      51 * 2 ^ 32 + 2 * 2 ^ 24 + (d.val % 256) * 2 ^ 16 +
      ((d.val / 256) % 256) * 2 ^ 8 + 0 := by
  unfold keySigNat keySig
  have hrlen : reseed.length = 34 := by decide
  have hl : (reseed ++ octets d).length = 66 := by rw [List.length_append, hrlen, octets_len]
  have hlt (k : ℕ) (hk : k < 34) : (reseed ++ octets d)[k]? = reseed[k]? :=
    List.getElem?_append_left (by rw [hrlen]; exact hk)
  have hge (k : ℕ) (hk : k < 32) : (reseed ++ octets d)[34 + k]? = some (d.val / 2 ^ (8 * k)).toUInt8 := by
    rw [List.getElem?_append_right (by rw [hrlen]; omega), hrlen, Nat.add_sub_cancel_left,
      octets_getElem? d k hk]
  have h88 : (reseed ++ octets d)[88]? = none := List.getElem?_eq_none (by rw [hl]; omega)
  have hr0 : (reseed[0]?.getD 0).toNat = 85 := by decide
  have hr1 : (reseed[1]?.getD 0).toNat = 78 := by decide
  have hr2 : (reseed[2]?.getD 0).toNat = 80 := by decide
  have hr3 : (reseed[3]?.getD 0).toNat = 82 := by decide
  have hr32 : (reseed[32]?.getD 0).toNat = 51 := by decide
  have hr33 : (reseed[33]?.getD 0).toNat = 2 := by decide
  simp only [hl, hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide),
    hlt 32 (by decide), hlt 33 (by decide), hge 0 (by decide), hge 1 (by decide), h88,
    hr0, hr1, hr2, hr3, hr32, hr33, Option.getD_some, Option.getD_none, toNat_toUInt8,
    Nat.mul_zero, pow_zero, Nat.div_one, show (0 : UInt8).toNat = 0 from rfl]
  rfl

theorem keySigNat_init (stmt : Bytes) (r : Digest) (hlen : stmt.length = 2037)
    (b14 : UInt8) (hb14 : stmt[14]?.getD 0 = b14) :
    keySigNat (header ++ stmt ++ octets r) =
      2143 * 2 ^ 72 +
      85 * 2 ^ 64 + 78 * 2 ^ 56 + 80 * 2 ^ 48 + 82 * 2 ^ 40 +
      84 * 2 ^ 32 + 73 * 2 ^ 24 + 67 * 2 ^ 16 + 58 * 2 ^ 8 + b14.toNat := by
  unfold keySigNat keySig
  have hhlen : header.length = 74 := by decide
  have hl : (header ++ stmt ++ octets r).length = 2143 := by
    rw [List.length_append, List.length_append, hhlen, hlen, octets_len]
  have hlt (k : ℕ) (hk : k < 74) : (header ++ stmt ++ octets r)[k]? = header[k]? := by
    rw [List.append_assoc, List.getElem?_append_left (by rw [hhlen]; exact hk)]
  have h88 : (header ++ stmt ++ octets r)[88]? = stmt[14]? := by
    rw [List.append_assoc, List.getElem?_append_right (by rw [hhlen]; omega), hhlen,
      show 88 - 74 = 14 by decide, List.getElem?_append_left (by rw [hlen]; decide)]
  have hh0 : (header[0]?.getD 0).toNat = 85 := by decide
  have hh1 : (header[1]?.getD 0).toNat = 78 := by decide
  have hh2 : (header[2]?.getD 0).toNat = 80 := by decide
  have hh3 : (header[3]?.getD 0).toNat = 82 := by decide
  have hh32 : (header[32]?.getD 0).toNat = 84 := by decide
  have hh33 : (header[33]?.getD 0).toNat = 73 := by decide
  have hh34 : (header[34]?.getD 0).toNat = 67 := by decide
  have hh35 : (header[35]?.getD 0).toNat = 58 := by decide
  simp only [hl, hlt 0 (by decide), hlt 1 (by decide), hlt 2 (by decide), hlt 3 (by decide),
    hlt 32 (by decide), hlt 33 (by decide), hlt 34 (by decide), hlt 35 (by decide), h88,
    hh0, hh1, hh2, hh3, hh32, hh33, hh34, hh35, hb14]

theorem leaf_of_546 (a b : Bytes) (ha : a.length = 512) (hb : b.length = 32) :
    Exchange.leaf ([0x10, 0x71] ++ a ++ b) :=
  Or.inl ⟨by simp [ha, hb], rfl⟩

theorem leaf_of_194_f1 (a b : Bytes) (ha : a.length = 160) (hb : b.length = 32) :
    Exchange.leaf ([0x10, 0xf1] ++ a ++ b) :=
  Or.inr ⟨by simp [ha, hb], Or.inl rfl⟩

theorem leaf_of_194_72 (a b : Bytes) (ha : a.length = 160) (hb : b.length = 32) :
    Exchange.leaf ([0x10, 0x72] ++ a ++ b) :=
  Or.inr ⟨by simp [ha, hb], Or.inr rfl⟩

#print axioms eq_packed_of_check
#print axioms reduce_v2EquivF_comp
#print axioms outside_zero_eq
#print axioms scan_3blocks
#print axioms nodes_of_ord
#print axioms decodeFAt_eq
#print axioms decodeGAt_eq
#print axioms opening_left_right_G10
#print axioms MerkleEntry.isMerkleShape_toPair
#print axioms injective_of_sorted_nat
end V2Model.D1Replay
