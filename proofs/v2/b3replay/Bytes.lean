import b3replay.Pin5Air

noncomputable section
namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2Model.B3Replay.Blob (Blob packed cat)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: Fast `packed`, `cat`, `slice`, `octets`, `digest` lemmas -/

theorem toNat_toUInt8 (n : ℕ) : n.toUInt8.toNat = n % 256 := by
  change (UInt8.ofNat n).toNat = n % 256
  simp

theorem toUInt8_mod_256 (n : ℕ) : (n % 256).toUInt8 = n.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.toNat_toBitVec, Nat.toUInt8]

theorem packed_getElem (n x i : ℕ) (hi : i < n) :
    (packed n x).data[i]'(by rw [(packed n x).size]; exact hi) = (x >>> (8 * i)).toUInt8 := by
  unfold Blob.packed
  simp

theorem packed_getElem? (n x i : ℕ) :
    (packed n x).data[i]? = if i < n then some (x / 2 ^ (8 * i)).toUInt8 else none := by
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem (by rw [(packed n x).size]; exact hi), packed_getElem n x i hi,
      Nat.shiftRight_eq_div_pow]
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [(packed n x).size]; omega)]

theorem packed_eq_of_mod (n x y : ℕ) (h : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) :
    (packed n x).data = (packed n y).data := by
  apply List.ext_getElem
  · rw [(packed n x).size, (packed n y).size]
  · intro i hi _
    rw [(packed n x).size] at hi
    rw [packed_getElem n x i hi, packed_getElem n y i hi,
        ← toUInt8_mod_256 (x >>> (8 * i)), ← toUInt8_mod_256 (y >>> (8 * i))]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (8 * n) = 2 ^ (8 * i) * 2 ^ (8 * (n - i)) := by
      rw [← pow_add]; congr 1; omega
    have h8 : 2 ^ (8 * (n - i)) = 256 * 2 ^ (8 * (n - i - 1)) := by
      have : 8 * (n - i) = 8 + 8 * (n - i - 1) := by omega
      rw [this, pow_add]; rfl
    have hstep (z : ℕ) : (z / 2 ^ (8 * i)) % 256 = ((z % 2 ^ (8 * n)) / 2 ^ (8 * i)) % 256 := by
      rw [hpow, Nat.mod_mul_right_div_self, h8, Nat.mod_mul_right_mod]
    rw [hstep x, hstep y, h]

theorem slice_full {n : ℕ} (b : Blob n) : slice b.data 0 n = b.data := by
  simp [slice, b.size]

theorem slice_zero (x : Bytes) (o : ℕ) : slice x o 0 = [] := by
  simp [slice]

theorem slice_append_left (a b : Bytes) (o len : ℕ) (h : o + len ≤ a.length) :
    slice (a ++ b) o len = slice a o len := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem slice_append_right (a b : Bytes) (o len : ℕ) (h : a.length ≤ o) :
    slice (a ++ b) o len = slice b (o - a.length) len := by
  unfold slice
  have hd : (a ++ b).drop o = b.drop (o - a.length) := by
    rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
  rw [hd]

theorem slice_append_split (a b : Bytes) (o len : ℕ) (h1 : o ≤ a.length) (h2 : a.length ≤ o + len) :
    slice (a ++ b) o len = slice a o (a.length - o) ++ slice b 0 (o + len - a.length) := by
  unfold slice
  rw [List.drop_append_of_le_length h1, List.take_append]
  simp only [List.length_drop, List.drop_zero]
  have e1 : List.take len (a.drop o) = a.drop o := List.take_of_length_le (by simp; omega)
  have e2 : List.take (a.length - o) (a.drop o) = a.drop o := List.take_of_length_le (by simp)
  rw [e1, e2]
  congr 2
  omega

theorem slice_cat_left {m n : ℕ} (a : Blob m) (b : Blob n) (o len : ℕ) (h : o + len ≤ m) :
    slice (cat a b).data o len = slice a.data o len :=
  slice_append_left a.data b.data o len (by rw [a.size]; exact h)

theorem slice_cat_right {m n : ℕ} (a : Blob m) (b : Blob n) (o len : ℕ) (h : m ≤ o) :
    slice (cat a b).data o len = slice b.data (o - m) len := by
  change slice (a.data ++ b.data) o len = slice b.data (o - m) len
  simpa only [a.size] using slice_append_right a.data b.data o len (by rw [a.size]; exact h)

theorem slice_cat_split {m n : ℕ} (a : Blob m) (b : Blob n) (o len : ℕ)
    (h1 : o ≤ m) (h2 : m ≤ o + len) :
    slice (cat a b).data o len = slice a.data o (m - o) ++ slice b.data 0 (o + len - m) := by
  change slice (a.data ++ b.data) o len = _
  simpa only [a.size] using slice_append_split a.data b.data o len
    (by rw [a.size]; exact h1) (by rw [a.size]; exact h2)

theorem slice_cat_right_eq {m n : ℕ} (a : Blob m) (b : Blob n) (o len o' : ℕ)
    (h : m ≤ o) (ho : o - m = o') :
    slice (cat a b).data o len = slice b.data o' len := by
  subst ho; exact slice_cat_right a b o len h

theorem slice_cat_split_eq {m n : ℕ} (a : Blob m) (b : Blob n) (o len l1 l2 : ℕ)
    (h1 : o ≤ m) (h2 : m ≤ o + len) (hl1 : m - o = l1) (hl2 : o + len - m = l2) :
    slice (cat a b).data o len = slice a.data o l1 ++ slice b.data 0 l2 := by
  subst hl1; subst hl2; exact slice_cat_split a b o len h1 h2

theorem slice_packed (n x o len y : ℕ) (h : o + len ≤ n)
    (hy : (x / 2 ^ (8 * o)) % 2 ^ (8 * len) = y) :
    slice (packed n x).data o len = (packed len y).data := by
  have h1 : slice (packed n x).data o len = (packed len (x >>> (8 * o))).data := by
    apply List.ext_getElem
    · simp [slice, (packed n x).size, (packed len _).size]; omega
    · intro i hi _
      have hi' : i < len := by simp [slice, (packed n x).size] at hi; omega
      simp only [slice, List.getElem_take, List.getElem_drop,
        packed_getElem n x (o + i) (by omega), packed_getElem len _ i hi']
      rw [Nat.mul_add, Nat.shiftRight_add]
  rw [h1]
  apply packed_eq_of_mod
  rw [Nat.shiftRight_eq_div_pow, hy, Nat.mod_eq_of_lt]
  rw [← hy]
  exact Nat.mod_lt _ (pow_pos (by decide) _)

theorem packed_append (m n x y z : ℕ)
    (hz : x % 2 ^ (8 * m) + (y % 2 ^ (8 * n)) * 2 ^ (8 * m) = z % 2 ^ (8 * (m + n))) :
    (packed m x).data ++ (packed n y).data = (packed (m + n) z).data := by
  have hcat : (packed m x).data ++ (packed n y).data =
      (packed (m + n) (x % 2 ^ (8 * m) + (y % 2 ^ (8 * n)) * 2 ^ (8 * m))).data := by
    apply List.ext_getElem
    · rw [List.length_append, (packed m x).size, (packed n y).size, (packed (m + n) _).size]
    · intro i hi _
      rw [List.length_append, (packed m x).size, (packed n y).size] at hi
      rw [packed_getElem (m + n) _ i hi]
      by_cases him : i < m
      · rw [List.getElem_append_left (by rw [(packed m x).size]; exact him),
            packed_getElem m x i him, ← toUInt8_mod_256 (x >>> (8 * i)),
            ← toUInt8_mod_256 (_ >>> (8 * i))]
        congr 1
        simp only [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (8 * m) = 2 ^ (8 * i) * 2 ^ (8 * (m - i)) := by
          rw [← pow_add]; congr 1; omega
        have h8 : 2 ^ (8 * (m - i)) = 256 * 2 ^ (8 * (m - i - 1)) := by
          have : 8 * (m - i) = 8 + 8 * (m - i - 1) := by omega
          rw [this, pow_add]; rfl
        have hdiv : (x % 2 ^ (8 * m) + y % 2 ^ (8 * n) * 2 ^ (8 * m)) / 2 ^ (8 * i) =
            (x % 2 ^ (8 * m)) / 2 ^ (8 * i) + (y % 2 ^ (8 * n) * 2 ^ (8 * (m - i - 1))) * 256 := by
          rw [hpow, h8]
          have hre : y % 2 ^ (8 * n) * (2 ^ (8 * i) * (256 * 2 ^ (8 * (m - i - 1)))) =
              (y % 2 ^ (8 * n) * 2 ^ (8 * (m - i - 1)) * 256) * 2 ^ (8 * i) := by ring
          rw [hre, Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _)]
        rw [hdiv, Nat.add_mul_mod_self_right, hpow, Nat.mod_mul_right_div_self, h8,
            Nat.mod_mul_right_mod]
      · have hle : m ≤ i := by omega
        rw [List.getElem_append_right (by rw [(packed m x).size]; exact hle)]
        have hge : (packed n y).data[i - (packed m x).data.length]'(by rw [(packed m x).size, (packed n y).size]; omega) =
            (y >>> (8 * (i - m))).toUInt8 := by
          simp only [(packed m x).size]
          exact packed_getElem n y (i - m) (by omega)
        rw [hge]
        simp only [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (8 * i) = 2 ^ (8 * m) * 2 ^ (8 * (i - m)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < 2) _),
            Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos (by decide) _)), Nat.zero_add]
        rw [← toUInt8_mod_256 (y / 2 ^ (8 * (i - m))), ← toUInt8_mod_256 (_ / 2 ^ (8 * (i - m)))]
        congr 1
        have hpn : 2 ^ (8 * n) = 2 ^ (8 * (i - m)) * 2 ^ (8 * (n - (i - m))) := by
          rw [← pow_add]; congr 1; omega
        have h8 : 2 ^ (8 * (n - (i - m))) = 256 * 2 ^ (8 * (n - (i - m) - 1)) := by
          have : 8 * (n - (i - m)) = 8 + 8 * (n - (i - m) - 1) := by omega
          rw [this, pow_add]; rfl
        rw [hpn, Nat.mod_mul_right_div_self, h8, Nat.mod_mul_right_mod]
  rw [hcat]
  apply packed_eq_of_mod
  rw [Nat.mod_eq_of_lt, hz]
  have hlt1 := Nat.mod_lt x (pow_pos (by decide : 0 < 2) (8 * m))
  have hlt2 := Nat.mod_lt y (pow_pos (by decide : 0 < 2) (8 * n))
  have hpow : 2 ^ (8 * (m + n)) = 2 ^ (8 * n) * 2 ^ (8 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  have : (y % 2 ^ (8 * n) + 1) * 2 ^ (8 * m) ≤ 2 ^ (8 * n) * 2 ^ (8 * m) :=
    Nat.mul_le_mul_right _ hlt2
  omega

theorem packed_replicate_zero (n : ℕ) : (packed n 0).data = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [(packed n 0).size]
  · intro i hi _
    rw [(packed n 0).size] at hi
    simp [packed_getElem n 0 i hi]

theorem octets_len (d : Digest) : (octets d).length = 32 := by
  simp [octets]

private theorem sum_base256 (v : ℕ) : ∀ n, ∑ i : Fin n, ((v / 256 ^ i.val) % 256) * 256 ^ i.val = v % 256 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_base256 v n, pow_succ, Nat.mod_mul]
    ring

theorem finFunctionFinEquiv_symm_val (d : Digest) (i : Fin 32) :
    ((finFunctionFinEquiv (m := 256) (n := 32)).symm d i).val = (d.val / 256 ^ i.val) % 256 := by
  let f : Fin 32 → Fin 256 := fun j => ⟨(d.val / 256 ^ j.val) % 256, Nat.mod_lt _ (by decide)⟩
  have hfe : finFunctionFinEquiv (m := 256) (n := 32) f = d := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    have hs := sum_base256 d.val 32
    change ∑ i : Fin 32, (d.val / 256 ^ i.val % 256) * 256 ^ i.val = d.val
    rw [hs, show (256 : ℕ) ^ 32 = radix from by unfold radix; decide, Nat.mod_eq_of_lt d.isLt]
  have hsym : (finFunctionFinEquiv (m := 256) (n := 32)).symm d = f :=
    (finFunctionFinEquiv (m := 256) (n := 32)).symm_apply_eq.mpr hfe.symm
  rw [hsym]

theorem octets_eq_packed (d : Digest) : octets d = (packed 32 d.val).data := by
  apply List.ext_getElem
  · rw [octets_len, (packed 32 d.val).size]
  · intro i hi _
    rw [octets_len] at hi
    simp only [octets, List.getElem_ofFn, packed_getElem 32 d.val i hi]
    rw [finFunctionFinEquiv_symm_val d ⟨i, hi⟩]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [← toUInt8_mod_256 (d.val / 2 ^ (8 * i))]
    have hpow : (256 : ℕ) ^ i = 2 ^ (8 * i) := by
      rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]
    rw [hpow]

theorem octets_inj {d₁ d₂ : Digest} (h : octets d₁ = octets d₂) : d₁ = d₂ := by
  have h1 := octets_eq_packed d₁
  have h2 := octets_eq_packed d₂
  rw [h1, h2] at h
  apply Fin.ext
  have hval : ∀ k < 32, (d₁.val / 2 ^ (8 * k)) % 256 = (d₂.val / 2 ^ (8 * k)) % 256 := by
    intro k hk
    have hg := congrArg (fun l : Bytes => (l[k]?.getD 0).toNat) h
    simp only [packed_getElem?, hk, ↓reduceIte, Option.getD_some, toNat_toUInt8] at hg
    exact hg
  have hrec : ∀ n ≤ 32, d₁.val % 2 ^ (8 * n) = d₂.val % 2 ^ (8 * n) := by
    intro n hn
    induction n with
    | zero => rw [Nat.mul_zero, pow_zero, Nat.mod_one, Nat.mod_one]
    | succ n ih =>
      have hdiv (z : ℕ) : z % 2 ^ (8 * (n + 1)) =
          z % 2 ^ (8 * n) + ((z / 2 ^ (8 * n)) % 256) * 2 ^ (8 * n) := by
        have hmul : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
          rw [show 8 * (n + 1) = 8 * n + 8 by omega, pow_add]; rfl
        rw [hmul, Nat.mod_mul, mul_comm (2 ^ (8 * n))]
      rw [hdiv d₁.val, hdiv d₂.val, ih (by omega), hval n (by omega)]
  have h32 := hrec 32 le_rfl
  rw [show 2 ^ (8 * 32) = radix from by unfold radix; decide,
      Nat.mod_eq_of_lt d₁.isLt, Nat.mod_eq_of_lt d₂.isLt] at h32
  exact h32

theorem digest_octets_append (d : Digest) (tail : Bytes) :
    digest (octets d ++ tail) 0 = d := by
  unfold digest
  have hfun : (fun j : Fin 32 =>
      (⟨((octets d ++ tail)[0 + j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d := by
    funext j
    apply Fin.ext
    have hget : (octets d ++ tail)[0 + j.val]? = some ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).val.toUInt8 := by
      rw [Nat.zero_add, List.getElem?_append_left (by rw [octets_len]; exact j.isLt),
          List.getElem?_eq_getElem (by rw [octets_len]; exact j.isLt)]
      simp only [octets, List.getElem_ofFn]
    rw [hget, Option.getD_some]
    dsimp only
    rw [toNat_toUInt8]
    exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).isLt
  rw [hfun]
  exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply d

theorem digest_packed_append (v : ℕ) (hv : v < 2 ^ 256) (tail : Bytes) :
    digest ((packed 32 v).data ++ tail) 0 = ⟨v, hv⟩ := by
  rw [← octets_eq_packed ⟨v, hv⟩]
  exact digest_octets_append ⟨v, hv⟩ tail

theorem digest_octets_of_append (pre tail : Bytes) (d : Digest) :
    digest (pre ++ octets d ++ tail) pre.length = d := by
  unfold digest
  have hfun : (fun j : Fin 32 =>
      (⟨((pre ++ octets d ++ tail)[pre.length + j.val]?.getD 0).toNat, UInt8.toNat_lt _⟩ : Fin 256)) =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d := by
    funext j
    apply Fin.ext
    have hget : (pre ++ octets d ++ tail)[pre.length + j.val]? =
        some ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).val.toUInt8 := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left,
          List.getElem?_append_left (by rw [octets_len]; exact j.isLt),
          List.getElem?_eq_getElem (by rw [octets_len]; exact j.isLt)]
      simp only [octets, List.getElem_ofFn]
    rw [hget, Option.getD_some]
    dsimp only
    rw [toNat_toUInt8]
    exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).isLt
  rw [hfun]
  exact (finFunctionFinEquiv (m := 256) (n := 32)).apply_symm_apply d

theorem octets_getElem? (d : Digest) (k : ℕ) (hk : k < 32) :
    (octets d)[k]? = some (d.val / 2 ^ (8 * k)).toUInt8 := by
  rw [octets_eq_packed, packed_getElem?, ite_eq_left hk]

/-! ### Part 2: Fast `Payload.word` and `wordsOK` checkers -/

theorem word_packed_raw (n x o : ℕ) (ho : o + 4 ≤ n) :
    Payload.word (packed n x).data o = (x / 2 ^ (8 * o)) % 2 ^ 32 := by
  unfold Payload.word
  simp only [packed_getElem?, show o < n by omega, show o + 1 < n by omega,
    show o + 2 < n by omega, show o + 3 < n by omega, ↓reduceIte, Option.getD_some,
    toNat_toUInt8]
  have s1 : x / 2 ^ (8 * (o + 1)) = (x / 2 ^ (8 * o)) / 256 := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ (8 * o) * 256 = 2 ^ (8 * (o + 1)) by
      rw [show 256 = 2 ^ 8 by rfl, ← pow_add, Nat.mul_add]]
  have s2 : x / 2 ^ (8 * (o + 2)) = (x / 2 ^ (8 * o)) / 65536 := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ (8 * o) * 65536 = 2 ^ (8 * (o + 2)) by
      rw [show 65536 = 2 ^ 16 by rfl, ← pow_add, Nat.mul_add]]
  have s3 : x / 2 ^ (8 * (o + 3)) = (x / 2 ^ (8 * o)) / 16777216 := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ (8 * o) * 16777216 = 2 ^ (8 * (o + 3)) by
      rw [show 16777216 = 2 ^ 24 by rfl, ← pow_add, Nat.mul_add]]
  rw [s1, s2, s3]
  generalize x / 2 ^ (8 * o) = z
  change z % 256 + 256 * (z / 256 % 256) + 65536 * (z / 65536 % 256) +
    16777216 * (z / 16777216 % 256) = z % 4294967296
  omega

theorem word_packed (n x o w : ℕ) (ho : o + 4 ≤ n) (hw : (x / 2 ^ (8 * o)) % 4294967296 = w) :
    Payload.word (packed n x).data o = w :=
  (word_packed_raw n x o ho).trans hw

theorem word_eq_of_slice (x : Bytes) (o w : ℕ) (h : slice x o 4 = (packed 4 w).data) :
    Payload.word x o = w % 2 ^ 32 := by
  have hg (k : ℕ) (hk : k < 4) : x[o + k]? = (packed 4 w).data[k]? := by
    have := congrArg (fun l : Bytes => l[k]?) h
    simpa only [slice, List.getElem?_take_of_lt hk, List.getElem?_drop] using this
  unfold Payload.word
  rw [show o = o + 0 by omega, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  simpa [Payload.word] using word_packed_raw 4 w 0 (by decide)

def checkWordsNat : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => decide (x % 4294967296 < p) && checkWordsNat k (x / 4294967296)

theorem checkWordsNat_spec (k x : ℕ) (h : checkWordsNat k x = true) :
    ∀ i < k, (x / 2 ^ (32 * i)) % 2 ^ 32 < p := by
  induction k generalizing x with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold checkWordsNat at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have h1 := ih (x / 4294967296) h.2 i (by omega)
      rw [Nat.div_div_eq_div_mul] at h1
      rwa [show 4294967296 * 2 ^ (32 * i) = 2 ^ (32 * (i + 1)) by
        rw [show 4294967296 = 2 ^ 32 by norm_num, ← pow_add]; congr 1; omega] at h1

theorem wordsOK_packed (k x : ℕ) (h : checkWordsNat k x = true) :
    wordsOK (packed (4 * k) x).data (4 * k) := by
  refine ⟨(packed (4 * k) x).size, ?_⟩
  intro i hi
  have hik : i < k := by omega
  rw [word_packed_raw (4 * k) x (4 * i) (by omega), show 8 * (4 * i) = 32 * i by omega]
  exact checkWordsNat_spec k x h i hik

theorem wordsOK_append (a b : Bytes) (m n : ℕ) (hm : m % 4 = 0)
    (ha : wordsOK a m) (hb : wordsOK b n) :
    wordsOK (a ++ b) (m + n) := by
  refine ⟨by rw [List.length_append, ha.1, hb.1], ?_⟩
  intro i hi
  by_cases h1 : 4 * i < m
  · have hlt : 4 * i + 3 < m := by omega
    have hg (k : ℕ) (hk : k < 4) : (a ++ b)[4 * i + k]? = a[4 * i + k]? :=
      List.getElem?_append_left (by rw [ha.1]; omega)
    unfold Payload.word
    rw [show 4 * i = 4 * i + 0 by omega, hg 0 (by decide), hg 1 (by decide),
        hg 2 (by decide), hg 3 (by decide)]
    exact ha.2 i (by omega)
  · have hge : m ≤ 4 * i := by omega
    have hg (k : ℕ) : (a ++ b)[4 * i + k]? = b[4 * (i - m / 4) + k]? := by
      rw [List.getElem?_append_right (by rw [ha.1]; omega), ha.1]
      congr 1; omega
    unfold Payload.word
    rw [show 4 * i = 4 * i + 0 by omega, hg 0, hg 1, hg 2, hg 3]
    exact hb.2 (i - m / 4) (by omega)

theorem wordsOK_nil : wordsOK [] 0 := ⟨rfl, fun _ h => by omega⟩

/-! ### Part 3: Fast trace indexing, lookup, `producer`, `route`, `assignment` -/

theorem lookup_append_of_forall_ne {α β : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List (α × β)) (k : α) (h : ∀ p ∈ l₁, p.1 ≠ k) :
    (l₁ ++ l₂).lookup k = l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, List.lookup]
    have hne : (k == a.1) = false := beq_false_of_ne (Ne.symm (h a List.mem_cons_self))
    rw [hne]
    exact ih (fun p hp => h p (List.mem_cons_of_mem a hp))

theorem lookup_eq_none_of_forall_ne {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (h : ∀ p ∈ l, p.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.lookup]
    have hne : (k == a.1) = false := beq_false_of_ne (Ne.symm (h a List.mem_cons_self))
    rw [hne]
    exact ih (fun p hp => h p (List.mem_cons_of_mem a hp))

/-- Compact separator signature for transcript keys: avoids expanding large frames during distinctness proofs. -/
def keySig (x : Bytes) : ℕ × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  (x.length, x[0]?.getD 0, x[1]?.getD 0, x[2]?.getD 0, x[3]?.getD 0,
   x[32]?.getD 0, x[33]?.getD 0, x[34]?.getD 0, x[35]?.getD 0, x[88]?.getD 0)

theorem key_ne_of_sig_ne {x y : Bytes} (h : keySig x ≠ keySig y) : x ≠ y :=
  fun eq => h (congrArg keySig eq)

/-- A Merkle key is either a 66-byte parent (`[0x52, ...]`) or a 194/546-byte leaf (`[0x10, ...]`). -/
def isMerkleShape (x : Bytes) : Prop :=
  (x.length = 66 ∧ x[0]? = some 0x52) ∨
  ((x.length = 194 ∨ x.length = 546) ∧ x[0]? = some 0x10)

theorem not_merkle_of_ne {x y : Bytes} (hm : isMerkleShape x)
    (ht : (y.length ≠ 66 ∨ y[0]? ≠ some 0x52) ∧
          ((y.length ≠ 194 ∧ y.length ≠ 546) ∨ y[0]? ≠ some 0x10)) : x ≠ y := by
  rintro rfl
  rcases hm with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩
  · exact ht.1.elim (fun h => h h1) (fun h => h h2)
  · exact ht.2.elim (fun h => h.1 h1) (fun h => h h2)
  · exact ht.2.elim (fun h => h.2 h1) (fun h => h h2)

/-- Build a chronological-reverse trace from an indexed array of `N` transcript queries. -/
def mkRevTrace {N : ℕ} (f : Fin N → Bytes × Digest) : Exchange.Trace :=
  List.ofFn (fun i : Fin N => f ⟨N - 1 - i.val, by omega⟩)

theorem mkRevTrace_length {N : ℕ} (f : Fin N → Bytes × Digest) :
    (mkRevTrace f).length = N := List.length_ofFn

theorem drop_mkRevTrace {N : ℕ} (f : Fin N → Bytes × Digest) (k : ℕ) (hk : k ≤ N) :
    (mkRevTrace f).drop (N - k) =
      List.ofFn (fun i : Fin k => f ⟨k - 1 - i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp [mkRevTrace_length]; omega
  · intro i hi _
    have hik : i < k := by simp [mkRevTrace_length] at hi; omega
    simp only [mkRevTrace, List.getElem_drop, List.getElem_ofFn]
    congr 1; apply Fin.ext; dsimp; omega

theorem entry_of_prefix {Q N : ℕ} (merkle : Exchange.Trace) (f : Fin N → Bytes × Digest)
    (hlen : merkle.length + N = Q) (i : Fin Q) (hi : i.val < N) :
    entry (merkle ++ mkRevTrace f) i = some (f ⟨i.val, hi⟩) := by
  unfold entry
  have hge : merkle.length ≤ Q - (i.val + 1) := by omega
  rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
  have hsub : Q - (i.val + 1) - merkle.length = N - (i.val + 1) := by omega
  rw [hsub, drop_mkRevTrace f (i.val + 1) (by omega), List.ofFn_succ, List.head?_cons]
  exact congrArg (fun k => some (f k)) (Fin.ext (by dsimp))

theorem beforeRead_of_prefix {Q N : ℕ} (merkle : Exchange.Trace) (f : Fin N → Bytes × Digest)
    (hlen : merkle.length + N = Q) (i : Fin Q) (hi : i.val ≤ N) :
    beforeRead (merkle ++ mkRevTrace f) i =
      List.ofFn (fun j : Fin i.val => f ⟨i.val - 1 - j.val, by omega⟩) := by
  unfold beforeRead
  have hge : merkle.length ≤ Q - i.val := by omega
  rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
  have hsub : Q - i.val - merkle.length = N - i.val := by omega
  rw [hsub]
  exact drop_mkRevTrace f i.val hi

theorem mem_beforeRead_of_prefix {Q N : ℕ} (merkle : Exchange.Trace) (f : Fin N → Bytes × Digest)
    (hlen : merkle.length + N = Q) (i : Fin Q) (hi : i.val ≤ N) (p : Bytes × Digest) :
    p ∈ beforeRead (merkle ++ mkRevTrace f) i ↔ ∃ j : Fin N, j.val < i.val ∧ f j = p := by
  rw [beforeRead_of_prefix merkle f hlen i hi, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨i.val - 1 - j.val, by omega⟩, by dsimp; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨i.val - 1 - j.val, by omega⟩, ?_⟩
    congr 1; apply Fin.ext; dsimp; omega

theorem lookup_mkRevTrace {N : ℕ} (f : Fin N → Bytes × Digest)
    (inj : ∀ a b : Fin N, a ≠ b → (f a).1 ≠ (f b).1) (i : Fin N) :
    (mkRevTrace f).lookup (f i).1 = some (f i).2 := by
  have hsplit : mkRevTrace f =
      List.ofFn (fun j : Fin (N - 1 - i.val) => f ⟨N - 1 - j.val, by omega⟩) ++
      f i :: List.ofFn (fun j : Fin i.val => f ⟨i.val - 1 - j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp [mkRevTrace_length]; omega
    · intro k hk _
      rw [mkRevTrace_length] at hk
      simp only [mkRevTrace, List.getElem_ofFn]
      by_cases h1 : k < N - 1 - i.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : k = N - 1 - i.val
        · have hz : k - (List.ofFn fun j : Fin (N - 1 - i.val) => f ⟨N - 1 - j.val, by omega⟩).length = 0 := by
            simp; omega
          simp only [hz, List.getElem_cons_zero]
          congr 1; apply Fin.ext; dsimp; omega
        · have hp : k - (List.ofFn fun j : Fin (N - 1 - i.val) => f ⟨N - 1 - j.val, by omega⟩).length =
              (k - (N - 1 - i.val) - 1) + 1 := by simp; omega
          simp only [hp, List.getElem_cons_succ, List.getElem_ofFn]
          congr 1; apply Fin.ext; dsimp; omega
  rw [hsplit, lookup_append_of_forall_ne]
  · simp [List.lookup]
  · intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact inj _ i (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

private theorem ofFn_rev_succ {N : ℕ} (f : Fin N → Bytes × Digest) (k : ℕ) (hk : k + 1 ≤ N) :
    List.ofFn (fun j : Fin (k + 1) => f ⟨k - j.val, by omega⟩) =
      f ⟨k, by omega⟩ :: List.ofFn (fun j : Fin k => f ⟨k - 1 - j.val, by omega⟩) := by
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- General `producer` evaluation on `beforeRead` when all transcript digests are pairwise distinct. -/
theorem producer_ofFn {N k : ℕ} (f : Fin N → Bytes × Digest) (hk : k ≤ N)
    (m : Fin N) (hm : m.val < k)
    (uniq : ∀ j : Fin N, j.val < k → j ≠ m → (f j).2 ≠ (f m).2)
    (notSq : ¬(33 ≤ (f m).1.length ∧ (f m).1.length ≤ 35 ∧ (f m).1[32]? = some 1)) :
    producer (List.ofFn (fun j : Fin k => f ⟨k - 1 - j.val, by omega⟩)) (f m).2 =
      some (m.val, (f m).1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlen_tail : (List.ofFn (fun j : Fin k => f ⟨k - 1 - j.val, by omega⟩)).length = k :=
      List.length_ofFn
    change producer (List.ofFn (fun j : Fin (k + 1) => f ⟨k - j.val, by omega⟩)) (f m).2 = _
    rw [ofFn_rev_succ f k hk, producer]
    by_cases hmk : m.val = k
    · rcases m with ⟨mv, hmv⟩
      dsimp at hmk
      subst hmk
      have hnone : ∀ l : ℕ, (hl : l ≤ mv) →
          producer (List.ofFn (fun j : Fin l => f ⟨l - 1 - j.val, by omega⟩)) (f ⟨mv, hmv⟩).2 = none := by
        intro l hl
        induction l with
        | zero => rfl
        | succ l ihl =>
          change producer (List.ofFn (fun j : Fin (l + 1) => f ⟨l - j.val, by omega⟩)) _ = none
          rw [ofFn_rev_succ f l (by omega), producer, ihl (by omega)]
          have hne : (f ⟨l, by omega⟩).2 ≠ (f ⟨mv, hmv⟩).2 :=
            uniq ⟨l, by omega⟩ (by dsimp; omega) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          simp [hne]
      rw [hnone mv le_rfl]
      simp [notSq, hlen_tail]
    · have hlt : m.val < k := by omega
      rw [ih (by omega) hlt (fun j hj hne => uniq j (by omega) hne)]
      rfl

/-- If `x.drop 32` cannot match any `position` pattern (`[1]`, `[1, _]`, `[1, _, _]`), then `slot` is `none`. -/
theorem slot_eq_none_of_drop32 (e : Fin orderF ≃ F) (r n : ℕ) (x : Bytes)
    (h : x[32]? ≠ some 1 ∨ 35 < x.length) :
    slot e r (x.drop 32) n = none := by
  unfold slot
  have hp : position r (x.drop 32) n = none := by
    unfold position
    split
    · rename_i heq
      have hlen : (x.drop 32).length = 1 := by rw [heq]; rfl
      have h0 : x[32]? = some 1 := by
        have := congrArg List.head? heq
        simpa [List.head?_drop] using this
      rw [List.length_drop] at hlen
      rcases h with h1 | h2
      · exact absurd h0 h1
      · omega
    · rename_i j heq
      have hlen : (x.drop 32).length = 2 := by rw [heq]; rfl
      have h0 : x[32]? = some 1 := by
        have := congrArg List.head? heq
        simpa [List.head?_drop] using this
      rw [List.length_drop] at hlen
      rcases h with h1 | h2
      · exact absurd h0 h1
      · omega
    · rename_i j k heq
      have hlen : (x.drop 32).length = 3 := by rw [heq]; rfl
      have h0 : x[32]? = some 1 := by
        have := congrArg List.head? heq
        simpa [List.head?_drop] using this
      rw [List.length_drop] at hlen
      rcases h with h1 | h2
      · exact absurd h0 h1
      · omega
    · rfl
  simp [hp]

theorem route_eq_none_of_drop32 {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q)
    (x : Bytes) (y : Digest) (he : entry t i = some (x, y))
    (h : x[32]? ≠ some 1 ∨ 35 < x.length) :
    route e t i = none := by
  unfold route
  rw [he]
  dsimp only [bind, Option.bind]
  cases hloc : locate (beforeRead t i) (digest x 0) 0 8 with
  | none => rfl
  | some v =>
    rcases v with ⟨j, r, n⟩
    simp only [slot_eq_none_of_drop32 e r n x h]

theorem assignment_eq_none_of_route_none {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q)
    (h : route e t i = none) : assignment e t i = none := by
  unfold assignment
  rw [h]
  split <;> rfl

theorem squeeze_of_issue {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)
    (x : Bytes) (idx : Fin Q) (r : Reservoir e Q) (y : Digest)
    (hiss : issue e t x idx r y)
    (huniq : ∀ x' idx' y', issue e t x' idx' r y' → y' = y) :
    squeeze e t x r = some y := by
  unfold squeeze
  have hex : ∃ y', ∃ idx', issue e t x idx' r y' := ⟨y, idx, hiss⟩
  rw [dite_eq_left hex]
  obtain ⟨idx', hi'⟩ := hex.choose_spec
  exact congrArg some (huniq x idx' hex.choose hi')

theorem probe_of_issue {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)
    (pos : Fin Q) (i : Test) (k : Fin (v2 e i).count) (j : Fin (width i))
    (x : Bytes) (idx : Fin Q) (y : Digest)
    (hiss : issue e t x idx (pos, ⟨i, k, j⟩) y)
    (huniq : ∀ x' idx' y', issue e t x' idx' (pos, ⟨i, k, j⟩) y' → y' = y) :
    probe e t pos i k j = some y := by
  have hsq : squeeze e t x (pos, ⟨i, k, j⟩) = some y :=
    squeeze_of_issue e t x idx (pos, ⟨i, k, j⟩) y hiss huniq
  unfold probe
  have hex2 : ∃ b z, squeeze e t b (pos, ⟨i, k, j⟩) = some z := ⟨x, y, hsq⟩
  rw [dite_eq_left hex2]
  obtain ⟨z, hz⟩ := hex2.choose_spec
  rw [hz]
  by_cases h3 : ∃ y', ∃ idx', issue e t hex2.choose idx' (pos, ⟨i, k, j⟩) y'
  · have heq : squeeze e t hex2.choose (pos, ⟨i, k, j⟩) = some h3.choose := by
      unfold squeeze; exact dite_eq_left h3
    rw [heq] at hz
    obtain rfl := Option.some.inj hz
    obtain ⟨idx', hi'⟩ := h3.choose_spec
    exact congrArg some (huniq hex2.choose idx' h3.choose hi')
  · have hnone : squeeze e t hex2.choose (pos, ⟨i, k, j⟩) = none := by
      unfold squeeze; exact dite_eq_right h3
    rw [hnone] at hz
    cases hz

#print axioms octets_eq_packed
#print axioms digest_octets_append
#print axioms slice_packed
#print axioms packed_append
#print axioms wordsOK_packed
#print axioms wordsOK_append
#print axioms lookup_mkRevTrace
#print axioms producer_ofFn
#print axioms route_eq_none_of_drop32
#print axioms probe_of_issue
end V2Model.B3Replay
