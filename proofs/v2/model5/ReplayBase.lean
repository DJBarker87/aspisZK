import model4.Chronology
import Cost2.Decode
import fwd8.OrderedScaled

/-!
# Symbolic Primitives for Frozen PIN-3 Withdrawal Replay (`V2Model.Model5.Replay`)

Proves fast, kernel-friendly symbolic lemmas avoiding `finFunctionFinEquiv` reduction:
1. `digest_packed_val`: `(digest (Withdrawal.packed 32 d).data 0).val = d` for `d < 2^256`.
2. `octets_digest_eq` / `octets_digest_packed`: exact inverse between `digest` and `octets`.
3. `route_none_of_not_squeeze`: any query whose suffix after byte 32 is not of the form
   `[1]`, `[1, _]`, or `[1, _, _]` has `route = none` and `assignment = none` unconditionally.
4. `nodup_of_sorted_sig`: O(N) injectivity of `input view.1` from a sorted `Nat` signature.
5. `merge_reindex`: reindexing a Merkle `Merge` certificate by any `Fin 21 ≃ Fin 21`.
6. `foldIn_foldRound`: `foldIn (foldRound x b).val = b` unconditionally.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open V2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Cost2 V2Model V2Model.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### 1. Symbolic `digest` / `octets` / `Withdrawal.packed` lemmas -/

private theorem sum_base256 (n : ℕ) :
    ∀ d : ℕ, ∑ j : Fin n, ((d / 256 ^ j.val) % 256) * 256 ^ j.val = d % 256 ^ n := by
  induction n with
  | zero => intro d; simp [Nat.mod_one]
  | succ n ih =>
    intro d
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih d]
    rw [pow_succ, Nat.mod_mul, mul_comm (256 ^ n)]

theorem digest_packed_val (d : ℕ) (hd : d < 2 ^ 256) :
    (digest (Withdrawal.packed 32 d).data 0).val = d := by
  unfold digest Withdrawal.packed
  rw [finFunctionFinEquiv_apply]
  have hterm : ∀ j : Fin 32,
      ((((List.ofFn fun i : Fin 32 => (d >>> (8 * i.val)).toUInt8)[0 + j.val]?.getD 0).toNat : ℕ) *
        256 ^ j.val) = ((d / 256 ^ j.val) % 256) * 256 ^ j.val := by
    intro j
    rw [Nat.zero_add, List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    congr 1
    simp only [Nat.toUInt8, UInt8.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (8 * j.val) = 256 ^ j.val by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]]
    rfl
  simp only [hterm]
  rw [sum_base256 32 d, show (256 : ℕ) ^ 32 = 2 ^ 256 by decide, Nat.mod_eq_of_lt hd]

theorem digest_packed_inj {d₁ d₂ : ℕ} (h₁ : d₁ < 2 ^ 256) (h₂ : d₂ < 2 ^ 256) :
    digest (Withdrawal.packed 32 d₁).data 0 = digest (Withdrawal.packed 32 d₂).data 0 ↔ d₁ = d₂ := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [digest_packed_val d₁ h₁, digest_packed_val d₂ h₂] at this
  · intro h; subst h; rfl

theorem octets_digest_eq (x : Bytes) (hx : 32 ≤ x.length) :
    octets (digest x 0) = x.take 32 := by
  unfold octets digest
  simp only [Equiv.symm_apply_apply]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hx]
  · intro i h1 h2
    have hi : i < 32 := by simpa [List.length_ofFn] using h1
    rw [List.getElem_ofFn, List.getElem_take]
    have hlt : i < x.length := lt_of_lt_of_le hi hx
    simp only [Nat.zero_add, List.getElem?_eq_getElem hlt, Option.getD_some, UInt8.ofNat_toNat]

theorem octets_digest_packed (d : ℕ) :
    octets (digest (Withdrawal.packed 32 d).data 0) = (Withdrawal.packed 32 d).data := by
  have hlen : (Withdrawal.packed 32 d).data.length = 32 := (Withdrawal.packed 32 d).size
  rw [octets_digest_eq (Withdrawal.packed 32 d).data (le_of_eq hlen.symm)]
  exact List.take_of_length_le (le_of_eq hlen)

theorem digest_congr_take {a b : Bytes} (h : a.take 32 = b.take 32) :
    digest a 0 = digest b 0 := by
  unfold digest
  apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
  funext j
  have heq : a[j.val]? = b[j.val]? := by
    have ht := congrArg (fun l => l[j.val]?) h
    rw [List.getElem?_take_of_lt j.isLt, List.getElem?_take_of_lt j.isLt] at ht
    exact ht
  simp only [Nat.zero_add, heq]

theorem digest_append_left (a b : Bytes) (ha : a.length = 32) :
    digest (a ++ b) 0 = digest a 0 :=
  digest_congr_take (by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)])

theorem octets_injective : Function.Injective octets := by
  intro d₁ d₂ h
  have hfn : (finFunctionFinEquiv (m := 256) (n := 32)).symm d₁ =
      (finFunctionFinEquiv (m := 256) (n := 32)).symm d₂ := by
    funext j
    have hj := congrArg (fun l => l[j.val]?) h
    unfold octets at hj
    simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Fin.eta, Option.some.injEq] at hj
    have hval := congrArg UInt8.toNat hj
    have hlt1 : ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₁ j).val < 256 := Fin.isLt _
    have hlt2 : ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₂ j).val < 256 := Fin.isLt _
    change ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₁ j).val % 256 =
      ((finFunctionFinEquiv (m := 256) (n := 32)).symm d₂ j).val % 256 at hval
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact Fin.ext hval
  exact (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective hfn

theorem digest_eq_of_octets {x : Bytes} {d : Digest} (h : x.take 32 = octets d) :
    digest x 0 = d := by
  have hx : 32 ≤ x.length := by
    have hl := congrArg List.length h
    have ho : (octets d).length = 32 := by unfold octets; exact List.length_ofFn
    rw [List.length_take, ho] at hl
    omega
  exact octets_injective ((octets_digest_eq x hx).trans h)

/-! ### 2. Unconditional `route = none` and `assignment = none` for non-squeezes -/

theorem position_none_of_not_squeeze (r scan : ℕ) (suf : Bytes)
    (h : ¬ (1 ≤ suf.length ∧ suf.length ≤ 3 ∧ suf[0]? = some 1)) :
    position r suf scan = none := by
  rcases suf with _ | ⟨b, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, bs4⟩⟩⟩⟩
  · rfl
  · have hb : b ≠ 1 := fun heq => h ⟨by simp, by simp, by simp [heq]⟩
    unfold position; simp [hb]
  · have hb : b ≠ 1 := fun heq => h ⟨by simp, by simp, by simp [heq]⟩
    unfold position; simp [hb]
  · have hb : b ≠ 1 := fun heq => h ⟨by simp, by simp, by simp [heq]⟩
    unfold position; simp [hb]
  · unfold position; simp

theorem slot_none_of_not_squeeze (e : Fin orderF ≃ F) (r scan : ℕ) (suf : Bytes)
    (h : ¬ (1 ≤ suf.length ∧ suf.length ≤ 3 ∧ suf[0]? = some 1)) :
    slot e r suf scan = none := by
  unfold slot
  rw [position_none_of_not_squeeze r scan suf h]
  rfl

theorem route_none_of_not_squeeze {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q)
    (h : ¬ (33 ≤ (input t i).length ∧ (input t i).length ≤ 35 ∧ (input t i)[32]? = some 1)) :
    route e t i = none := by
  unfold route
  cases he : entry t i with
  | none => rfl
  | some p =>
    rcases p with ⟨x, y⟩
    have hx : x = input t i := by unfold input; rw [he]; rfl
    subst hx
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hl : Exchange.locate (beforeRead t i) (digest (input t i) 0) 0 8 with
    | none => rfl
    | some q =>
      rcases q with ⟨j, r, n⟩
      simp only [Option.bind_some]
      have hsuf : ¬ (1 ≤ ((input t i).drop 32).length ∧ ((input t i).drop 32).length ≤ 3 ∧
          ((input t i).drop 32)[0]? = some 1) := by
        intro ⟨h1, h2, h3⟩
        apply h
        rw [List.length_drop] at h1 h2
        rw [List.getElem?_drop, Nat.add_zero] at h3
        exact ⟨by omega, by omega, h3⟩
      rw [slot_none_of_not_squeeze e r n ((input t i).drop 32) hsuf]
      rfl

theorem assignment_none_of_route_none {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace) (i : Fin Q)
    (h : route e t i = none) : assignment e t i = none := by
  unfold assignment; rw [h]; split_ifs <;> rfl

/-! ### 3. O(N) key distinctness and `lookup` / `beforeRead` lemmas for `frozenLog` -/

theorem nodup_of_sorted_sig {n : ℕ} (f : Fin n → Bytes) (sig : Bytes → ℕ)
    (perm inv : Fin n → Fin n)
    (hinv : ∀ i : Fin n, perm (inv i) = i)
    (hstrict : ∀ k : Fin (n - 1), sig (f (perm ⟨k.val, by omega⟩)) < sig (f (perm ⟨k.val + 1, by omega⟩))) :
    ∀ i j : Fin n, i ≠ j → f i ≠ f j := by
  have hmono : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 → sig (f (perm a)) < sig (f (perm b)) := by
    intro d
    induction d with
    | zero =>
      intro a b hb
      have hb' : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb']
      exact hstrict ⟨a.val, by omega⟩
    | succ d ih =>
      intro a b hb
      have hmid_lt : a.val + d + 1 < n := by omega
      let m : Fin n := ⟨a.val + d + 1, hmid_lt⟩
      have h1 : sig (f (perm a)) < sig (f (perm m)) := ih a m rfl
      have h2 : sig (f (perm m)) < sig (f (perm b)) := by
        have hm_lt : a.val + d + 1 < n - 1 := by omega
        have hstep := hstrict ⟨a.val + d + 1, hm_lt⟩
        have hb' : b = ⟨(a.val + d + 1) + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb']
        exact hstep
      exact lt_trans h1 h2
  intro i j hij hfeq
  have hinv_ne : inv i ≠ inv j := fun heq => hij (by rw [← hinv i, ← hinv j, heq])
  have hsig : sig (f (perm (inv i))) = sig (f (perm (inv j))) := by
    rw [hinv i, hinv j, hfeq]
  rcases lt_or_gt_of_ne hinv_ne with hlt | hgt
  · have hval : (inv i).val < (inv j).val := hlt
    exact ne_of_lt (hmono ((inv j).val - (inv i).val - 1) (inv i) (inv j) (by omega)) hsig
  · have hval : (inv j).val < (inv i).val := hgt
    exact ne_of_gt (hmono ((inv i).val - (inv j).val - 1) (inv j) (inv i) (by omega)) hsig

theorem beforeRead_eq_take_reverse {n : ℕ} (L : Withdrawal.Log n) (i : Fin n) :
    beforeRead L.data.reverse i = (L.data.take i.val).reverse := by
  unfold beforeRead
  rw [List.drop_reverse, L.size, show n - (n - i.val) = i.val by omega]

theorem lookup_none_of_forall_ne {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : ∀ p ∈ l, p.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    unfold List.lookup
    have hne : (k == p.1) = false := beq_false_of_ne (Ne.symm (h p List.mem_cons_self))
    rw [hne]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem beforeRead_lookup_none_of_nodup {n : ℕ} (L : Withdrawal.Log n)
    (hnodup : ∀ a b : Fin n, a ≠ b → (L.data[a.val]'(by rw [L.size]; exact a.isLt)).1 ≠
      (L.data[b.val]'(by rw [L.size]; exact b.isLt)).1)
    (i : Fin n) :
    (beforeRead L.data.reverse i).lookup (input L.data.reverse i) = none := by
  rw [beforeRead_eq_take_reverse]
  have hin : input L.data.reverse i = (L.data[i.val]'(by rw [L.size]; exact i.isLt)).1 := by
    unfold input; rw [chronological L i, List.getElem?_eq_getElem (by rw [L.size]; exact i.isLt)]; rfl
  rw [hin]
  apply lookup_none_of_forall_ne
  intro p hp
  rw [List.mem_reverse] at hp
  obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hp
  rw [List.length_take, L.size, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hk_lt
  rw [List.getElem_take]
  have hne : (⟨k, lt_trans hk_lt i.isLt⟩ : Fin n) ≠ i := fun heq => by
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  exact hnodup ⟨k, lt_trans hk_lt i.isLt⟩ i hne

theorem lookup_reverse_of_nodup {n : ℕ} (L : Withdrawal.Log n)
    (hnodup : ∀ a b : Fin n, a ≠ b → (L.data[a.val]'(by rw [L.size]; exact a.isLt)).1 ≠
      (L.data[b.val]'(by rw [L.size]; exact b.isLt)).1)
    (i : Fin n) :
    L.data.reverse.lookup (input L.data.reverse i) = some (output L.data.reverse i) := by
  have hi_len : i.val < L.data.length := by rw [L.size]; exact i.isLt
  have hin : input L.data.reverse i = L.data[i.val].1 := by
    unfold input; rw [chronological L i, List.getElem?_eq_getElem hi_len]; rfl
  have hout : output L.data.reverse i = L.data[i.val].2 := by
    unfold output; rw [chronological L i, List.getElem?_eq_getElem hi_len]; rfl
  rw [hin, hout]
  have hsplit : L.data = L.data.take i.val ++ L.data[i.val] :: L.data.drop (i.val + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hrev : L.data.reverse = (L.data.drop (i.val + 1)).reverse ++ L.data[i.val] :: (L.data.take i.val).reverse := by
    conv_lhs => rw [hsplit]
    simp
  rw [hrev]
  have hpost_none : ((L.data.drop (i.val + 1)).reverse).lookup L.data[i.val].1 = none := by
    apply lookup_none_of_forall_ne
    intro p hp
    rw [List.mem_reverse] at hp
    obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_drop] at hk_lt
    rw [List.getElem_drop]
    have hsz : L.data.length = n := L.size
    have hidx : i.val + 1 + k < n := by omega
    have hne : (⟨i.val + 1 + k, hidx⟩ : Fin n) ≠ i := fun heq => by
      have hv := congrArg Fin.val heq; dsimp only at hv; omega
    exact hnodup ⟨i.val + 1 + k, hidx⟩ i hne
  have hlookup_app : ∀ (l₁ l₂ : List (Bytes × Digest)) (k : Bytes),
      l₁.lookup k = none → (l₁ ++ l₂).lookup k = l₂.lookup k := by
    intro l₁ l₂ k hnone
    induction l₁ with
    | nil => rfl
    | cons p ps ih =>
      rw [List.cons_append]
      unfold List.lookup at hnone
      conv_lhs => unfold List.lookup
      cases hb : (k == p.1)
      · rw [hb] at hnone; dsimp only at hnone ⊢; exact ih hnone
      · rw [hb] at hnone; dsimp only at hnone; contradiction
  rw [hlookup_app _ _ _ hpost_none]
  unfold List.lookup
  simp

theorem mem_reverse_of_entry {n : ℕ} (L : Withdrawal.Log n) (i : Fin n) :
    (input L.data.reverse i, output L.data.reverse i) ∈ L.data.reverse := by
  have hi_len : i.val < L.data.length := by rw [L.size]; exact i.isLt
  have hin : input L.data.reverse i = L.data[i.val].1 := by
    unfold input; rw [chronological L i, List.getElem?_eq_getElem hi_len]; rfl
  have hout : output L.data.reverse i = L.data[i.val].2 := by
    unfold output; rw [chronological L i, List.getElem?_eq_getElem hi_len]; rfl
  rw [hin, hout, List.mem_reverse]
  exact List.getElem_mem hi_len

/-! ### 4. Order-independent Merkle `Merge` reindexing and `foldIn_foldRound` -/

theorem active_comp_equiv (u : Locations) (e : Fin 21 ≃ Fin 21) (n : ℕ) :
    active (fun j => u (e j)) n = active u n := by
  unfold active
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

theorem siblings_comp_equiv (u : Locations) (e : Fin 21 ≃ Fin 21) (a : Layers) :
    siblings (fun j => u (e j)) a = siblings u a := by
  unfold siblings
  apply List.flatMap_congr
  intro n _
  rw [active_comp_equiv]

theorem merge_reindex {t : Exchange.Trace} {u : Locations} {data : Fin 21 → Bytes}
    {root : Digest} {a : Layers} (e : Fin 21 ≃ Fin 21)
    (hm : Merge t u data root a) :
    Merge t (fun j => u (e j)) (fun j => data (e j)) root a where
  range j := hm.range (e j)
  leaves j := hm.leaves (e j)
  parents n hn i hi := hm.parents n hn i (by rwa [active_comp_equiv] at hi)
  top := hm.top

theorem foldIn_foldRound (x : Bytes) (b : G) :
    foldIn (foldRound x b).val = b := by
  unfold foldIn foldRound
  rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by decide : 0 < 7),
    Polynomial.ofFn_coeff_eq_val_of_lt _ (by decide : 4 < 7)]
  simp only [show (0 : ℕ) < 4 by decide, ↓reduceIte, show ¬ (4 : ℕ) < 4 by decide]
  have h4ne : (4 : G) ≠ 0 := by
    intro h
    have h4m : (4 : M) ≠ 0 := by decide
    have h4f : algebraMap M F (4 : M) ≠ 0 := (map_ne_zero (algebraMap M F)).mpr h4m
    have h4g : algebraMap F G (algebraMap M F (4 : M)) ≠ 0 := (map_ne_zero (algebraMap F G)).mpr h4f
    exact h4g (by simpa [map_ofNat] using h)
  rw [add_sub_cancel, mul_div_cancel₀ b h4ne]

#print axioms digest_packed_val
#print axioms octets_digest_packed
#print axioms route_none_of_not_squeeze
#print axioms nodup_of_sorted_sig
#print axioms lookup_reverse_of_nodup
#print axioms merge_reindex
#print axioms foldIn_foldRound
end V2Model.Model5.Replay
