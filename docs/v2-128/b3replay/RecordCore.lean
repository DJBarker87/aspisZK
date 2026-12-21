import b3replay.ReplayCore

/-!
# Generic `Exchange.parse`, `locate`, `back`, `route`, `assignment`, and `probe` lemmas
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: `Exchange.parse`, `framed`, and `row` on structured transcript keys -/

theorem not_branch_of_len_ne {x : Bytes} (h : x.length ≠ 66) :
    x ≠ Exchange.branch (digest x 2) (digest x 34) := by
  intro heq
  have hl : (Exchange.branch (digest x 2) (digest x 34)).length = 66 := by
    simp [Exchange.branch, octets_len]
  exact h (by rw [heq, hl])

theorem not_branch_of_head_ne {x : Bytes} (h : x[0]? ≠ some 0x52) :
    x ≠ Exchange.branch (digest x 2) (digest x 34) := by
  intro heq
  have h0 : (Exchange.branch (digest x 2) (digest x 34))[0]? = some 0x52 := rfl
  exact h (by rw [heq, h0])

theorem not_leaf_of_len_ne {x : Bytes} (h1 : x.length ≠ 546) (h2 : x.length ≠ 194) :
    ¬ Exchange.leaf x := by
  rintro (⟨hl, _⟩ | ⟨hl, _⟩)
  · exact h1 hl
  · exact h2 hl

theorem not_leaf_of_head_ne {x : Bytes} (h : x[0]? ≠ some 0x10) :
    ¬ Exchange.leaf x := by
  rintro (⟨_, ht⟩ | ⟨_, ht | ht⟩) <;>
  · have h0 : (x.take 2)[0]? = x[0]? := List.getElem?_take_of_lt (by decide : 0 < 2)
    rw [ht] at h0
    exact h h0.symm

theorem parse_init (stmt : Bytes) (r : RO.Digest) (hlen : stmt.length = 2037) :
    Exchange.parse (header ++ stmt ++ octets r) =
      .ask .copy 0 (header ++ stmt ++ octets r) 0 r := by
  set x := header ++ stmt ++ octets r
  have hhlen : header.length = 74 := by decide
  have hxlen : x.length = header.length + 2037 + 32 := by
    simp [x, List.length_append, hlen, octets_len]
  have hxlen_val : x.length = 2143 := by rw [hxlen, hhlen]
  have htake : x.take header.length = header := by
    simp [x, List.append_assoc]
  have hdig : digest x (header.length + 2037) = r := by
    have hpre : (header ++ stmt).length = header.length + 2037 := by
      rw [List.length_append, hlen]
    have h := digest_octets_of_append (header ++ stmt) [] r
    rw [List.append_nil, hpre] at h
    exact h
  unfold Exchange.parse
  rw [ite_eq_right (not_branch_of_len_ne (by rw [hxlen_val]; decide)),
      ite_eq_right (not_leaf_of_len_ne (by rw [hxlen_val]; decide) (by rw [hxlen_val]; decide)),
      ite_eq_left ⟨hxlen, htake⟩, hdig]

theorem drop32_octets_append (d : RO.Digest) (rest : Bytes) :
    (octets d ++ rest).drop 32 = rest := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [octets_len]), octets_len, Nat.sub_self,
      List.drop_zero, List.nil_append]

theorem parse_reseed (d : RO.Digest) :
    Exchange.parse (reseed ++ octets d) = .ask .copy 5 (reseed ++ octets d) d 0 := by
  set x := reseed ++ octets d
  have hrlen : reseed.length = 34 := by decide
  have hxlen : x.length = 66 := by rw [List.length_append, hrlen, octets_len]
  have hx0 : x[0]? = some 85 := by
    rw [List.getElem?_append_left (by rw [hrlen]; decide)]; decide
  have htake : x.take 34 = reseed := by
    simp [x, ← hrlen]
  have hdig : digest x 34 = d := by
    have h := digest_octets_of_append reseed [] d
    rw [List.append_nil, hrlen] at h
    exact h
  have hnotInit : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
    rintro ⟨h1, _⟩
    have hh : header.length = 74 := by decide
    omega
  unfold Exchange.parse
  rw [ite_eq_right (not_branch_of_head_ne (by rw [hx0]; decide)),
      ite_eq_right (not_leaf_of_head_ne (by rw [hx0]; decide)),
      ite_eq_right hnotInit,
      ite_eq_left ⟨hxlen, htake⟩, hdig]

theorem row_of_frame (d : RO.Digest) (r : ℕ) (hr : r < 96) (rest : Bytes) :
    Exchange.row (octets d ++ ([0, (160 + r).toUInt8] ++ rest)) = r := by
  unfold Exchange.row
  have h33 : (octets d ++ ([0, (160 + r).toUInt8] ++ rest))[33]? = some (160 + r).toUInt8 := by
    rw [List.getElem?_append_right (by rw [octets_len]; decide), octets_len]
    rfl
  rw [h33, Option.getD_some, toNat_toUInt8]
  omega

theorem framed_of_frame (d : RO.Digest) (r : ℕ) (tag body : Bytes) (n : ℕ)
    (hshape : shape r = some (tag, n)) (hlen : body.length = n) :
    Exchange.framed (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)) r := by
  refine ⟨tag, n, hshape, ?_, ?_⟩
  · have hle : (le32 n).length = 4 := rfl
    simp [List.length_append, octets_len, hle, hlen]; omega
  · have hdrop := drop32_octets_append d ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)
    have hprelen : ([0, (160 + r).toUInt8] ++ (tag ++ le32 n)).length = 6 + tag.length := by
      have hle : (le32 n).length = 4 := rfl
      simp [List.length_append, hle]; omega
    rw [hdrop, ← hprelen, List.take_left, List.append_assoc]

theorem parse_framed_other (d : RO.Digest) (r : ℕ) (tag body : Bytes) (n : ℕ)
    (hshape : shape r = some (tag, n)) (hlen : body.length = n)
    (hr : r < 96) (hr4 : r ≠ 4) (hr33 : r ≠ 33)
    (hnotLeaf : ¬ Exchange.leaf (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)))
    (hnotBr : octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body) ≠
      Exchange.branch (digest (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)) 2)
                      (digest (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)) 34))
    (hnotInit : (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)).length ≠ header.length + 2037 + 32)
    (hnotReseed : (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)).length ≠ 66 ∨
      (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body))[32]? ≠ some 51) :
    Exchange.parse (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)) =
      .ask (stageOf r).1 (stageOf r).2
        (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body)) d 0 := by
  set f := [0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body
  set x := octets d ++ f
  have hrow : Exchange.row x = r := by
    have hf : f = [0, (160 + r).toUInt8] ++ ((tag ++ le32 n) ++ body) := by
      simp [f, List.append_assoc]
    rw [show x = octets d ++ f from rfl, hf]
    exact row_of_frame d r hr _
  have hfr : Exchange.framed x (Exchange.row x) := by
    rw [hrow]; exact framed_of_frame d r tag body n hshape hlen
  have hnr : ¬ (x.length = 66 ∧ x.take 34 = reseed) := by
    rintro ⟨hl, ht⟩
    rcases hnotReseed with hne | hb32
    · exact hne hl
    · have h32 : (x.take 34)[32]? = x[32]? := List.getElem?_take_of_lt (by decide : 32 < 34)
      rw [ht] at h32
      have hr32 : reseed[32]? = some 51 := by decide
      exact hb32 (h32.symm.trans hr32)
  unfold Exchange.parse
  rw [ite_eq_right hnotBr, ite_eq_right hnotLeaf,
      ite_eq_right (fun h => hnotInit h.1), ite_eq_right hnr,
      ite_eq_left hfr, hrow, digest_octets_append,
      ite_eq_right hr4, ite_eq_right hr33]

theorem parse_framed_4 (d r2 : RO.Digest) :
    Exchange.parse (octets d ++ ([0, (160 + 4).toUInt8] ++ ([1] ++ le32 32) ++ octets r2)) =
      .ask .theta 0 (octets d ++ ([0, (160 + 4).toUInt8] ++ ([1] ++ le32 32) ++ octets r2)) d r2 := by
  set pre : Bytes := octets d ++ ([0, (160 + 4).toUInt8] ++ ([1] ++ le32 32))
  set x := octets d ++ ([0, (160 + 4).toUInt8] ++ ([1] ++ le32 32) ++ octets r2)
  have hxlen : x.length = 71 := by simp [x, le32, octets_len]
  have hrow : Exchange.row x = 4 := by
    have hx : x = octets d ++ ([0, (160 + 4).toUInt8] ++ (([1] ++ le32 32) ++ octets r2)) := by
      simp only [x, List.append_assoc]
    rw [hx]; exact row_of_frame d 4 (by decide) _
  have hfr : Exchange.framed x (Exchange.row x) := by
    rw [hrow]; exact framed_of_frame d 4 [1] (octets r2) 32 (by decide) (octets_len r2)
  have hprelen : pre.length = 39 := by simp [pre, le32, octets_len]
  have hdig39 : digest x 39 = r2 := by
    have hxpre : x = pre ++ octets r2 ++ [] := by simp [x, pre, List.append_assoc]
    rw [hxpre, ← hprelen]
    exact digest_octets_of_append pre [] r2
  have hnotInit : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
    rintro ⟨h1, _⟩
    have hh : header.length = 74 := by decide
    omega
  unfold Exchange.parse
  rw [ite_eq_right (not_branch_of_len_ne (by rw [hxlen]; decide)),
      ite_eq_right (not_leaf_of_len_ne (by rw [hxlen]; decide) (by rw [hxlen]; decide)),
      ite_eq_right hnotInit,
      ite_eq_right (fun h => by have := h.1; omega),
      ite_eq_left hfr, hrow, digest_octets_append, ite_eq_left rfl, hdig39]
  rfl

theorem parse_framed_33 (d rV : RO.Digest) (tail : Bytes) (htlen : tail.length = 240) :
    Exchange.parse (octets d ++ ([0, (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ (octets rV ++ tail))) =
      .ask .fold₁ 0 (octets d ++ ([0, (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ (octets rV ++ tail))) d rV := by
  set pre : Bytes := octets d ++ ([0, (160 + 33).toUInt8] ++ ([] ++ le32 272))
  set x := octets d ++ ([0, (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ (octets rV ++ tail))
  have hxlen : x.length = 310 := by simp [x, le32, octets_len, htlen]
  have hrow : Exchange.row x = 33 := by
    have hx : x = octets d ++ ([0, (160 + 33).toUInt8] ++ (([] ++ le32 272) ++ (octets rV ++ tail))) := by
      simp only [x, List.append_assoc]
    rw [hx]; exact row_of_frame d 33 (by decide) _
  have hfr : Exchange.framed x (Exchange.row x) := by
    rw [hrow]
    exact framed_of_frame d 33 [] (octets rV ++ tail) 272 (by decide) (by simp [octets_len, htlen])
  have hprelen : pre.length = 38 := by simp [pre, le32, octets_len]
  have hdig38 : digest x 38 = rV := by
    have hxpre : x = pre ++ octets rV ++ tail := by simp [x, pre, List.append_assoc]
    rw [hxpre, ← hprelen]
    exact digest_octets_of_append pre tail rV
  have hnotInit : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
    rintro ⟨h1, _⟩
    have hh : header.length = 74 := by decide
    omega
  unfold Exchange.parse
  rw [ite_eq_right (not_branch_of_len_ne (by rw [hxlen]; decide)),
      ite_eq_right (not_leaf_of_len_ne (by rw [hxlen]; decide) (by rw [hxlen]; decide)),
      ite_eq_right hnotInit,
      ite_eq_right (fun h => by have := h.1; omega),
      ite_eq_left hfr, hrow, digest_octets_append, ite_eq_right (by decide), ite_eq_left rfl, hdig38]
  rfl

theorem parse_short (d : RO.Digest) (s : Bytes) (h1 : 1 ≤ s.length) (h4 : s.length ≤ 4)
    (h0 : s[0]? = some 1 ∨ s[0]? = some 2) :
    Exchange.parse (octets d ++ s) = .ask .copy 6 (octets d ++ s) d 0 := by
  set x := octets d ++ s
  have hxlen : x.length = 32 + s.length := by rw [List.length_append, octets_len]
  have hx32 : x[32]? = some 1 ∨ x[32]? = some 2 := by
    rwa [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]
  have hnotfr : ¬ Exchange.framed x (Exchange.row x) := by
    rintro ⟨tag, n, _, hl, _⟩
    omega
  have hnotInit : ¬ (x.length = header.length + 2037 + 32 ∧ x.take header.length = header) := by
    rintro ⟨h1, _⟩
    have hh : header.length = 74 := by decide
    omega
  unfold Exchange.parse
  rw [ite_eq_right (not_branch_of_len_ne (by omega)),
      ite_eq_right (not_leaf_of_len_ne (by omega) (by omega)),
      ite_eq_right hnotInit,
      ite_eq_right (fun h => by have := h.1; omega),
      ite_eq_right hnotfr,
      ite_eq_left ⟨by omega, by omega, hx32⟩,
      digest_octets_append]

/-! ### Part 2: `issue` uniqueness, `assignment`, `locate`, and `back` helpers -/

theorem assignment_unique {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)
    {i j : Fin Q} {r : Reservoir e Q}
    (hi : assignment e t i = some r) (hj : assignment e t j = some r) : i = j := by
  have hri : route e t i = some r ∧ ¬∃ k, k < i ∧ route e t k = route e t i := by
    unfold assignment at hi
    split at hi
    · cases hi
    · exact ⟨hi, ‹_›⟩
  have hrj : route e t j = some r ∧ ¬∃ k, k < j ∧ route e t k = route e t j := by
    unfold assignment at hj
    split at hj
    · cases hj
    · exact ⟨hj, ‹_›⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hrj.2 ⟨i, hlt, hri.1.trans hrj.1.symm⟩
  · exact hri.2 ⟨j, hgt, hrj.1.trans hri.1.symm⟩

theorem probe_of_issue_unique {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)
    (pos : Fin Q) (i : Test) (k : Fin (v2 e i).count) (j : Fin (width i))
    (x : Bytes) (idx : Fin Q) (y : RO.Digest)
    (hiss : issue e t x idx (pos, ⟨i, k, j⟩) y) :
    probe e t pos i k j = some y := by
  refine probe_of_issue e t pos i k j x idx y hiss ?_
  intro x' idx' y' hiss'
  have hidx : idx' = idx := assignment_unique e t hiss'.2.2 hiss.2.2
  subst hidx
  have heq : (x', y') = (x, y) := Option.some.inj (hiss'.1.symm.trans hiss.1)
  exact congrArg Prod.snd heq

theorem assignment_of_route {Q : ℕ} (e : Fin orderF ≃ F) (t : Exchange.Trace)
    (i : Fin Q) (r : Reservoir e Q)
    (hroute : route e t i = some r)
    (hfirst : ∀ j : Fin Q, j < i → route e t j ≠ some r) :
    assignment e t i = some r := by
  unfold assignment
  rw [hroute, ite_eq_right]
  rintro ⟨j, hji, heq⟩
  exact hfirst j hji heq

theorem locate_step_adv (l : Exchange.Trace) (d d' : RO.Digest) (j n fuel : ℕ)
    (hp : producer l d = some (j, octets d' ++ [2])) :
    Exchange.locate l d n (fuel + 1) = Exchange.locate l d' (n + 1) fuel := by
  conv_lhs => unfold Exchange.locate
  rw [hp]
  simp only [Option.bind_eq_bind, Option.bind_some, drop32_octets_append, ↓reduceIte,
    digest_octets_append]

theorem locate_stop_direct (l : Exchange.Trace) (d : RO.Digest) (i r n fuel : ℕ) (x : Bytes)
    (hp : producer l d = some (i, x))
    (hnd : x.drop 32 ≠ [2]) (hrow : Exchange.row x = r) (hfr : Exchange.framed x r)
    (hn : n = 0 ∨ r = 34) (h3 : ¬ r ≤ 3) (h6 : ¬ (6 ≤ r ∧ r ≤ 14)) :
    Exchange.locate l d n (fuel + 1) = some (i, r, n) := by
  unfold Exchange.locate
  rw [hp]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_right hnd, hrow]
  have hcond : ¬ (¬ Exchange.framed x r ∨ (n ≠ 0 ∧ r ≠ 34)) := by
    rintro (h | ⟨h1, h2⟩)
    · exact h hfr
    · rcases hn with rfl | rfl <;> contradiction
  rw [ite_eq_right hcond, ite_eq_right h3, ite_eq_right h6]

theorem locate_stop_copy (l : Exchange.Trace) (d : RO.Digest) (i i0 r fuel : ℕ) (x : Bytes)
    (hp : producer l d = some (i, x))
    (hnd : x.drop 32 ≠ [2]) (hrow : Exchange.row x = r) (hfr : Exchange.framed x r)
    (hr : r ≤ 3) (hb : back l 0 r i x = some i0) :
    Exchange.locate l d 0 (fuel + 1) = some (i0, r, 0) := by
  unfold Exchange.locate
  rw [hp]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_right hnd, hrow]
  have hcond : ¬ (¬ Exchange.framed x r ∨ ((0 : ℕ) ≠ 0 ∧ r ≠ 34)) := by
    rintro (h | ⟨h1, _⟩); exact h hfr; exact h1 rfl
  rw [ite_eq_right hcond, ite_eq_left hr, hb]
  rfl

theorem locate_stop_eq (l : Exchange.Trace) (d : RO.Digest) (i i5 r fuel : ℕ) (x : Bytes)
    (hp : producer l d = some (i, x))
    (hnd : x.drop 32 ≠ [2]) (hrow : Exchange.row x = r) (hfr : Exchange.framed x r)
    (h3 : ¬ r ≤ 3) (hr : 6 ≤ r ∧ r ≤ 14) (hb : back l 5 (r - 5) i x = some i5) :
    Exchange.locate l d 0 (fuel + 1) = some (i5, r, 0) := by
  unfold Exchange.locate
  rw [hp]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_right hnd, hrow]
  have hcond : ¬ (¬ Exchange.framed x r ∨ ((0 : ℕ) ≠ 0 ∧ r ≠ 34)) := by
    rintro (h | ⟨h1, _⟩); exact h hfr; exact h1 rfl
  rw [ite_eq_right hcond, ite_eq_right h3, ite_eq_left hr, hb]
  rfl

theorem back_zero_copy (l : Exchange.Trace) (i j : ℕ) (d : RO.Digest) (x y : Bytes) (r0 : RO.Digest)
    (hfr : Exchange.framed x 0) (hd : digest x 0 = d)
    (hp : producer l d = some (j, y))
    (hparse : Exchange.parse y = .ask .copy 0 y 0 r0) :
    back l 0 0 i x = some j := by
  unfold back
  rw [ite_eq_right (not_not.mpr hfr), ite_eq_left rfl, hd, hp]
  simp only [Option.bind_eq_bind, Option.bind_some, hparse]

theorem back_zero_eq (l : Exchange.Trace) (i : ℕ) (x : Bytes)
    (hfr : Exchange.framed x 5) :
    back l 5 0 i x = some i := by
  unfold back
  rw [ite_eq_right (not_not.mpr hfr), ite_eq_right (by decide)]

theorem back_succ (l : Exchange.Trace) (start n i j1 j2 : ℕ) (d1 d2 : RO.Digest) (x y : Bytes)
    (hfr : Exchange.framed x (start + n + 1)) (hd : digest x 0 = d1)
    (hp1 : producer l d1 = some (j1, octets d2 ++ [2]))
    (hp2 : producer l d2 = some (j2, y)) :
    back l start (n + 1) i x = back l start n j2 y := by
  conv_lhs => unfold back
  rw [ite_eq_right (not_not.mpr hfr), hd, hp1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_right (not_not.mpr (drop32_octets_append d2 [2])), digest_octets_append, hp2]
  simp only [Option.bind_some]

theorem drop32_ne_two_of_framed (d : RO.Digest) (r : ℕ) (rest : Bytes) :
    (octets d ++ ([0, (160 + r).toUInt8] ++ rest)).drop 32 ≠ [2] := by
  rw [drop32_octets_append]
  intro h
  have := congrArg List.head? h
  simp at this

/-! ### Part 3: Fast `Run.siblings` level sorting & `Run.active` membership -/

theorem sort_need_eq (u : Run.Locations) (n : ℕ) (xs : List ℕ)
    (hsort : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, (∃ j : Fin 21, Run.sibling (u j / 2 ^ n) = x) ∧ ∀ j : Fin 21, u j / 2 ^ n ≠ x)
    (hrev : ∀ j : Fin 21, (∀ k : Fin 21, u k / 2 ^ n ≠ Run.sibling (u j / 2 ^ n)) →
      Run.sibling (u j / 2 ^ n) ∈ xs) :
    (((Run.active u n).image Run.sibling) \ Run.active u n).sort (· ≤ ·) = xs := by
  set S := ((Run.active u n).image Run.sibling) \ Run.active u n
  have hSmem : ∀ x, x ∈ S ↔ x ∈ xs := by
    intro x
    simp only [S, Finset.mem_sdiff, Finset.mem_image, Run.active, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, ⟨j, rfl⟩, rfl⟩, hnot⟩
      exact hrev j (fun k hk => hnot ⟨k, hk⟩)
    · intro hx
      obtain ⟨⟨j, rfl⟩, hnot⟩ := hmem x hx
      exact ⟨⟨u j / 2 ^ n, ⟨j, rfl⟩, rfl⟩, fun ⟨k, hk⟩ => hnot k hk⟩
  have hperm : (S.sort (· ≤ ·)).Perm xs := by
    refine (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) (hsort.imp ne_of_lt)).mpr ?_
    intro x
    rw [Finset.mem_sort, hSmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (S.pairwise_sort (· ≤ ·)) (hsort.imp le_of_lt)

theorem active_mem_of_list (u : Run.Locations) (n : ℕ) (xs : List ℕ)
    (hsub : ∀ j : Fin 21, u j / 2 ^ n ∈ xs) :
    ∀ i ∈ Run.active u n, i ∈ xs := by
  intro i hi
  simp only [Run.active, Finset.mem_image, Finset.mem_univ, true_and] at hi
  obtain ⟨j, rfl⟩ := hi
  exact hsub j

#print axioms parse_init
#print axioms parse_reseed
#print axioms parse_framed_4
#print axioms parse_framed_33
#print axioms parse_short
#print axioms probe_of_issue_unique
#print axioms locate_step_adv
#print axioms locate_stop_direct
#print axioms sort_need_eq
end V2Model.B3Replay
