"""Generate ReplayTables.lean: precomputed literal F5N tables + O(N) tensor/line bridges."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "model4"))
import fixture

P = (1 << 31) - 1

F5_ZERO = (0, 0, 0, 0, 0)
F5_ONE = (1, 0, 0, 0, 0)

def f5_add(a, b): return tuple((x + y) % P for x, y in zip(a, b))
def f5_sub(a, b): return tuple((x - y) % P for x, y in zip(a, b))
def f5_mul_m(s, a): return tuple((s * x) % P for x in a)
def f5_mul(a, b):
    d = [0] * 9
    for i in range(5):
        for j in range(5):
            d[i + j] = (d[i + j] + a[i] * b[j]) % P
    return (
        (d[0] + 6 * d[5]) % P,
        (d[1] + d[5] + 6 * d[6]) % P,
        (d[2] + d[6] + 6 * d[7]) % P,
        (d[3] + d[7] + 6 * d[8]) % P,
        (d[4] + d[8]) % P,
    )
def f5_pow(a, e):
    r, b = F5_ONE, a
    while e:
        if e & 1: r = f5_mul(r, b)
        b = f5_mul(b, b)
        e >>= 1
    return r
def f5_inv(a): return f5_pow(a, P**5 - 2)

def f5_of_digest(d_bytes):
    v = int.from_bytes(d_bytes, "little") % (P**5)
    c = []
    for _ in range(5):
        c.append(v % P)
        v //= P
    return tuple(c)

def read_f5(bs, i):
    return tuple(int.from_bytes(bs[20*i + 4*k : 20*i + 4*k + 4], "little") % P for k in range(5))

def tensor_table(xs):
    acc = [F5_ONE]
    for xi in xs:
        omx = f5_sub(F5_ONE, xi)
        nxt = []
        for v in acc:
            nxt.append(f5_mul(v, omx))
            nxt.append(f5_mul(v, xi))
        acc = nxt
    return acc

def line_table(a, k):
    dbls = [a]
    for _ in range(k - 1):
        y = dbls[-1]
        dbls.append(f5_sub(f5_mul_m(2, f5_mul(y, y)), F5_ONE))
    acc = [F5_ONE]
    for j in range(k):
        dj = dbls[j]
        acc = acc + [f5_mul(v, dj) for v in acc]
    return acc

def fmt_f5(v):
    return f"⟨{v[0]},{v[1]},{v[2]},{v[3]},{v[4]}⟩"

def fmt_list(vs, indent="  "):
    lines = []
    for i in range(0, len(vs), 4):
        chunk = ", ".join(fmt_f5(v) for v in vs[i:i+4])
        comma = "," if i + 4 < len(vs) else ""
        lines.append(f"{indent}{chunk}{comma}")
    return "[\n" + "\n".join(lines) + "\n]"

def fmt_buckets(vs):
    assert len(vs) == 1024
    bkts = []
    for b in range(32):
        bkts.append("  " + fmt_list(vs[32*b : 32*(b+1)], "    ").replace("\n", "\n  "))
    return "[\n" + ",\n".join(bkts) + "\n]"

def main():
    proof, ks, _ = fixture.load()
    outs = [fixture.H(k) for k in ks]
    def coin(s): return f5_of_digest(outs[s])

    def record_offset(r):
        return 48 + 5*r + (32 if 4 < r else 0) + (20 if 16 < r else 0) + 540 * max(0, r - 17)
    body_ood = proof[record_offset(27)+5 : record_offset(27)+5+2400]
    ans_lit = [[read_f5(body_ood, 30*b + c) for c in range(30)] for b in range(4)]

    w_masked = [coin(53 + 3*i) for i in range(10)]
    w_ood = [coin(83), coin(84), coin(85)]
    w_final = [coin(173 + 3*i) for i in range(6)]

    sel_tab = tensor_table(w_masked)
    loc_sel = tensor_table(w_masked[6:])
    blk_sel = tensor_table(w_masked[:6])
    eq6_tab = tensor_table(list(reversed(w_final)))

    def shifted(r):
        res = []
        for i in range(10):
            xi = w_masked[i]
            carry = F5_ONE
            for j in range(i + 1, 10):
                carry = f5_mul(carry, w_masked[j])
            if r == 0: res.append(xi)
            elif r == 1: res.append(f5_sub(f5_add(xi, carry), f5_mul_m(2, f5_mul(xi, carry))))
            else: res.append(f5_sub(F5_ONE, xi) if i in (6, 7) else xi)
        return res

    w0_tab = tensor_table(shifted(0))
    w1_tab = tensor_table(shifted(1))
    w2_tab = tensor_table(shifted(2))

    inv_dens = []
    ood_tabs = []
    for k in range(3):
        t = w_ood[k]
        t2 = f5_mul(t, t)
        inv = f5_inv(f5_add(F5_ONE, t2))
        assert f5_mul(f5_add(F5_ONE, t2), inv) == F5_ONE
        inv_dens.append(inv)
        a = f5_mul(f5_sub(F5_ONE, t2), inv)
        b = f5_mul(f5_mul_m(2, t), inv)
        ln = line_table(a, 9)
        full = []
        for v in ln:
            full.append(v)
            full.append(f5_mul(v, b))
        ood_tabs.append(full)

    out = []
    out.append("""import model5.ReplayArith

/-!
# Precomputed Literal `F5N` Selector & OOD Tables for Frozen Withdrawal Replay

Evaluates each 1024-entry tensor/doubling table ONCE by `decide +kernel` and exposes literal
chunked tables (`selBucketsLit`, `w0BktLit`, `w1BktLit`, `w2BktLit`, `ood0..2BktLit`, `ansLit`,
`locSelLit`, `blkSelLit`, `eq6Lit`) so downstream semantic and final sumcheck proofs perform zero
table recomputation.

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

/-! ### 1. General O(2^k) tensor selector & bucketed lookup -/

def tensorStep (acc : List F5N) (xi : F5N) : List F5N :=
  let omx := F5N.sub F5N.one xi
  acc.flatMap fun v => [F5N.mul v omx, F5N.mul v xi]

def tensorTable (xs : List F5N) : List F5N :=
  xs.foldl tensorStep [F5N.one]

theorem tensorStep_length (acc : List F5N) (xi : F5N) :
    (tensorStep acc xi).length = 2 * acc.length := by
  induction acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [tensorStep, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem tensorStep_getD (acc : List F5N) (xi : F5N) (r : ℕ) (hr : r < 2 * acc.length) :
    (tensorStep acc xi).getD r F5N.zero =
      F5N.mul (acc.getD (r / 2) F5N.zero) (if r % 2 = 1 then xi else F5N.sub F5N.one xi) := by
  induction acc generalizing r with
  | nil => simp at hr
  | cons a rest ih =>
    simp only [tensorStep, List.flatMap_cons, List.cons_append, List.nil_append]
    match r with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      have hr' : r < 2 * rest.length := by simp only [List.length_cons] at hr; omega
      have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
      have hmod : (r + 2) % 2 = r % 2 := by omega
      simp only [List.getD_cons_succ, hdiv, hmod]
      exact ih r hr'

private theorem tensorTable_fold_len (init : List F5N) (xs : List F5N) :
    (xs.foldl tensorStep init).length = init.length * 2 ^ xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, tensorStep_length]
    ring

theorem tensorTable_length (xs : List F5N) : (tensorTable xs).length = 2 ^ xs.length := by
  unfold tensorTable; rw [tensorTable_fold_len]; simp

theorem tensorTable_toF : ∀ (k : ℕ) (x : Fin k → F5N) (r : ℕ), r < 2 ^ k →
    ((tensorTable (List.ofFn x)).getD r F5N.zero).toF =
      ∏ i : Fin k, if r.testBit (k - 1 - i.val) then (x i).toF else 1 - (x i).toF
  | 0, x, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp [tensorTable, F5N.toF_one]
  | k + 1, x, r, hr => by
    have hof : List.ofFn x = List.ofFn (fun i : Fin k => x i.castSucc) ++ [x (Fin.last k)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    unfold tensorTable
    rw [hof, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (tensorTable (List.ofFn fun i : Fin k => x i.castSucc)).length = 2 ^ k := by
      rw [tensorTable_length, List.length_ofFn]
    have hr2 : r < 2 * (tensorTable (List.ofFn fun i : Fin k => x i.castSucc)).length := by
      rw [hlen]; rw [pow_succ'] at hr; omega
    rw [show (List.ofFn fun i : Fin k => x i.castSucc).foldl tensorStep [F5N.one] =
        tensorTable (List.ofFn fun i : Fin k => x i.castSucc) from rfl]
    rw [tensorStep_getD _ _ r hr2, F5N.toF_mul]
    have hdiv : r / 2 < 2 ^ k := by rw [pow_succ'] at hr; omega
    rw [tensorTable_toF k (fun i : Fin k => x i.castSucc) (r / 2) hdiv, Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      have hbit : (r / 2).testBit (k - 1 - i.val) = r.testBit (k + 1 - 1 - i.castSucc.val) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hi := i.isLt
        have he : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
        change decide (r / 2 / 2 ^ (k - 1 - i.val) % 2 = 1) =
          decide (r / 2 ^ (k + 1 - 1 - i.val) % 2 = 1)
        rw [he, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hbit]
    · simp only [Fin.val_last, show k + 1 - 1 - k = 0 by omega, Nat.testBit_zero]
      by_cases hb : r % 2 = 1
      · simp [hb]
      · have hb0 : r % 2 = 0 := by omega
        simp [hb0, F5N.toF_sub, F5N.toF_one]

def makeBuckets (l : List F5N) : List (List F5N) :=
  List.ofFn fun b : Fin 32 => (l.drop (32 * b.val)).take 32

def bucketAt (bs : List (List F5N)) (r : ℕ) : F5N :=
  (bs.getD (r / 32) []).getD (r % 32) F5N.zero

theorem bucketAt_eq (l : List F5N) (r : ℕ) (hr : r < 1024) :
    bucketAt (makeBuckets l) r = l.getD r F5N.zero := by
  unfold bucketAt makeBuckets
  have hb : r / 32 < 32 := by omega
  have hm : r % 32 < 32 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hb, ↓reduceDIte, Option.getD_some,
    List.getElem?_take_of_lt hm, List.getElem?_drop]
  congr 1; congr 1; omega

def lineStepN (acc : List F5N) (dk : F5N) : List F5N :=
  acc ++ acc.map (fun v => F5N.mul v dk)

theorem lineStepN_length (acc : List F5N) (dk : F5N) :
    (lineStepN acc dk).length = 2 * acc.length := by
  unfold lineStepN; rw [List.length_append, List.length_map]; omega

theorem lineStepN_getD (acc : List F5N) (dk : F5N) (m : ℕ) (hm : m < 2 * acc.length) :
    (lineStepN acc dk).getD m F5N.zero =
      if m < acc.length then acc.getD m F5N.zero
      else F5N.mul (acc.getD (m - acc.length) F5N.zero) dk := by
  unfold lineStepN
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i hlt; rw [List.getElem?_append_left hlt]
  · rename_i hge
    have hle : acc.length ≤ m := Nat.le_of_not_lt hge
    have hlt2 : m - acc.length < acc.length := by omega
    rw [List.getElem?_append_right hle, List.getElem?_map,
      List.getElem?_eq_getElem hlt2, Option.map_some, Option.getD_some, Option.getD_some]

def dblIterN (a : F5N) : ℕ → F5N
  | 0 => a
  | k + 1 => let y := dblIterN a k; F5N.sub (F5N.mulM 2 (F5N.mul y y)) F5N.one

theorem dblIterN_toF (a : F5N) (k : ℕ) :
    (dblIterN a k).toF = (fun y : F => 2 * y ^ 2 - 1)^[k] a.toF := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dblIterN, Function.iterate_succ_apply', ← ih, F5N.toF_sub, F5N.toF_mulM, F5N.toF_mul, F5N.toF_one]
    simp only [Nat.cast_ofNat, map_ofNat]; ring

def lineTableN (a : F5N) : ℕ → List F5N
  | 0 => [F5N.one]
  | k + 1 => lineStepN (lineTableN a k) (dblIterN a k)

theorem lineTableN_length (a : F5N) (k : ℕ) : (lineTableN a k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lineTableN, lineStepN_length, ih, pow_succ']

theorem lineTableN_toF (a : F5N) : ∀ (k m : ℕ), m < 2 ^ k →
    ((lineTableN a k).getD m F5N.zero).toF = V2.ZK.Concrete.line a.toF m k
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; simp [lineTableN, V2.ZK.Concrete.line, F5N.toF_one]
  | k + 1, m, hm => by
    rw [lineTableN, lineStepN_getD _ _ m (by rw [lineTableN_length]; rw [pow_succ'] at hm; omega),
      lineTableN_length]
    unfold V2.ZK.Concrete.line
    rw [Finset.prod_range_succ]
    have hbit : m.testBit k = decide (2 ^ k ≤ m) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hm2 : m < 2 ^ k * 2 := by simpa [pow_succ] using hm
      have hqlt : m / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by linarith)
      by_cases hle : 2 ^ k ≤ m
      · have hq1 : m / 2 ^ k = 1 := by
          have hge1 : 1 ≤ m / 2 ^ k := Nat.div_pos hle (by positivity)
          omega
        simp [hle, hq1]
      · have hq0 : m / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        simp [hle, hq0]
    by_cases hlt : m < 2 ^ k
    · have hge : ¬ 2 ^ k ≤ m := by omega
      simp only [hlt, ↓reduceIte, hbit, hge, decide_false, Bool.false_eq_true, mul_one]
      exact lineTableN_toF a k m hlt
    · have hle : 2 ^ k ≤ m := by omega
      have hsub : m - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hm; omega
      simp only [hlt, ↓reduceIte, hbit, hle, decide_true, F5N.toF_mul, dblIterN_toF]
      rw [lineTableN_toF a k (m - 2 ^ k) hsub]
      congr 1
      unfold V2.ZK.Concrete.line
      apply Finset.prod_congr rfl; intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have htb : (m - 2 ^ k).testBit j = m.testBit j := by
        have hdiv : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h1 : m / 2 ^ j = (m - 2 ^ k) / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
          have hsum' : m = (m - 2 ^ k) + 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
            rw [← hdiv, Nat.sub_add_cancel hle]
          calc m / 2 ^ j
            _ = ((m - 2 ^ k) + 2 ^ j * (2 * 2 ^ (k - j - 1))) / 2 ^ j := congrArg (· / 2 ^ j) hsum'
            _ = (m - 2 ^ k) / 2 ^ j + 2 * 2 ^ (k - j - 1) := Nat.add_mul_div_left _ _ (by positivity)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1,
          Nat.add_mul_mod_self_left]
      rw [htb]

/-! ### 2. Concrete challenge vectors, OOD inverses, and table definitions -/

def wMaskedN (i : Fin 10) : F5N := coinF5N (53 + 3 * i.val)
def wEqN (i : Fin 10) : F5N := coinF5N (17 + 3 * i.val)
def wFinalN (j : Fin 6) : F5N := coinF5N (173 + 3 * j.val)

def shiftedN (r : ℕ) (i : Fin 10) : F5N :=
  let xi := wMaskedN i
  let carry := F5N.prodList (List.ofFn fun j : Fin 10 => if i < j then wMaskedN j else F5N.one)
  if r = 0 then xi
  else if r = 1 then F5N.sub (F5N.add xi carry) (F5N.mulM 2 (F5N.mul xi carry))
  else if i.val = 6 ∨ i.val = 7 then F5N.sub F5N.one xi else xi

def invDen0N : F5N := """ + fmt_f5(inv_dens[0]) + """
def invDen1N : F5N := """ + fmt_f5(inv_dens[1]) + """
def invDen2N : F5N := """ + fmt_f5(inv_dens[2]) + """

def oodParamsN (k : Fin 3) : F5N × F5N :=
  let t := coinF5N (83 + k.val)
  let inv := match k.val with | 0 => invDen0N | 1 => invDen1N | _ => invDen2N
  let t2 := F5N.mul t t
  (F5N.mul (F5N.sub F5N.one t2) inv, F5N.mul (F5N.mulM 2 t) inv)

def oodFullN (k : Fin 3) : List F5N :=
  let (a, b) := oodParamsN k
  (lineTableN a 9).flatMap fun v => [v, F5N.mul v b]

/-! ### 3. Precomputed literal tables (verified ONCE by `decide +kernel`) -/

""")

    for b in range(4):
        out.append(f"def ans{b}Lit : List F5N := {fmt_list(ans_lit[b])}\n\n")
    out.append(f"def locSelLit : List F5N := {fmt_list(loc_sel)}\n\n")
    out.append(f"def blkSelLit : List F5N := {fmt_list(blk_sel)}\n\n")
    out.append(f"def eq6Lit : List F5N := {fmt_list(eq6_tab)}\n\n")
    out.append(f"def selBucketsLit : List (List F5N) := {fmt_buckets(sel_tab)}\n\n")
    out.append(f"def w0BktLit : List (List F5N) := {fmt_buckets(w0_tab)}\n\n")
    out.append(f"def w1BktLit : List (List F5N) := {fmt_buckets(w1_tab)}\n\n")
    out.append(f"def w2BktLit : List (List F5N) := {fmt_buckets(w2_tab)}\n\n")
    out.append(f"def ood0BktLit : List (List F5N) := {fmt_buckets(ood_tabs[0])}\n\n")
    out.append(f"def ood1BktLit : List (List F5N) := {fmt_buckets(ood_tabs[1])}\n\n")
    out.append(f"def ood2BktLit : List (List F5N) := {fmt_buckets(ood_tabs[2])}\n\n")

    out.append("""theorem ans0Lit_ok : (List.ofFn fun c : Fin 30 => wAnsN 0 c) = ans0Lit := by decide +kernel
theorem ans1Lit_ok : (List.ofFn fun c : Fin 30 => wAnsN 1 c) = ans1Lit := by decide +kernel
theorem ans2Lit_ok : (List.ofFn fun c : Fin 30 => wAnsN 2 c) = ans2Lit := by decide +kernel
theorem ans3Lit_ok : (List.ofFn fun c : Fin 30 => wAnsN 3 c) = ans3Lit := by decide +kernel
theorem locSelLit_ok : tensorTable (List.ofFn fun i : Fin 4 => wMaskedN ⟨6 + i.val, by omega⟩) = locSelLit := by decide +kernel
theorem blkSelLit_ok : tensorTable (List.ofFn fun i : Fin 6 => wMaskedN ⟨i.val, by omega⟩) = blkSelLit := by decide +kernel
theorem eq6Lit_ok : tensorTable (List.ofFn fun i : Fin 6 => wFinalN ⟨5 - i.val, by omega⟩) = eq6Lit := by decide +kernel
theorem selBucketsLit_ok : makeBuckets (tensorTable (List.ofFn wMaskedN)) = selBucketsLit := by decide +kernel
theorem w0BktLit_ok : makeBuckets (tensorTable (List.ofFn (shiftedN 0))) = w0BktLit := by decide +kernel
theorem w1BktLit_ok : makeBuckets (tensorTable (List.ofFn (shiftedN 1))) = w1BktLit := by decide +kernel
theorem w2BktLit_ok : makeBuckets (tensorTable (List.ofFn (shiftedN 2))) = w2BktLit := by decide +kernel
theorem ood0BktLit_ok : makeBuckets (oodFullN 0) = ood0BktLit := by decide +kernel
theorem ood1BktLit_ok : makeBuckets (oodFullN 1) = ood1BktLit := by decide +kernel
theorem ood2BktLit_ok : makeBuckets (oodFullN 2) = ood2BktLit := by decide +kernel

theorem ansLit_toF (b : Fin 4) (c : Fin 30) :
    ((match b.val with | 0 => ans0Lit | 1 => ans1Lit | 2 => ans2Lit | _ => ans3Lit).getD c.val F5N.zero).toF =
      wMsg.answers (Fin.castLE (by decide) b) c := by
  have hof (l : List F5N) (i : Fin 4) (hl : (List.ofFn fun col : Fin 30 => wAnsN (Fin.castLE (by decide) i) col) = l) :
      (l.getD c.val F5N.zero).toF = wMsg.answers (Fin.castLE (by decide) i) c := by
    change _ = wClaim.messages.answers (Fin.castLE (by decide) i) c
    rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left c.isLt, Option.getD_some,
      Fin.eta, wAns_eq]
  fin_cases b
  · exact hof ans0Lit 0 ans0Lit_ok
  · exact hof ans1Lit 1 ans1Lit_ok
  · exact hof ans2Lit 2 ans2Lit_ok
  · exact hof ans3Lit 3 ans3Lit_ok

theorem selLit_toF (r : ℕ) (hr : r < 1024) :
    (bucketAt selBucketsLit r).toF = Payment.selector (wAtt.w .masked) r := by
  rw [← selBucketsLit_ok, bucketAt_eq _ r hr, tensorTable_toF 10 wMaskedN r hr]
  unfold Payment.selector
  apply Finset.prod_congr rfl; intro i _
  rw [w_masked withdrawalLeaves i, wMaskedN, coinF5N_toF]

theorem locSelLit_toF (r : ℕ) (hr : r < 16) :
    (locSelLit.getD r F5N.zero).toF = Payment.localSelector (wAtt.w .masked) r := by
  rw [← locSelLit_ok, tensorTable_toF 4 _ r hr]
  unfold Payment.localSelector
  apply Finset.prod_congr rfl; intro i _
  rw [w_masked withdrawalLeaves ⟨6 + i.val, by omega⟩, wMaskedN, coinF5N_toF]

theorem blkSelLit_toF (r : ℕ) (hr : r < 64) :
    (blkSelLit.getD r F5N.zero).toF = Payment.blockSelector (wAtt.w .masked) r := by
  rw [← blkSelLit_ok, tensorTable_toF 6 _ r hr]
  unfold Payment.blockSelector
  apply Finset.prod_congr rfl; intro i _
  rw [w_masked withdrawalLeaves ⟨i.val, by omega⟩, wMaskedN, coinF5N_toF]

theorem eq6Lit_toF (t : ℕ) (ht : t < 64) :
    (eq6Lit.getD t F5N.zero).toF =
      eqProd (fun k => if hk : k < 6 then (wAtt.w .finalRounds : Fin 6 → F) ⟨k, hk⟩ else 0) 6 t := by
  rw [← eq6Lit_ok, tensorTable_toF 6 _ t ht]
  have heq : ∀ (n : ℕ) (hn : n ≤ 6),
      eqProd (fun k => if hk : k < 6 then (wAtt.w .finalRounds : Fin 6 → F) ⟨k, hk⟩ else 0) n t =
      ∏ k : Fin n, if t.testBit k.val then (wFinalN ⟨k.val, lt_of_lt_of_le k.isLt hn⟩).toF
                   else 1 - (wFinalN ⟨k.val, lt_of_lt_of_le k.isLt hn⟩).toF := by
    intro n
    induction n with
    | zero => intro _; simp [eqProd]
    | succ n ih =>
      intro hn
      rw [eqProd, ih (by omega), Fin.prod_univ_castSucc]
      congr 1
      have hlt6 : n < 6 := by omega
      simp only [Fin.val_last, dite_eq_left hlt6, w_finalRounds withdrawalLeaves, wFinalN, ← coinF5N_toF]
  rw [heq 6 le_rfl]
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := fun i => ⟨5 - i.val, by omega⟩
      invFun := fun i => ⟨5 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  exact Finset.prod_equiv e (fun _ => by simp) (fun i _ => rfl)

theorem invDen_checks :
    F5N.mul (F5N.add F5N.one (F5N.mul (coinF5N 83) (coinF5N 83))) invDen0N = F5N.one ∧
    F5N.mul (F5N.add F5N.one (F5N.mul (coinF5N 84) (coinF5N 84))) invDen1N = F5N.one ∧
    F5N.mul (F5N.add F5N.one (F5N.mul (coinF5N 85) (coinF5N 85))) invDen2N = F5N.one := by
  decide +kernel

theorem invDen_eq (k : Fin 3) :
    let t := coinF5N (83 + k.val)
    let inv := match k.val with | 0 => invDen0N | 1 => invDen1N | _ => invDen2N
    (1 + t.toF ^ 2)⁻¹ = inv.toF := by
  fin_cases k
  · apply inv_eq_of_mul_eq_one_right
    have h := congrArg F5N.toF invDen_checks.1
    rw [F5N.toF_mul, F5N.toF_add, F5N.toF_one, F5N.toF_mul, ← sq] at h; exact h
  · apply inv_eq_of_mul_eq_one_right
    have h := congrArg F5N.toF invDen_checks.2.1
    rw [F5N.toF_mul, F5N.toF_add, F5N.toF_one, F5N.toF_mul, ← sq] at h; exact h
  · apply inv_eq_of_mul_eq_one_right
    have h := congrArg F5N.toF invDen_checks.2.2
    rw [F5N.toF_mul, F5N.toF_add, F5N.toF_one, F5N.toF_mul, ← sq] at h; exact h

theorem shiftedN_toF (r : ℕ) (i : Fin 10) :
    (shiftedN r i).toF = V2.ZK.Concrete.shifted ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ r i := by
  unfold shiftedN V2.ZK.Concrete.shifted
  have hcarry : (F5N.prodList (List.ofFn fun j : Fin 10 => if i < j then wMaskedN j else F5N.one)).toF =
      ∏ j : Fin 10, if i < j then (wAtt.w .masked : Fin 10 → F) j else 1 := by
    rw [← F5N.toF_prod_fin]
    apply Finset.prod_congr rfl; intro j _
    split
    · rw [w_masked withdrawalLeaves j, wMaskedN, coinF5N_toF]
    · exact F5N.toF_one
  have hxi : (wMaskedN i).toF = (wAtt.w .masked : Fin 10 → F) i := by
    rw [w_masked withdrawalLeaves i, wMaskedN, coinF5N_toF]
  split_ifs
  · exact hxi
  · simp only [hxi, hcarry, F5N.toF_sub, F5N.toF_add, F5N.toF_mulM, F5N.toF_mul,
      Nat.cast_ofNat, map_ofNat]; ring
  · simp only [hxi, F5N.toF_sub, F5N.toF_one]
  · exact hxi

theorem wBktLit_toF (r : Fin 3) (idx : ℕ) (_hidx : idx < 1024) :
    (bucketAt (match r.val with | 0 => w0BktLit | 1 => w1BktLit | _ => w2BktLit)
      (V2.ZK.Concrete.row idx)).toF =
      V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ r.val idx := by
  have hrow_lt : V2.ZK.Concrete.row idx < 1024 := by unfold V2.ZK.Concrete.row; omega
  have hgen (k : ℕ) (hk : k < 3) :
      (bucketAt (makeBuckets (tensorTable (List.ofFn (shiftedN k)))) (V2.ZK.Concrete.row idx)).toF =
        V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ k idx := by
    rw [bucketAt_eq _ _ hrow_lt, tensorTable_toF 10 (shiftedN k) _ hrow_lt]
    unfold V2.ZK.Concrete.weights
    simp only [hk, ↓reduceIte]
    apply Finset.prod_congr rfl; intro i _
    rw [shiftedN_toF]
  fin_cases r
  · rw [← w0BktLit_ok]; exact hgen 0 (by decide)
  · rw [← w1BktLit_ok]; exact hgen 1 (by decide)
  · rw [← w2BktLit_ok]; exact hgen 2 (by decide)

theorem oodBktLit_toF (k : Fin 3) (idx : ℕ) (hidx : idx < 1024) :
    (bucketAt (match k.val with | 0 => ood0BktLit | 1 => ood1BktLit | _ => ood2BktLit) idx).toF =
      circleOodWeight (coinF5N (83 + k.val)).toF idx := by
  have hgen : (bucketAt (makeBuckets (oodFullN k)) idx).toF =
      circleOodWeight (coinF5N (83 + k.val)).toF idx := by
    rw [bucketAt_eq _ idx hidx]
    unfold oodFullN
    have hget : ∀ (xs : List F5N) (b : F5N) (j : ℕ), j < 2 * xs.length →
        (xs.flatMap fun v => [v, F5N.mul v b]).getD j F5N.zero =
          if j % 2 = 0 then xs.getD (j / 2) F5N.zero else F5N.mul (xs.getD (j / 2) F5N.zero) b := by
      intro xs b
      induction xs with
      | nil => intro j hj; simp at hj
      | cons x rest ih =>
        intro j hj
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        match j with
        | 0 => simp
        | 1 => simp
        | j + 2 =>
          have hj' : j < 2 * rest.length := by simp only [List.length_cons] at hj; omega
          have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
          have hmod : (j + 2) % 2 = j % 2 := by omega
          simp only [List.getD_cons_succ, hdiv, hmod]
          exact ih j hj'
    have hlen : (lineTableN (oodParamsN k).1 9).length = 512 := by rw [lineTableN_length]; decide
    rw [hget _ _ idx (by omega)]
    have ha : (oodParamsN k).1.toF =
        (1 - (coinF5N (83 + k.val)).toF ^ 2) / (1 + (coinF5N (83 + k.val)).toF ^ 2) := by
      unfold oodParamsN; dsimp only
      rw [F5N.toF_mul, F5N.toF_sub, F5N.toF_one, F5N.toF_mul, ← sq, ← invDen_eq k, div_eq_mul_inv]
    have hb : (oodParamsN k).2.toF =
        (2 * (coinF5N (83 + k.val)).toF) / (1 + (coinF5N (83 + k.val)).toF ^ 2) := by
      unfold oodParamsN; dsimp only
      rw [F5N.toF_mul, F5N.toF_mulM, ← invDen_eq k, div_eq_mul_inv]
      simp only [Nat.cast_ofNat, map_ofNat]
    unfold circleOodWeight; dsimp only
    split
    · rw [lineTableN_toF _ 9 (idx / 2) (by omega), ha, mul_one]
    · rw [F5N.toF_mul, lineTableN_toF _ 9 (idx / 2) (by omega), ha, hb]
  fin_cases k
  · rw [← ood0BktLit_ok]; exact hgen
  · rw [← ood1BktLit_ok]; exact hgen
  · rw [← ood2BktLit_ok]; exact hgen

#print axioms selLit_toF
#print axioms eq6Lit_toF
#print axioms wBktLit_toF
#print axioms oodBktLit_toF
end V2Model.Model5.Replay
""")

    dst = ROOT / "model5" / "ReplayTables.lean"
    dst.write_text("".join(out))
    print(f"Wrote {dst} ({dst.stat().st_size} bytes)")

if __name__ == "__main__":
    main()
