#!/usr/bin/env python3
"""Generate RealWithdrawalWitness.lean proving HonestInputPrecondition satisfiability
on the real V2-PIN-5 withdrawal fixture (`step3_withdrawal_C1_to_C2`).

Reads the pinned binary statement (`docs/v2-128/b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin`),
witness values (`docs/v2-128/extract5/WithdrawalFields.lean`), and Poseidon24 constants
(`docs/v2-128/lean436/P6/Parameters.lean`), checks every intermediate Poseidon24 digest in Python,
and emits a kernel-checked Lean proof with zero `sorry` and zero `native_decide`.
"""
from __future__ import annotations

import ast
import re
import struct
import sys
from pathlib import Path

P = (1 << 31) - 1
HERE = Path(__file__).resolve().parent
V2 = HERE.parent


def load_poseidon_params() -> tuple[list[list[int]], list[int], list[list[int]]]:
    params = (V2 / "lean436" / "P6" / "Parameters.lean").read_text()
    fc = ast.literal_eval(
        re.search(r"def fullConstants : List \(List ℕ\) :=\s*(\[\[.*?\]\])", params, re.S).group(1)
    )
    pc = ast.literal_eval(
        re.search(r"def partialConstants : List ℕ :=\s*(\[.*?\])", params, re.S).group(1)
    )
    er = ast.literal_eval(
        re.search(r"def emptyRoots : List \(List ℕ\) :=\s*(\[\[.*?\]\])", params, re.S).group(1)
    )
    assert len(fc) == 8 and len(pc) == 22 and len(er) == 21
    return fc, pc, er


def ext_linear(z: list[int]) -> list[int]:
    mixed = []
    for i in range(24):
        j = 4 * (i // 4)
        a, b, c, d = z[j], z[j + 1], z[j + 2], z[j + 3]
        r = i % 4
        if r == 0:
            v = 2 * a + 3 * b + c + d
        elif r == 1:
            v = a + 2 * b + 3 * c + d
        elif r == 2:
            v = a + b + 2 * c + 3 * d
        else:
            v = 3 * a + b + c + 2 * d
        mixed.append(v % P)
    col = [
        (mixed[c] + mixed[4 + c] + mixed[8 + c] + mixed[12 + c] + mixed[16 + c] + mixed[20 + c]) % P
        for c in range(4)
    ]
    return [(mixed[i] + col[i % 4]) % P for i in range(24)]


def pow5(x: int) -> int:
    x1 = x % P
    x2 = (x1 * x1) % P
    x4 = (x2 * x2) % P
    return (x4 * x1) % P


def full_round(rc: list[int], z: list[int]) -> list[int]:
    return ext_linear([pow5(z[i] + rc[i]) for i in range(24)])


def int_round(rc: int, z: list[int]) -> list[int]:
    y0 = pow5(z[0] + rc)
    y = [y0] + [z[i] % P for i in range(1, 24)]
    s = sum(y) % P
    out = [(s + 2 * P - 2 * y0) % P]
    for i in range(1, 24):
        out.append((s + y[i] * (1 << (i - 1))) % P)
    return out


def permute24(fc: list[list[int]], pc: list[int], z: list[int]) -> list[int]:
    z = ext_linear(z)
    for r in range(4):
        z = full_round(fc[r], z)
    for r in range(22):
        z = int_round(pc[r], z)
    for r in range(4):
        z = full_round(fc[4 + r], z)
    return z


def sponge(fc: list[list[int]], pc: list[int], dom: int, xs: list[int]) -> list[int]:
    st = [0] * 24
    st[14] = dom % P
    st[15] = len(xs) % P
    n = min(14, len(xs))
    for i in range(n):
        st[i] = (st[i] + xs[i]) % P
    st = permute24(fc, pc, st)
    if len(xs) > 14:
        for i in range(len(xs) - 14):
            st[i] = (st[i] + xs[14 + i]) % P
        st = permute24(fc, pc, st)
    return st


def squeeze(fc: list[list[int]], pc: list[int], st: list[int], dom: int) -> list[int]:
    st2 = list(st)
    st2[0] = (st2[0] + dom) % P
    out = permute24(fc, pc, st2)
    return [out[i + 10 if i < 4 else i - 4] for i in range(10)]


def node_compress(fc: list[list[int]], pc: list[int], l: list[int], r: list[int]) -> list[int]:
    return permute24(fc, pc, l + r + [0, 0, 0, 0x41531005])[:10]


def pair_leaf(fc: list[list[int]], pc: list[int], l: list[int], r: list[int], occ: bool) -> list[int]:
    return permute24(fc, pc, l + r + [0, 0, 1 if occ else 0, 0x41531006])[:10]


def fmt_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def generate(out_dir: Path) -> None:
    fc, pc, empty_roots = load_poseidon_params()
    s3 = (V2 / "b3replay" / "chain-fixtures" / "step3_withdrawal_C1_to_C2.statement.bin").read_bytes()
    assert len(s3) == 2037 and s3[:8] == b"ASF24V01" and s3[8:16] == b"ASP24WD1"

    def u32x10(off: int) -> list[int]:
        return list(struct.unpack_from("<10I", s3, off))

    pool = list(s3[16:48])
    domain = list(s3[48:80])
    anchor_seq = struct.unpack_from("<Q", s3, 80)[0]
    asset = struct.unpack_from("<I", s3, 88)[0]
    anchor = u32x10(92)
    nullifier = u32x10(132)
    amount = struct.unpack_from("<I", s3, 172)[0]
    dest = list(s3[176:208])
    change_cm = u32x10(212)
    fee = struct.unpack_from("<I", s3, 252)[0]
    payout = list(s3[256:288])
    delivery = list(s3[288:320])
    output_lane = s3[324]
    ckpt_seq = struct.unpack_from("<Q", s3, 325)[0]
    snap_seq = struct.unpack_from("<Q", s3, 333)[0]
    snap_npi = struct.unpack_from("<Q", s3, 341)[0]
    snap_root = u32x10(349)
    snap_f0 = u32x10(389)
    after_npi = struct.unpack_from("<Q", s3, 1189)[0]
    after_root = u32x10(1197)
    after_f1 = u32x10(1237 + 40)

    assert (anchor_seq, asset, amount, fee) == (1, 77, 250, 37)
    assert (output_lane, ckpt_seq, snap_seq, snap_npi, after_npi) == (3, 1, 1, 1, 2)
    for j in range(1, 20):
        assert u32x10(389 + 40 * j) == empty_roots[j]
    for j in range(20):
        if j != 1:
            assert u32x10(1237 + 40 * j) == empty_roots[j]

    wf = (V2 / "extract5" / "WithdrawalFields.lean").read_text()
    sibs = ast.literal_eval(re.search(r"def siblings : List \(List ℕ\) := (\[\[.*?\]\])", wf).group(1))
    nk = ast.literal_eval(re.search(r"sk := dig (\[.*?\])", wf).group(1))
    salt = ast.literal_eval(re.search(r"salt := dig (\[.*?\])", wf).group(1))
    change_owner = ast.literal_eval(re.search(r"changeOwner := dig (\[.*?\])", wf).group(1))
    change_salt_exp = ast.literal_eval(re.search(r"changeSalt := dig (\[.*?\])", wf).group(1))
    pair_m = re.search(r"pair := ⟨dig (\[.*?\]), dig (\[.*?\]), true⟩", wf)
    first_cm = ast.literal_eval(pair_m.group(1))
    second_cm = ast.literal_eval(pair_m.group(2))
    assert sibs[0] == first_cm
    mem_sibs = sibs[1:21]
    super_sibs = sibs[21:24]

    owner_st = sponge(fc, pc, 0x41530001, nk)
    owner_key = owner_st[:10]
    in_note_st = sponge(fc, pc, 0x41530003, owner_key + salt + [363, 77])
    assert in_note_st[:10] == second_cm
    nf_st = sponge(fc, pc, 0x41530002, nk + salt)
    assert nf_st[:10] == nullifier
    ch_salt = squeeze(fc, pc, nf_st, 0x41530007)
    assert ch_salt == change_salt_exp
    ch_note_st = sponge(fc, pc, 0x41530003, change_owner + ch_salt + [76, 77])
    assert ch_note_st[:10] == change_cm

    mem_nodes = [pair_leaf(fc, pc, first_cm, second_cm, True)]
    for i in range(20):
        bit = (1 >> i) & 1
        nxt = (
            node_compress(fc, pc, mem_nodes[-1], mem_sibs[i])
            if bit == 0
            else node_compress(fc, pc, mem_sibs[i], mem_nodes[-1])
        )
        mem_nodes.append(nxt)
    sup_nodes = [mem_nodes[-1]]
    for i in range(3):
        bit = (2 >> i) & 1
        nxt = (
            node_compress(fc, pc, sup_nodes[-1], super_sibs[i])
            if bit == 0
            else node_compress(fc, pc, super_sibs[i], sup_nodes[-1])
        )
        sup_nodes.append(nxt)
    assert sup_nodes[-1] == anchor

    new_leaf = pair_leaf(fc, pc, change_cm, [0] * 10, False)
    app_nodes = [new_leaf]
    app_nodes.append(node_compress(fc, pc, snap_f0, new_leaf))
    assert app_nodes[1] == after_f1
    for i in range(1, 20):
        app_nodes.append(node_compress(fc, pc, app_nodes[-1], empty_roots[i]))
    assert app_nodes[20] == after_root

    lines: list[str] = []
    lines.append("""import HonestPremises
import ClientAppend
noncomputable section
namespace V2.ClientProof.RealWitness
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_types
open aspis_statement.poseidon24
open V2.ClientProof V2.ClientProof.Construction V2.Funds.BoundedCollision
open V2.ClientProof.Perm (State24 DigestCanonical digest24OfArray
  state24OfArray digestOfState24 extLinear24 fullRound24
  internalRound24 intLinear24 intRc24 applyFullRounds24 applyInternalRounds24 nodeCompress)
open V2.Sound V2.Sound.IOP V2.Sound.RO.Exchange.Strict
open ZK3.Campaign.Seeded.Online Coupling.R3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! ## 1. Fast Computable `Nat` Evaluator for `Perm.permute24` -/

private def tabAux {α : Type} (f : Nat → α) : Nat → Nat → List α → List α
  | 0, _, acc => acc.reverse
  | k + 1, i, acc => tabAux f k (i + 1) (f i :: acc)

private def tab {α : Type} (n : Nat) (f : Nat → α) : List α :=
  tabAux f n 0 []

private theorem tabAux_eq {α : Type} (f : Nat → α) :
    ∀ k i acc, tabAux f k i acc = acc.reverse ++ List.ofFn (fun j : Fin k => f (i + j.val))
  | 0, i, acc => by simp [tabAux]
  | k + 1, i, acc => by
    simp only [tabAux, tabAux_eq, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.ofFn_succ, Nat.add_zero]
    congr 1
    apply congrArg List.ofFn
    funext j
    simp only [Fin.val_succ]
    congr 1; omega

private theorem tab_eq_ofFn {α : Type} (n : Nat) (f : Nat → α) :
    tab n f = List.ofFn (fun j : Fin n => f j.val) := by
  unfold tab; rw [tabAux_eq]; simp

private def extLinear24Nat (z : List Nat) : List Nat :=
  let m : Nat → Nat := fun i =>
    let j := 4 * (i / 4)
    let a := z.getD j 0
    let b := z.getD (j + 1) 0
    let c := z.getD (j + 2) 0
    let d := z.getD (j + 3) 0
    (match i % 4 with
     | 0 => 2 * a + 3 * b + c + d
     | 1 => a + 2 * b + 3 * c + d
     | 2 => a + b + 2 * c + 3 * d
     | _ => 3 * a + b + c + 2 * d) % P24
  let mixed := tab 24 m
  let colSum := fun c =>
    (mixed.getD c 0 + mixed.getD (4 + c) 0 + mixed.getD (8 + c) 0 +
     mixed.getD (12 + c) 0 + mixed.getD (16 + c) 0 + mixed.getD (20 + c) 0) % P24
  tab 24 (fun i => (mixed.getD i 0 + colSum (i % 4)) % P24)

private def pow5M31 (x : Nat) : Nat :=
  let x1 := x % P24
  let x2 := (x1 * x1) % P24
  let x4 := (x2 * x2) % P24
  (x4 * x1) % P24

private def fullRound24Nat (rc : List Nat) (z : List Nat) : List Nat :=
  extLinear24Nat (tab 24 (fun i => pow5M31 (z.getD i 0 + rc.getD i 0)))

private def internalRound24Nat (rc : Nat) (z : List Nat) : List Nat :=
  let y0 := pow5M31 (z.getD 0 0 + rc)
  let y := tab 24 (fun i => if i = 0 then y0 else z.getD i 0 % P24)
  let s := (y.foldl (· + ·) 0) % P24
  tab 24 (fun i =>
    if i = 0 then (s + 2 * P24 - 2 * y0) % P24
    else (s + (y.getD i 0) * (2 ^ (i - 1))) % P24)

private def permute24Nat (z : List Nat) : List Nat :=
  let z0 := extLinear24Nat z
  let z1 := (List.range 4).foldl
    (fun acc r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[r]?.getD []) acc) z0
  let z2 := (List.range 22).foldl
    (fun acc r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[r]?.getD 0) acc) z1
  (List.range 4).foldl
    (fun acc r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[4 + r]?.getD []) acc) z2

private def nodeCompressNat (l r : List Nat) : List Nat :=
  let st := tab 24 (fun i =>
    if i < 10 then l.getD i 0
    else if i < 20 then r.getD (i - 10) 0
    else if i = 23 then 0x41531005
    else 0)
  (permute24Nat st).take 10

private def pairLeafNat (l r : List Nat) (occ : Bool) : List Nat :=
  let st := tab 24 (fun i =>
    if i < 10 then l.getD i 0
    else if i < 20 then r.getD (i - 10) 0
    else if i = 22 then (if occ then 1 else 0)
    else if i = 23 then 0x41531006
    else 0)
  (permute24Nat st).take 10

private def absorbNat (st xs : List Nat) (off len : Nat) : List Nat :=
  tab 24 (fun i =>
    if i < len then (st.getD i 0 + xs.getD (off + i) 0) % P24
    else st.getD i 0 % P24)

private def spongeNat (dom : Nat) (xs : List Nat) : List Nat :=
  let init := tab 24 (fun i => if i = 15 then xs.length else if i = 14 then dom else 0)
  let first := permute24Nat (absorbNat init xs 0 (min 14 xs.length))
  if xs.length ≤ 14 then first
  else permute24Nat (absorbNat first xs 14 (xs.length - 14))

private def squeezeNat (st : List Nat) (dom : Nat) : List Nat :=
  let bumped := tab 24 (fun i => if i = 0 then (st.getD 0 0 + dom) % P24 else st.getD i 0 % P24)
  let out := permute24Nat bumped
  tab 10 (fun i => out.getD (if i < 4 then i + 10 else i - 4) 0)

private def state24OfList (z : List Nat) : State24 :=
  fun i => (z.getD i.val 0 : M24)

private def digest24OfList (z : List Nat) : Digest24 :=
  fun i => (z.getD i.val 0 : M24)

private theorem getD_ofFn_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD, hi]

private theorem zmod_natCast_mod_P24 (n : Nat) : ((n % P24 : Nat) : M24) = (n : M24) :=
  ZMod.natCast_mod n P24

private theorem p24_cast_zero : (P24 : M24) = 0 := by
  change ((P24 : Nat) : ZMod P24) = 0
  exact ZMod.natCast_self P24

private def extMixed24 (z : State24) (i : Fin 24) : M24 :=
  let j := 4 * (i.val / 4)
  let a := z ⟨j, by omega⟩
  let b := z ⟨j + 1, by omega⟩
  let c := z ⟨j + 2, by omega⟩
  let d := z ⟨j + 3, by omega⟩
  match i.val % 4 with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

private theorem extLinear24Nat_correct (z : List Nat) :
    state24OfList (extLinear24Nat z) = extLinear24 (state24OfList z) := by
  funext i
  unfold state24OfList extLinear24Nat extLinear24
  simp only [tab_eq_ofFn]
  rw [getD_ofFn_lt _ _ i.val i.isLt, zmod_natCast_mod_P24, Nat.cast_add, zmod_natCast_mod_P24]
  have hMix : ∀ k (hk : k < 24),
      (((List.ofFn (fun idx : Fin 24 =>
        (match idx.val % 4 with
         | 0 => 2 * z.getD (4 * (idx.val / 4)) 0 + 3 * z.getD (4 * (idx.val / 4) + 1) 0 +
                z.getD (4 * (idx.val / 4) + 2) 0 + z.getD (4 * (idx.val / 4) + 3) 0
         | 1 => z.getD (4 * (idx.val / 4)) 0 + 2 * z.getD (4 * (idx.val / 4) + 1) 0 +
                3 * z.getD (4 * (idx.val / 4) + 2) 0 + z.getD (4 * (idx.val / 4) + 3) 0
         | 2 => z.getD (4 * (idx.val / 4)) 0 + z.getD (4 * (idx.val / 4) + 1) 0 +
                2 * z.getD (4 * (idx.val / 4) + 2) 0 + 3 * z.getD (4 * (idx.val / 4) + 3) 0
         | _ => 3 * z.getD (4 * (idx.val / 4)) 0 + z.getD (4 * (idx.val / 4) + 1) 0 +
                z.getD (4 * (idx.val / 4) + 2) 0 + 2 * z.getD (4 * (idx.val / 4) + 3) 0) % P24)).getD k 0 : Nat) : M24) =
      extMixed24 (fun j : Fin 24 => (z.getD j.val 0 : M24)) ⟨k, hk⟩ := by
    intro k hk
    rw [getD_ofFn_lt _ _ k hk, zmod_natCast_mod_P24]
    unfold extMixed24
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> (simp only [h]; push_cast; ring)
  rw [hMix i.val i.isLt, Fin.sum_univ_six]
  simp only [Nat.cast_add, hMix _ (show i.val % 4 < 24 by omega),
    hMix _ (show 4 + i.val % 4 < 24 by omega), hMix _ (show 8 + i.val % 4 < 24 by omega),
    hMix _ (show 12 + i.val % 4 < 24 by omega), hMix _ (show 16 + i.val % 4 < 24 by omega),
    hMix _ (show 20 + i.val % 4 < 24 by omega)]
  unfold extMixed24
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 by rfl,
    show (4 : Fin 6).val = 4 by rfl, show (5 : Fin 6).val = 5 by rfl,
    Nat.mul_zero, Nat.zero_add]
  rfl

private theorem pow5M31_cast (x : Nat) : (pow5M31 x : M24) = (x : M24) ^ 5 := by
  unfold pow5M31; simp only [zmod_natCast_mod_P24, Nat.cast_mul]; ring

private theorem fullRound24Nat_correct (rc z : List Nat) :
    state24OfList (fullRound24Nat rc z) =
      fullRound24 (fun i => (rc.getD i.val 0 : M24)) (state24OfList z) := by
  unfold fullRound24Nat fullRound24
  rw [tab_eq_ofFn, extLinear24Nat_correct]
  congr 1; funext i; unfold state24OfList
  rw [getD_ofFn_lt _ _ i.val i.isLt, pow5M31_cast, Nat.cast_add]

private theorem foldl_add_eq_sum (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

private theorem internalRound24Nat_correct (rc : Nat) (z : List Nat) :
    state24OfList (internalRound24Nat rc z) = internalRound24 (rc : M24) (state24OfList z) := by
  funext i
  unfold state24OfList internalRound24Nat internalRound24 intLinear24
  simp only [tab_eq_ofFn]
  rw [getD_ofFn_lt _ _ i.val i.isLt]
  set y0 := pow5M31 (z.getD 0 0 + rc)
  have hy0Lt : y0 < P24 := by unfold y0 pow5M31; exact Nat.mod_lt _ (by unfold P24; decide)
  have hy0Cast : (y0 : M24) = ((z.getD 0 0 : M24) + (rc : M24)) ^ 5 := by
    unfold y0; rw [pow5M31_cast, Nat.cast_add]
  set y := List.ofFn (fun j : Fin 24 => if j.val = 0 then y0 else z.getD j.val 0 % P24)
  have hSum : ((y.foldl (· + ·) 0 % P24 : Nat) : M24) =
      ∑ j : Fin 24, (if j.val = 0 then ((z.getD j.val 0 : M24) + (rc : M24)) ^ 5 else (z.getD j.val 0 : M24)) := by
    rw [zmod_natCast_mod_P24, foldl_add_eq_sum, Nat.zero_add]
    have hListSum : (y.sum : M24) = ∑ j : Fin 24, ((if j.val = 0 then y0 else z.getD j.val 0 % P24 : Nat) : M24) := by
      unfold y; rw [List.sum_ofFn, Nat.cast_sum]
    rw [hListSum]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : j.val = 0
    · simp [hj, hy0Cast]
    · simp [hj]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; rw [zmod_natCast_mod_P24]
    have hSub : (y.foldl (· + ·) 0 % P24 + 2 * P24 - 2 * y0) + 2 * y0 =
        y.foldl (· + ·) 0 % P24 + 2 * P24 := by omega
    have hC : ((y.foldl (· + ·) 0 % P24 + 2 * P24 - 2 * y0 : Nat) : M24) + 2 * (y0 : M24) =
        ((y.foldl (· + ·) 0 % P24 : Nat) : M24) := by
      have h1 := congrArg (Nat.cast (R := M24)) hSub
      have hZero : ((2 * P24 : Nat) : M24) = 0 := by rw [Nat.cast_mul, p24_cast_zero, mul_zero]
      rw [Nat.cast_add, Nat.cast_add, hZero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    rw [hSum, hy0Cast] at hC; linear_combination hC
  · simp only [hi, ↓reduceIte]
    rw [zmod_natCast_mod_P24, Nat.cast_add, hSum, getD_ofFn_lt _ _ i.val i.isLt]
    simp only [hi, ↓reduceIte]
    rw [Nat.cast_mul, zmod_natCast_mod_P24, Nat.cast_pow, Nat.cast_ofNat]; ring

private theorem permute24Nat_correct (z : List Nat) :
    state24OfList (permute24Nat z) = Perm.permute24 (state24OfList z) := by
  unfold permute24Nat Perm.permute24
  have hFull4 : ∀ (start : Nat) (acc : List Nat),
      state24OfList ((List.range 4).foldl
        (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[start + r]?.getD []) a) acc) =
      applyFullRounds24 start 4 (state24OfList acc) := by
    intro start acc
    have hr : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil, applyFullRounds24, fullRound24Nat_correct, Nat.add_zero]
    rfl
  have hInt22 : ∀ (acc : List Nat),
      state24OfList ((List.range 22).foldl
        (fun a r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[r]?.getD 0) a) acc) =
      applyInternalRounds24 0 22 (state24OfList acc) := by
    have hGen : ∀ (k : Nat) (start : Nat) (acc : List Nat),
        state24OfList ((List.range k).foldl
          (fun a r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[start + r]?.getD 0) a) acc) =
        applyInternalRounds24 start k (state24OfList acc) := by
      intro k; induction k with
      | zero => intro start acc; rfl
      | succ k ih =>
        intro start acc
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hShift : (fun a r => internalRound24Nat
            (V2.Sound.IOP.Payment.partialConstants[start + (r + 1)]?.getD 0) a) =
          (fun a r => internalRound24Nat
            (V2.Sound.IOP.Payment.partialConstants[(start + 1) + r]?.getD 0) a) := by
          funext a r; congr 3; omega
        rw [hShift, ih (start + 1), internalRound24Nat_correct]
        simp only [applyInternalRounds24, Nat.add_zero, intRc24]
    intro acc; simpa only [Nat.zero_add] using hGen 22 0 acc
  have h0 : (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[r]?.getD []) a) =
      (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[0 + r]?.getD []) a) := by
    funext a r; simp
  rw [hFull4 4, hInt22, h0, hFull4 0, extLinear24Nat_correct]

private theorem nodeCompressNat_correct (l r : List Nat) :
    digest24OfList (nodeCompressNat l r) =
      nodeCompress (digest24OfList l) (digest24OfList r) := by
  funext i
  unfold digest24OfList nodeCompressNat nodeCompress digestOfState24
  rw [tab_eq_ofFn]
  set st := List.ofFn (fun j : Fin 24 =>
    if j.val < 10 then l.getD j.val 0
    else if j.val < 20 then r.getD (j.val - 10) 0
    else if j.val = 23 then 0x41531005
    else 0)
  have hTake : ((permute24Nat st).take 10).getD i.val 0 = (permute24Nat st).getD i.val 0 := by
    simp [List.getD, i.isLt]
  rw [hTake]
  change state24OfList (permute24Nat st) ⟨i.val, by omega⟩ = _
  rw [permute24Nat_correct]
  congr 1; funext j; unfold state24OfList st
  rw [getD_ofFn_lt _ _ j.val j.isLt]; split_ifs <;> simp

private def wordsVal (w : Words) : List Nat := w.val.map UScalar.val

private theorem digest24OfList_wordsVal (w : Words) :
    digest24OfList (wordsVal w) = digest24OfArray w := by
  funext i
  unfold digest24OfList wordsVal digest24OfArray
  simp [List.getD]

private theorem parent_eq_of_nat (l r out : Words) (co : DigestCanonical out)
    (h : nodeCompressNat (wordsVal l) (wordsVal r) = wordsVal out) :
    Path.parent l r = out := by
  obtain ⟨_, cp, ep⟩ := (node l r).choose_spec
  apply sameWords cp co
  rw [ep, ← digest24OfList_wordsVal l, ← digest24OfList_wordsVal r,
    ← nodeCompressNat_correct, h, digest24OfList_wordsVal]

private theorem pairLeafNat_correct (l r : Words) (b : Bool) :
    digest24OfList (pairLeafNat (wordsVal l) (wordsVal r) b) = Path.pairModel l r b := by
  funext i
  unfold digest24OfList pairLeafNat Path.pairModel digestOfState24
  rw [tab_eq_ofFn]
  set st := List.ofFn (fun j : Fin 24 =>
    if j.val < 10 then (wordsVal l).getD j.val 0
    else if j.val < 20 then (wordsVal r).getD (j.val - 10) 0
    else if j.val = 22 then (if b then 1 else 0)
    else if j.val = 23 then 0x41531006
    else 0)
  have hTake : ((permute24Nat st).take 10).getD i.val 0 = (permute24Nat st).getD i.val 0 := by
    simp [List.getD, i.isLt]
  rw [hTake]
  change state24OfList (permute24Nat st) ⟨i.val, by omega⟩ = _
  rw [permute24Nat_correct]
  congr 1; funext j; unfold state24OfList st
  rw [getD_ofFn_lt _ _ j.val j.isLt]
  unfold Path.pairInput wordAt wordsVal
  have hl : l.val.length = 10 := l.property
  have hr : r.val.length = 10 := r.property
  by_cases h10 : j.val < 10
  · simp only [h10, ↓reduceIte, List.getD, List.getElem?_map,
      List.getElem?_append_left (show j.val < (l.val ++ r.val).length by rw [List.length_append, hl, hr]; omega),
      List.getElem?_append_left (show j.val < l.val.length by omega)]
    rw [List.getElem?_eq_getElem (show j.val < l.val.length by omega)]
    simp
  · by_cases h20 : j.val < 20
    · simp only [h10, h20, ↓reduceIte, List.getD, List.getElem?_map,
        List.getElem?_append_left (show j.val < (l.val ++ r.val).length by rw [List.length_append, hl, hr]; omega),
        List.getElem?_append_right (show l.val.length ≤ j.val by omega), hl]
      rw [List.getElem?_eq_getElem (show j.val - 10 < r.val.length by omega)]
      simp
    · have h20' : (l.val ++ r.val).length = 20 := by rw [List.length_append, hl, hr]
      have hge20 : (l.val ++ r.val).length ≤ j.val := by omega
      simp only [h10, h20, ↓reduceIte, List.getElem?_append_right hge20, h20']
      have hj : j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 := by omega
      rcases hj with h | h | h | h
      · simp [h]
      · simp [h]
      · cases b <;> simp [h]
      · simp [h]

private theorem leaf_eq_of_nat (x : Path.Leaf) (out : Words) (co : DigestCanonical out)
    (h : pairLeafNat (wordsVal x.first_commitment) (wordsVal x.second_commitment)
      (decide (x.second_occupied ≠ 0#u32)) = wordsVal out) :
    Path.leaf x = out := by
  obtain ⟨_, cl, el⟩ := (Path.leafHash x).choose_spec
  apply sameWords cl co
  rw [el, ← pairLeafNat_correct, h, digest24OfList_wordsVal]

private theorem absorbNat_correct (st : List Nat) (xs : List U32) (off len : Nat) :
    state24OfList (absorbNat st (xs.map UScalar.val) off len) =
      absorb (state24OfList st) xs off len := by
  funext i
  unfold state24OfList absorbNat absorb wordAt
  rw [tab_eq_ofFn, getD_ofFn_lt _ _ i.val i.isLt]
  by_cases h : i.val < len
  · simp only [h, ↓reduceIte, zmod_natCast_mod_P24, Nat.cast_add]
    congr 1
    by_cases hlt : off + i.val < xs.length
    · simp [List.getD, hlt]
    · simp [List.getD, hlt]
  · simp [h]

private theorem spongeNat_correct (dom : Nat) (xs : List U32) :
    state24OfList (spongeNat dom (xs.map UScalar.val)) = sponge (dom : M24) xs := by
  unfold spongeNat sponge
  have hlen : (xs.map UScalar.val).length = xs.length := List.length_map _
  rw [hlen]
  have hinit : state24OfList (tab 24 (fun i => if i = 15 then xs.length else if i = 14 then dom else 0)) =
      initial (dom : M24) xs.length := by
    funext i; unfold state24OfList initial
    rw [tab_eq_ofFn, getD_ofFn_lt _ _ i.val i.isLt]
    split_ifs <;> simp
  by_cases h : xs.length ≤ 14
  · simp only [h, ↓reduceIte]
    rw [permute24Nat_correct, absorbNat_correct, hinit]
  · simp only [h, ↓reduceIte]
    rw [permute24Nat_correct, absorbNat_correct, permute24Nat_correct, absorbNat_correct, hinit]

private theorem squeezeNat_correct (st : List Nat) (dom : Nat) :
    digest24OfList (squeezeNat st dom) = squeeze (state24OfList st) (dom : M24) := by
  funext i
  unfold digest24OfList squeezeNat squeeze packed
  rw [tab_eq_ofFn, getD_ofFn_lt _ _ i.val i.isLt]
  have hlt : (if i.val < 4 then i.val + 10 else i.val - 4) < 24 := by split <;> omega
  change state24OfList (permute24Nat _) ⟨if i.val < 4 then i.val + 10 else i.val - 4, hlt⟩ = _
  rw [permute24Nat_correct]
  congr 1; funext j; unfold state24OfList bump
  rw [tab_eq_ofFn, getD_ofFn_lt _ _ j.val j.isLt]
  by_cases hj : j.val = 0
  · simp [hj, Nat.cast_add]
  · simp [hj]

/-! ## 2. Canonical Word, Address, and `Usize` Cast Helpers -/

private def mkWords (xs : List Nat) (h : xs.length = 10) : Words :=
  Array.make 10#usize (xs.map fun n => UScalar.ofNatCore (ty := .U32) (n % 2 ^ 32) (Nat.mod_lt _ (by decide)))
    (by simp [h])

private def mkAddr (xs : List Nat) (h : xs.length = 32) : Construction.Address :=
  Array.make 32#usize (xs.map fun n => UScalar.ofNatCore (ty := .U8) (n % 256) (Nat.mod_lt _ (by decide)))
    (by simp [h])

private theorem mkWords_val (xs : List Nat) (h : xs.length = 10) (hb : ∀ x ∈ xs, x < P24) :
    wordsVal (mkWords xs h) = xs := by
  simp only [wordsVal, mkWords, Array.make, Array.from_val, List.map_map]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, Function.comp_apply, UScalar.ofNatCore_val_eq]
  have hlt := hb xs[i] (List.getElem_mem _)
  unfold P24 at hlt
  exact Nat.mod_eq_of_lt (by omega)

private theorem mkWords_canonical (xs : List Nat) (h : xs.length = 10) (hb : ∀ x ∈ xs, x < P24) :
    DigestCanonical (mkWords xs h) := by
  intro i
  simp only [mkWords, Array.make, Array.from_val, List.getElem_map, UScalar.ofNatCore_val_eq]
  have hlt := hb xs[i.val] (List.getElem_mem _)
  unfold P24 at hlt ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hlt

private theorem mkWords_clean (xs : List Nat) (h : xs.length = 10) (hb : ∀ x ∈ xs, x < P24) :
    Forest.clean (mkWords xs h) := by
  intro i hi x hx
  have hlt : i < (mkWords xs h).val.length := by rw [(mkWords xs h).property]; exact hi
  rw [List.getElem?_eq_getElem hlt] at hx
  cases hx
  exact mkWords_canonical xs h hb ⟨i, hi⟩

private theorem row_eq_mkWords (xs : List Nat) (h : xs.length = 10) (hb : ∀ x ∈ xs, x < P24) :
    Builder.row (fun i : Fin 10 => (xs.getD i.val 0 : M)) = mkWords xs h := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem
  · simp [Builder.row, Builder.valArr, mkWords, Array.make, Array.from_val, h]
  · intro i hi _
    have hi10 : i < 10 := by simpa [Builder.row, Builder.valArr] using hi
    simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, mkWords,
      Array.make, Array.from_val, List.getElem_map]
    apply UScalar.val_eq_imp
    simp only [UScalar.ofNatCore_val_eq, List.getD, List.getElem?_eq_getElem (by omega : i < xs.length),
      Option.getD_some]
    have hlt := hb xs[i] (List.getElem_mem _)
    unfold P24 at hlt
    have hz : ((xs[i] : M)).val = xs[i] := ZMod.val_natCast_of_lt hlt
    rw [hz, Nat.mod_eq_of_lt (by omega)]

private theorem addr32_eq_mkAddr (xs : List Nat) (h : xs.length = 32) :
    Builder.addr32 (fun i : Fin 32 => ⟨xs.getD i.val 0 % 256, Nat.mod_lt _ (by decide)⟩) = mkAddr xs h := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem
  · simp [Builder.addr32, Builder.valArr, mkAddr, Array.make, Array.from_val, h]
  · intro i hi _
    have hi32 : i < 32 := by simpa [Builder.addr32, Builder.valArr] using hi
    simp only [Builder.addr32, Builder.valArr, List.getElem_ofFn, mkAddr,
      Array.make, Array.from_val, List.getElem_map]
    apply UScalar.val_eq_imp
    simp only [UScalar.ofNatCore_val_eq, List.getD, List.getElem?_eq_getElem (by omega : i < xs.length),
      Option.getD_some]

private theorem u32_cast_small (k : Usize) (hk : k.val < 64) :
    (UScalar.cast .U32 k).val = k.val := by
  scalar_tac

private theorem usize_lt_20 (k : Usize) (hk : k.val < 20) : k < 20#usize := hk

private theorem usize_add_one (k : Usize) (hk : k.val < 20) :
    (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]
  have hsz : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
  exact Nat.mod_eq_of_lt (by omega)

private theorem low_1_zero : low 1#u64 0#usize = 1#u64 := by
  unfold low
  have hc : UScalar.cast .U32 0#usize = 0#u32 := UScalar.val_eq_imp _ _ (u32_cast_small 0#usize (by decide))
  rw [hc]; decide

private theorem low_1_pos (k : Usize) (h0 : 0 < k.val) (h20 : k.val < 20) : low 1#u64 k = 0#u64 := by
  unfold low
  have hc : UScalar.cast .U32 k =
      UScalar.ofNatCore (ty := .U32) (k.val % 2 ^ 32) (Nat.mod_lt _ (by decide)) :=
    UScalar.val_eq_imp _ _ (by rw [u32_cast_small k (by omega), UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)])
  rw [hc]
  have hAux : ∀ n : Fin 20, n.val ≠ 0 →
      U64.wrapping_shr 1#u64 (UScalar.ofNatCore (ty := .U32) (n.val % 2 ^ 32) (Nat.mod_lt _ (by decide))) &&& 1#u64 = 0#u64 := by
    decide
  exact hAux ⟨k.val, h20⟩ (Nat.ne_of_gt h0)

private theorem empty_val_eq (j : Fin 20) :
    wordsVal (Path.empty j.val) = Payment.emptyRoots.getD j.val [] := by
  fin_cases j <;> (
    unfold wordsVal Path.empty Path.get PAIR_EMPTY_ROOTS_24 Payment.emptyRoots
    rfl)

private theorem emptyAt_row (j : Nat) (hj : j < 20) :
    Builder.row (Payment.emptyAt j) = Path.empty j := by
  have hAux : ∀ k : Fin 20, Builder.row (Payment.emptyAt k.val) = Path.empty k.val := by
    intro k
    have hev := empty_val_eq k
    have hcan : ∀ i : Fin 10, ((Payment.emptyRoots[k.val]?.getD [])[i.val]?.getD 0) < P24 := by
      intro i
      have hsub : ∀ a : Fin 20, ∀ b : Fin 10, (Payment.emptyRoots[a.val]?.getD [])[b.val]?.getD 0 < P24 := by
        decide
      exact hsub k i
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem
    · rw [Array.property, Array.property]
    · intro i hi _
      have hi10 : i < 10 := by rw [Array.property] at hi; exact hi
      apply UScalar.val_eq_imp
      have h1 : ((Builder.row (Payment.emptyAt k.val)).val[i]).val =
          (Payment.emptyRoots[k.val]?.getD [])[i]?.getD 0 := by
        simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, Payment.emptyAt,
          UScalar.ofNatCore_val_eq]
        exact ZMod.val_natCast_of_lt (hcan ⟨i, hi10⟩)
      have h2 := congrArg (fun l => l[i]?.getD 0) hev
      have hlt' : i < (Path.empty k.val).val.length := by rw [(Path.empty k.val).property]; exact hi10
      simp only [wordsVal, List.getElem?_map, List.getElem?_eq_getElem hlt',
        Option.map_some, Option.getD_some, List.getD] at h2
      exact h1.trans h2.symm
  exact hAux ⟨j, hj⟩

private theorem empty_canonical (j : Nat) (hj : j < 20) : DigestCanonical (Path.empty j) := by
  rw [← emptyAt_row j hj]
  intro i
  simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, UScalar.ofNatCore_val_eq]
  exact ZMod.val_lt _

/-! ## 3. Concrete `step3_withdrawal_C1_to_C2` Fixture Constants (`V2-PIN-5`) -/
""")

    def add_list_def(name: str, vals: list[int], kind: str) -> None:
        if kind == "words":
            lines.append(f"private def {name}L : List Nat := {fmt_list(vals)}")
            lines.append(f"def {name} : Words := mkWords {name}L rfl")
            lines.append(
                f"private theorem {name}_can : DigestCanonical {name} := "
                f"mkWords_canonical {name}L rfl (by decide)"
            )
            lines.append(
                f"private theorem {name}_val : wordsVal {name} = {name}L := "
                f"mkWords_val {name}L rfl (by decide)"
            )
        elif kind == "addr":
            lines.append(f"private def {name}L : List Nat := {fmt_list(vals)}")
            lines.append(f"def {name} : Construction.Address := mkAddr {name}L rfl")
            lines.append(
                f"def {name}P : Payment.Address := fun i => ⟨{name}L.getD i.val 0 % 256, Nat.mod_lt _ (by decide)⟩"
            )
        elif kind == "list":
            lines.append(f"private def {name}L : List Nat := {fmt_list(vals)}")

    add_list_def("wPool", pool, "addr")
    add_list_def("wDomain", domain, "addr")
    add_list_def("wPayout", payout, "addr")
    add_list_def("wDest", dest, "addr")
    add_list_def("wDelivery", delivery, "addr")

    add_list_def("wAnchor", anchor, "words")
    add_list_def("wNullifier", nullifier, "words")
    add_list_def("wChange", change_cm, "words")
    add_list_def("wCurrent", snap_root, "words")
    add_list_def("wFront0", snap_f0, "words")
    add_list_def("wNextRoot", after_root, "words")
    add_list_def("wAfter1", after_f1, "words")
    add_list_def("wZero", [0] * 10, "words")

    add_list_def("wNk", nk, "words")
    add_list_def("wSalt", salt, "words")
    add_list_def("wOwnerKey", owner_key, "words")
    add_list_def("wChangeOwner", change_owner, "words")
    add_list_def("wChangeSalt", ch_salt, "words")
    add_list_def("wFirstCm", first_cm, "words")
    add_list_def("wSecondCm", second_cm, "words")

    add_list_def("wOwnerSt", owner_st, "list")
    add_list_def("wInNoteSt", in_note_st, "list")
    add_list_def("wNfSt", nf_st, "list")
    add_list_def("wChNoteSt", ch_note_st, "list")

    for i, s in enumerate(mem_sibs):
        add_list_def(f"wMemSib{i}", s, "words")
    for i, s in enumerate(super_sibs):
        add_list_def(f"wSupSib{i}", s, "words")
    for i, n in enumerate(mem_nodes):
        add_list_def(f"wMemNode{i}", n, "words")
    for i in range(1, 4):
        add_list_def(f"wSupNode{i}", sup_nodes[i], "words")
    for i, n in enumerate(app_nodes):
        add_list_def(f"wAppNode{i}", n, "words")

    lines.append("""
private def wMemSibs : Array Words 20#usize := Array.make 20#usize
  [wMemSib0, wMemSib1, wMemSib2, wMemSib3, wMemSib4, wMemSib5, wMemSib6, wMemSib7, wMemSib8, wMemSib9,
   wMemSib10, wMemSib11, wMemSib12, wMemSib13, wMemSib14, wMemSib15, wMemSib16, wMemSib17, wMemSib18, wMemSib19] rfl

private def wSupSibs : Array Words 3#usize := Array.make 3#usize [wSupSib0, wSupSib1, wSupSib2] rfl

private def wFront : Front := Array.make 20#usize
  [wFront0, Path.empty 1, Path.empty 2, Path.empty 3, Path.empty 4,
   Path.empty 5, Path.empty 6, Path.empty 7, Path.empty 8, Path.empty 9,
   Path.empty 10, Path.empty 11, Path.empty 12, Path.empty 13, Path.empty 14,
   Path.empty 15, Path.empty 16, Path.empty 17, Path.empty 18, Path.empty 19] rfl

private def wAfterFront : Front := Array.make 20#usize
  [Path.empty 0, wAfter1, Path.empty 2, Path.empty 3, Path.empty 4,
   Path.empty 5, Path.empty 6, Path.empty 7, Path.empty 8, Path.empty 9,
   Path.empty 10, Path.empty 11, Path.empty 12, Path.empty 13, Path.empty 14,
   Path.empty 15, Path.empty 16, Path.empty 17, Path.empty 18, Path.empty 19] rfl

private def digP (xs : List Nat) : Payment.Digest := fun i => (xs.getD i.val 0 : M)

def realPayData : Payment.Public where
  transfer := false
  asset := 77
  fee := 37
  amount := 250
  anchor := digP wAnchorL
  nullifier := digP wNullifierL
  recipient := fun _ => 0
  change := digP wChangeL
  nextRoot := digP wNextRootL
  appendIndex := 1
  frontier := fun j => if j = 0 then digP wFront0L else Payment.emptyAt j
  after := fun j => if j = 1 then digP wAfter1L else Payment.emptyAt j
  pool := wPoolP
  domain := wDomainP
  payout := wPayoutP
  destination := wDestP
  livePool := wPoolP
  liveDomain := wDomainP
  sequenceNumber := 1
  next := 2
  current := digP wCurrentL

def realPayEnv : Run.Envelope where
  anchorSequence := ⟨1, by decide⟩
  delivery := wDeliveryP
  expiry := ⟨0, by decide⟩

theorem realPayValid : Payment.validPublic realPayData := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, ?_, fun _ => ⟨by decide, by decide, ?_⟩⟩
    · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; have := congrFun h 0; revert this; decide
    · intro h; have := congrFun h 0; revert this; decide
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hcarry : Payment.carry realPayData.toStatement = 1 := by
      unfold Payment.carry; decide
    rw [hcarry] at hne ⊢
    change (if j = 1 then digP wAfter1L else Payment.emptyAt j) =
      if j < 1 ∨ Nat.testBit 1 j = false then Payment.emptyAt j
      else if j = 0 then digP wFront0L else Payment.emptyAt j
    rw [ite_eq_right hne]
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_left (Or.inl (by decide))]
    · have hlt : 1 < 2 ^ j := by
        have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
        omega
      rw [ite_eq_left (Or.inr (Nat.testBit_lt_two_pow hlt))]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact absurd hbit (by decide)
    change (if j = 0 then digP wFront0L else Payment.emptyAt j) = Payment.emptyAt j
    rw [ite_eq_right hj0]
  · refine ⟨by decide, fun h => absurd h (by decide), ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := fun h1 => by subst h1; exact absurd hbit (by decide)
    change (if j = 1 then digP wAfter1L else Payment.emptyAt j) = Payment.emptyAt j
    rw [ite_eq_right hj1]

def realPay : Wire.PublicPayment where
  data := realPayData
  valid := realPayValid
  envelope := realPayEnv
  fingerprints := fun _ => 0

def realWithdrawalPub : WithdrawalPublic24 where
  pool := wPool
  deployment_domain := wDomain
  anchor_sequence := 1#u64
  anchor_root := wAnchor
  nullifier := wNullifier
  asset_id := 77#u32
  amount := 250#u32
  destination_token_account := wDest
  change_commitment := wChange
  fee_amount := 37#u32
  fee_payout_token_account := wPayout
  delivery_digest := wDelivery
  expiry_slot := 0#u32

def realInput : Construction.Input where
  nullifier_key := wNk
  salt := wSalt
  value := 363#u32
  pair_leaf := {
    first_commitment := wFirstCm
    second_occupied := 1#u32
    second_commitment := wSecondCm
    second_occupancy_inverse := 1#u32
  }
  selected_second := true
  membership_index := 1#u32
  membership_siblings := wMemSibs
  input_lane := 2#u8
  super_root_siblings := wSupSibs

def realChange : Construction.Output where
  owner_key := wChangeOwner
  value := 76#u32

def realSnapshot : Construction.Snapshot where
  pool := wPool
  deployment_domain := wDomain
  sequence := 1#u64
  next_pair_index := 1#u64
  current_root := wCurrent
  frontier := wFront

def realAfter : PairVerifiedAfterstate24 where
  next_pair_index := 2#u64
  next_root := wNextRoot
  next_frontier := wAfterFront

def realArgs : Args :=
  .withdraw realWithdrawalPub realInput realChange realSnapshot 3#u8 1#u64

/-! ## 4. Public-Field Agreement (`fields realArgs = inputs realPay`) -/

private theorem realFront_eq :
    Builder.front realPayData.frontier = wFront := by
  have hAux : ∀ k : Fin 20,
      Builder.row (realPayData.frontier k.val) = wFront.val[k.val]'(by rw [wFront.property]; exact k.isLt) := by
    intro k
    fin_cases k
    · exact row_eq_mkWords wFront0L rfl (by decide)
    all_goals exact emptyAt_row _ (by decide)
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem
  · simp [Builder.front, Builder.valArr, wFront, Array.make, Array.from_val]
  · intro i hi _
    have hi20 : i < 20 := by simpa [Builder.front, Builder.valArr] using hi
    simp only [Builder.front, Builder.valArr, List.getElem_ofFn]
    exact hAux ⟨i, hi20⟩

private theorem realAfterFront_eq :
    Builder.front realPayData.after = wAfterFront := by
  have hAux : ∀ k : Fin 20,
      Builder.row (realPayData.after k.val) = wAfterFront.val[k.val]'(by rw [wAfterFront.property]; exact k.isLt) := by
    intro k
    fin_cases k
    · exact emptyAt_row 0 (by decide)
    · exact row_eq_mkWords wAfter1L rfl (by decide)
    all_goals exact emptyAt_row _ (by decide)
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem
  · simp [Builder.front, Builder.valArr, wAfterFront, Array.make, Array.from_val]
  · intro i hi _
    have hi20 : i < 20 := by simpa [Builder.front, Builder.valArr] using hi
    simp only [Builder.front, Builder.valArr, List.getElem_ofFn]
    exact hAux ⟨i, hi20⟩

theorem realFields_eq :
    Construction.Request.fields realArgs = Construction.Request.inputs realPay := by
  have hseq : Builder.sequence realPay = 1#u64 := rfl
  have hcnt : Builder.counter realPay = 1#u64 := rfl
  have hidx : Builder.index realPay = 1#u64 := rfl
  have hlane : Builder.lane realPay = 3#u8 := by
    unfold Builder.lane; dsimp only [realPay, realPayData, digP, wNullifierL]; decide
  have htr : realPay.data.transfer = false := rfl
  unfold Construction.Request.fields Construction.Request.inputs realArgs
  simp only [unstatement, Builder.pub, Builder.variant, htr, Bool.false_eq_true, ite_false,
    Builder.withdraw, hseq, hcnt, hidx, hlane]
  have hpool : Builder.addr32 realPay.data.pool = wPool := addr32_eq_mkAddr wPoolL rfl
  have hdom : Builder.addr32 realPay.data.domain = wDomain := addr32_eq_mkAddr wDomainL rfl
  have hdest : Builder.addr32 realPay.data.destination = wDest := addr32_eq_mkAddr wDestL rfl
  have hpay : Builder.addr32 realPay.data.payout = wPayout := addr32_eq_mkAddr wPayoutL rfl
  have hdel : Builder.addr32 realPay.envelope.delivery = wDelivery := addr32_eq_mkAddr wDeliveryL rfl
  have hexp : Builder.expiry realPay = 0#u32 := rfl
  have hlp : Builder.addr32 realPay.data.livePool = wPool := addr32_eq_mkAddr wPoolL rfl
  have hld : Builder.addr32 realPay.data.liveDomain = wDomain := addr32_eq_mkAddr wDomainL rfl
  have hanc : Builder.row realPay.data.anchor = wAnchor := row_eq_mkWords wAnchorL rfl (by decide)
  have hnf : Builder.row realPay.data.nullifier = wNullifier := row_eq_mkWords wNullifierL rfl (by decide)
  have hch : Builder.row realPay.data.change = wChange := row_eq_mkWords wChangeL rfl (by decide)
  have hcur : Builder.row realPay.data.current = wCurrent := row_eq_mkWords wCurrentL rfl (by decide)
  have hfr : Builder.front realPay.data.frontier = wFront := realFront_eq
  have hasset : Builder.word realPay.data.asset = 77#u32 := by decide
  have hamt : Builder.word realPay.data.amount = 250#u32 := by decide
  have hfee : Builder.word realPay.data.fee = 37#u32 := by decide
  rw [hpool, hdom, hdest, hpay, hdel, hexp, hlp, hld, hanc, hnf, hch, hcur, hfr, hasset, hamt, hfee]
  rfl

private theorem realAfter_eq :
    realAfter = (unstatement (Builder.pub realPay)).transition.candidate_afterstate := by
  have haft : Builder.after realPay = 2#u64 := rfl
  have hnr : Builder.row realPay.data.nextRoot = wNextRoot := row_eq_mkWords wNextRootL rfl (by decide)
  have haf : Builder.front realPay.data.after = wAfterFront := realAfterFront_eq
  simp only [unstatement, Builder.pub, haft, hnr, haf, realAfter]

/-! ## 5. Private-Witness Validity (`Construction.ValidInput realArgs`) -/

private theorem hOwnerSponge : sponge 0x41530001 wNk.val = state24OfList wOwnerStL := by
  change sponge ((0x41530001 : Nat) : M24) wNk.val = _
  rw [← spongeNat_correct, show wNk.val.map UScalar.val = wNkL from wNk_val]
  exact congrArg state24OfList rfl

private theorem hInNoteSponge :
    sponge 0x41530003 (wOwnerKey.val ++ wSalt.val ++ [363#u32, 77#u32]) = state24OfList wInNoteStL := by
  change sponge ((0x41530003 : Nat) : M24) _ = _
  rw [← spongeNat_correct]
  have hm : (wOwnerKey.val ++ wSalt.val ++ [363#u32, 77#u32]).map UScalar.val =
      wOwnerKeyL ++ wSaltL ++ [363, 77] := by
    rw [List.map_append, List.map_append]
    exact congrArg (· ++ [363, 77]) (congrArg₂ (· ++ ·) wOwnerKey_val wSalt_val)
  rw [hm]
  exact congrArg state24OfList rfl

private theorem hNfSponge : nf wNk wSalt = state24OfList wNfStL := by
  unfold nf
  change sponge ((0x41530002 : Nat) : M24) _ = _
  rw [← spongeNat_correct]
  have hm : (wNk.val ++ wSalt.val).map UScalar.val = wNkL ++ wSaltL := by
    rw [List.map_append]
    exact congrArg₂ (· ++ ·) wNk_val wSalt_val
  rw [hm]
  exact congrArg state24OfList rfl

private theorem hChSaltSqueeze :
    squeeze (nf wNk wSalt) DOMAIN_CHANGE_SALT.val = digest24OfArray wChangeSalt := by
  rw [hNfSponge, show (DOMAIN_CHANGE_SALT.val : M24) = ((0x41530007 : Nat) : M24) by
    unfold DOMAIN_CHANGE_SALT; rfl]
  rw [← squeezeNat_correct, ← digest24OfList_wordsVal, wChangeSalt_val]
  exact congrArg digest24OfList rfl

private theorem hChNoteSponge :
    sponge 0x41530003 (wChangeOwner.val ++ wChangeSalt.val ++ [76#u32, 77#u32]) = state24OfList wChNoteStL := by
  change sponge ((0x41530003 : Nat) : M24) _ = _
  rw [← spongeNat_correct]
  have hm : (wChangeOwner.val ++ wChangeSalt.val ++ [76#u32, 77#u32]).map UScalar.val =
      wChangeOwnerL ++ wChangeSaltL ++ [76, 77] := by
    rw [List.map_append, List.map_append]
    exact congrArg (· ++ [76, 77]) (congrArg₂ (· ++ ·) wChangeOwner_val wChangeSalt_val)
  rw [hm]
  exact congrArg state24OfList rfl

private theorem hMemLeaf : Path.leaf realInput.pair_leaf = wMemNode0 := by
  apply leaf_eq_of_nat _ _ wMemNode0_can
  dsimp only [realInput]
  rw [wFirstCm_val, wSecondCm_val, wMemNode0_val]
  rfl
""")

    for i in range(20):
        bit = (1 >> i) & 1
        l_name, r_name = (f"wMemNode{i}", f"wMemSib{i}") if bit == 0 else (f"wMemSib{i}", f"wMemNode{i}")
        lines.append(
            f"private theorem hMemStep{i} : Path.parent {l_name} {r_name} = wMemNode{i+1} := by\n"
            f"  apply parent_eq_of_nat _ _ _ wMemNode{i+1}_can\n"
            f"  rw [{l_name}_val, {r_name}_val, wMemNode{i+1}_val]; rfl"
        )

    for i in range(3):
        bit = (2 >> i) & 1
        cur_name = "wMemNode20" if i == 0 else f"wSupNode{i}"
        l_name, r_name = (cur_name, f"wSupSib{i}") if bit == 0 else (f"wSupSib{i}", cur_name)
        lines.append(
            f"private theorem hSupStep{i} : Path.parent {l_name} {r_name} = wSupNode{i+1} := by\n"
            f"  apply parent_eq_of_nat _ _ _ wSupNode{i+1}_can\n"
            f"  rw [{l_name}_val, {r_name}_val, wSupNode{i+1}_val]; rfl"
        )

    lines.append("""
private theorem localBit_1_zero : localBit 1#u32 0#usize = 1#u32 := by
  unfold localBit
  rw [show UScalar.cast .U32 0#usize = 0#u32 from UScalar.val_eq_imp _ _ (u32_cast_small 0#usize (by decide))]
  decide

private theorem localBit_1_pos (k : Usize) (h0 : 0 < k.val) (h20 : k.val < 20) : localBit 1#u32 k = 0#u32 := by
  unfold localBit
  have hc : UScalar.cast .U32 k =
      UScalar.ofNatCore (ty := .U32) (k.val % 2 ^ 32) (Nat.mod_lt _ (by decide)) :=
    UScalar.val_eq_imp _ _ (by rw [u32_cast_small k (by omega), UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)])
  rw [hc]
  have hAux : ∀ n : Fin 20, n.val ≠ 0 →
      U32.wrapping_shr 1#u32 (UScalar.ofNatCore (ty := .U32) (n.val % 2 ^ 32) (Nat.mod_lt _ (by decide))) &&& 1#u32 = 0#u32 := by
    decide
  exact hAux ⟨k.val, h20⟩ (Nat.ne_of_gt h0)

private theorem upperBit_2_0 : upperBit 2#u8 0#usize = 0#u32 := by
  unfold upperBit
  rw [show UScalar.cast .U32 0#usize = 0#u32 from UScalar.val_eq_imp _ _ (u32_cast_small 0#usize (by decide))]
  decide

private theorem upperBit_2_1 : upperBit 2#u8 1#usize = 1#u32 := by
  unfold upperBit
  rw [show UScalar.cast .U32 1#usize = 1#u32 from UScalar.val_eq_imp _ _ (u32_cast_small 1#usize (by decide))]
  decide

private theorem upperBit_2_2 : upperBit 2#u8 2#usize = 0#u32 := by
  unfold upperBit
  rw [show UScalar.cast .U32 2#usize = 2#u32 from UScalar.val_eq_imp _ _ (u32_cast_small 2#usize (by decide))]
  decide

private theorem inc_eq_of_val {k m : Usize} (hk : k.val < 20) (hm : m.val = k.val + 1) :
    Interval.inc k = m := by
  apply UScalar.val_eq_imp
  exact (Interval.number k 20#usize hk).trans hm.symm

private theorem hRealMembership : Construction.root realInput = wAnchor := by
  unfold Construction.root
  rw [hMemLeaf]
  have hLocal : Construction.walk wMemSibs.val (localBit 1#u32) 20 0#usize wMemNode0 = wMemNode20 := by
""")

    # Step through 20 local steps cleanly using inc_eq_of_val & localBit_1_zero/pos!
    for i in range(20):
        bit_lem = "localBit_1_zero" if i == 0 else f"localBit_1_pos {i}#usize (by decide) (by decide)"
        if i == 0:
            simp_args = (
                "show (1#u32 ≠ 0#u32) by decide, ite_false, Path.get, wMemSibs, Array.make, "
                "Array.from_val, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, Option.getD_some"
            )
        else:
            simp_args = (
                "ite_true, Path.get, UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, "
                "List.getElem?_cons_succ, Option.getD_some"
            )
        lines.append(
            f"    rw [Construction.walk.eq_def]; dsimp only [branchAt, orient]; rw [{bit_lem}]; "
            f"simp only [{simp_args}]; "
            f"rw [hMemStep{i}, show Interval.inc {i}#usize = {i+1}#usize from inc_eq_of_val (by decide) rfl]"
        )
    lines.append("    rfl")

    lines.append("""  change Construction.walk wSupSibs.val (upperBit 2#u8) 3 0#usize (Construction.walk wMemSibs.val (localBit 1#u32) 20 0#usize wMemNode0) = wAnchor
  rw [hLocal]
  rw [Construction.walk.eq_def]; dsimp only [branchAt, orient]; rw [upperBit_2_0]
  simp only [ite_true, Path.get, wSupSibs, Array.make, Array.from_val, UScalar.ofNatCore_val_eq,
    List.getElem?_cons_zero, Option.getD_some]
  rw [hSupStep0, show Interval.inc 0#usize = 1#usize from inc_eq_of_val (by decide) rfl]
  rw [Construction.walk.eq_def]; dsimp only [branchAt, orient]; rw [upperBit_2_1]
  simp only [show (1#u32 ≠ 0#u32) by decide, ite_false, Path.get, UScalar.ofNatCore_val_eq,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hSupStep1, show Interval.inc 1#usize = 2#usize from inc_eq_of_val (by decide) rfl]
  rw [Construction.walk.eq_def]; dsimp only [branchAt, orient]; rw [upperBit_2_2]
  simp only [ite_true, Path.get, UScalar.ofNatCore_val_eq,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hSupStep2, Construction.walk.eq_def]
  apply sameWords wSupNode3_can wAnchor_can
  rw [← digest24OfList_wordsVal, ← digest24OfList_wordsVal, wSupNode3_val, wAnchor_val]
  rfl

private theorem addr_ne_blank {a : Construction.Address} (h0 : a.val[0]? ≠ some 0#u8) : a ≠ blank := by
  intro h; apply h0; rw [h]; rfl

theorem realValid : Construction.ValidInput realArgs := by
  change Construction.Withdraw realWithdrawalPub realInput realChange realSnapshot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨addr_ne_blank (by decide), addr_ne_blank (by decide), ?_, by decide,
      mkWords_clean wAnchorL rfl (by decide),
      mkWords_clean wNullifierL rfl (by decide),
      mkWords_clean wChangeL rfl (by decide)⟩
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (addr_ne_blank (by decide))
  · exact addr_ne_blank (by decide)
  · exact ⟨by decide, by decide, by decide⟩
  · refine ⟨wNk_can, wSalt_can, wFirstCm_can, wSecondCm_can, Or.inr rfl, fun _ => rfl, ?_, ?_, ?_,
      hRealMembership, ?_⟩
    · intro o co ho
      have hoeq : o = wOwnerKey := by
        apply sameWords co wOwnerKey_can
        change digest24OfArray o = digestOfState24 (sponge 0x41530001 wNk.val) at ho
        rw [ho, hOwnerSponge, ← digest24OfList_wordsVal, wOwnerKey_val]
        funext i; unfold digestOfState24 state24OfList digest24OfList
        fin_cases i <;> rfl
      subst hoeq
      change digestOfState24 (sponge 0x41530003 (wOwnerKey.val ++ wSalt.val ++ [363#u32, 77#u32])) =
        digest24OfArray wSecondCm
      rw [hInNoteSponge, ← digest24OfList_wordsVal, wSecondCm_val]
      funext i; unfold digestOfState24 state24OfList digest24OfList
      fin_cases i <;> rfl
    · intro d hd
      simp only [realInput, wMemSibs, Array.make, Array.from_val, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wMemSib0_can
      · exact wMemSib1_can
      · exact wMemSib2_can
      · exact wMemSib3_can
      · exact wMemSib4_can
      · exact wMemSib5_can
      · exact wMemSib6_can
      · exact wMemSib7_can
      · exact wMemSib8_can
      · exact wMemSib9_can
      · exact wMemSib10_can
      · exact wMemSib11_can
      · exact wMemSib12_can
      · exact wMemSib13_can
      · exact wMemSib14_can
      · exact wMemSib15_can
      · exact wMemSib16_can
      · exact wMemSib17_can
      · exact wMemSib18_can
      · exact wMemSib19_can
    · intro d hd
      simp only [realInput, wSupSibs, Array.make, Array.from_val, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact wSupSib0_can
      · exact wSupSib1_can
      · exact wSupSib2_can
    · change digestOfState24 (nf wNk wSalt) = digest24OfArray wNullifier
      rw [hNfSponge, ← digest24OfList_wordsVal, wNullifier_val]
      funext i; unfold digestOfState24 state24OfList digest24OfList
      fin_cases i <;> rfl
  · refine ⟨wChangeOwner_can, ?_⟩
    intro d cd hd
    change digest24OfArray d = squeeze (nf wNk wSalt) DOMAIN_CHANGE_SALT.val at hd
    have hdeq : d = wChangeSalt := by
      apply sameWords cd wChangeSalt_can
      rw [hd, hChSaltSqueeze]
    subst hdeq
    change digestOfState24 (sponge 0x41530003 (wChangeOwner.val ++ wChangeSalt.val ++ [76#u32, 77#u32])) =
      digest24OfArray wChange
    rw [hChNoteSponge, ← digest24OfList_wordsVal, wChange_val]
    funext i; unfold digestOfState24 state24OfList digest24OfList
    fin_cases i <;> rfl
  · refine ⟨rfl, by decide, wCurrent_can, ?_, fun h => absurd h (by decide), ?_⟩
    · intro d hd
      simp only [realSnapshot, wFront, Array.make, Array.from_val, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact wFront0_can
      all_goals exact empty_canonical _ (by decide)
    · intro i hi hbit
      have hne0 : i.val ≠ 0 := by
        intro h0
        have hi0 : i = 0#usize := UScalar.val_eq_imp _ _ h0
        subst hi0
        change low 1#u64 0#usize = 0#u64 at hbit
        rw [low_1_zero] at hbit
        exact absurd hbit (by decide)
      have hAux : ∀ k : Fin 20, k.val ≠ 0 → Path.get wFront.val k.val = Path.empty k.val := by
        intro k hk0
        fin_cases k
        · exact absurd rfl hk0
        all_goals rfl
      exact hAux ⟨i.val, hi⟩ hne0

/-! ## 6. Correct Candidate Afterstate (`Construction.Request.correctTree realPay`) -/

private theorem hAppLeaf :
    pair_leaf_compress_24 wChange (Array.repeat 10#usize aspis_core.field.M31.ZERO) false = .ok wAppNode0 := by
  obtain ⟨d, hd, cd, ed⟩ := Path.pairHash wChange (Array.repeat 10#usize aspis_core.field.M31.ZERO) false
  have hzero : (Array.repeat 10#usize aspis_core.field.M31.ZERO) = wZero := by
    apply (Array.eq_iff _ _).mpr; with_unfolding_all decide
  have heq : d = wAppNode0 := by
    apply sameWords cd wAppNode0_can
    rw [ed, hzero, ← pairLeafNat_correct, wChange_val, wZero_val, ← digest24OfList_wordsVal, wAppNode0_val]
    rfl
  rw [← heq]; exact hd

private theorem hAppStep0 : Path.parent wFront0 wAppNode0 = wAppNode1 := by
  apply parent_eq_of_nat _ _ _ wAppNode1_can
  rw [wFront0_val, wAppNode0_val, wAppNode1_val]; rfl
""")

    for i in range(1, 20):
        lines.append(
            f"private theorem hAppStep{i} : Path.parent wAppNode{i} (Path.empty {i}) = wAppNode{i+1} := by\n"
            f"  apply parent_eq_of_nat _ _ _ wAppNode{i+1}_can\n"
            f"  rw [wAppNode{i}_val, empty_val_eq ⟨{i}, by decide⟩, wAppNode{i+1}_val]; rfl"
        )

    lines.append("""
private theorem hAppendLoop :
    IncrementalMerkleTree24.append_one_loop wFront 1#u64 wFront wAppNode0 false 0#usize =
      .ok (wAfterFront, wNextRoot) := by
  have atLevel (l r : Words) : merkle_node_compress_24 l r = .ok (Path.parent l r) :=
    (node l r).choose_spec.1
  have hFront0Read : Array.index_usize wFront 0#usize = .ok wFront0 := by
    apply Funds5P.InitState.array_index_usize_eq; rfl
  have hUpd0 : Array.update wFront 0#usize (Path.empty 0) =
      .ok (Array.make 20#usize
        [Path.empty 0, Path.empty 1, Path.empty 2, Path.empty 3, Path.empty 4,
         Path.empty 5, Path.empty 6, Path.empty 7, Path.empty 8, Path.empty 9,
         Path.empty 10, Path.empty 11, Path.empty 12, Path.empty 13, Path.empty 14,
         Path.empty 15, Path.empty 16, Path.empty 17, Path.empty 18, Path.empty 19] rfl) := by
    simp [Array.update, wFront, Array.make, Array.from_val]
  have hUpd1 : Array.update
      (Array.make 20#usize
        [Path.empty 0, Path.empty 1, Path.empty 2, Path.empty 3, Path.empty 4,
         Path.empty 5, Path.empty 6, Path.empty 7, Path.empty 8, Path.empty 9,
         Path.empty 10, Path.empty 11, Path.empty 12, Path.empty 13, Path.empty 14,
         Path.empty 15, Path.empty 16, Path.empty 17, Path.empty 18, Path.empty 19] rfl)
      1#usize wAppNode1 = .ok wAfterFront := by
    have ha1 : wAppNode1 = wAfter1 := by
      apply sameWords wAppNode1_can wAfter1_can
      rw [← digest24OfList_wordsVal, ← digest24OfList_wordsVal, wAppNode1_val, wAfter1_val]; rfl
    rw [ha1]
    simp [Array.update, wAfterFront, Array.make, Array.from_val]
  have hStep0 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    UScalar.val_eq_imp _ _ (usize_add_one 0#usize (by decide))
  unfold IncrementalMerkleTree24.append_one_loop
  rw [loop.eq_1]
  simp only [IncrementalMerkleTree24.append_one_loop.body, TREE_DEPTH_24,
    usize_lt_20 0#usize (by decide), ite_true, lift, bind_ok,
    ← low.eq_def, low_1_zero, show (1#u64 ≠ 0#u64) by decide,
    Bool.false_eq_true, ite_false, Path.readEmpty 0#usize (by decide),
    UScalar.ofNatCore_val_eq, hUpd0, hFront0Read, atLevel, hAppStep0,
    uncurry, hStep0]
  rw [loop.eq_1]
  simp only [usize_lt_20 1#usize (by decide), ite_true, bind_ok,
    low_1_pos 1#usize (by decide) (by decide),
    Bool.false_eq_true, ite_false, hUpd1, Path.readEmpty 1#usize (by decide),
    UScalar.ofNatCore_val_eq, hAppStep1,
    uncurry, show Usize.wrapping_add 1#usize 1#usize = 2#usize from UScalar.val_eq_imp _ _ (usize_add_one 1#usize (by decide))]
""")

    for i in range(2, 20):
        lines.append(f"""  rw [loop.eq_1]
  simp only [usize_lt_20 {i}#usize (by decide), ite_true, bind_ok,
    low_1_pos {i}#usize (by decide) (by decide),
    Path.readEmpty {i}#usize (by decide), UScalar.ofNatCore_val_eq, hAppStep{i},
    uncurry, show Usize.wrapping_add {i}#usize 1#usize = {i+1}#usize from UScalar.val_eq_imp _ _ (usize_add_one {i}#usize (by decide))]""")

    lines.append("""  rw [loop.eq_1]
  simp only [lt_self_iff_false, ite_false, bind_ok]
  have hroot : wAppNode20 = wNextRoot := by
    apply sameWords wAppNode20_can wNextRoot_can
    rw [← digest24OfList_wordsVal, ← digest24OfList_wordsVal, wAppNode20_val, wNextRoot_val]; rfl
  rw [hroot]

theorem realCorrectTree : Construction.Request.correctTree realPay := by
  intro t i hApp
  rw [← realFields_eq] at hApp
  unfold Construction.Request.Fields.append Construction.Request.fields realArgs
    Construction.Request.candidate at hApp
  dsimp only [realWithdrawalPub, realSnapshot] at hApp
  rw [hAppLeaf, bind_tc_ok] at hApp
  unfold Construction.tree IncrementalMerkleTree24.append_one at hApp
  dsimp only [realSnapshot] at hApp
  rw [capacityEq, bind_ok] at hApp
  simp only [show ¬ (1#u64 ≥ 1048576#u64) by decide, ite_false,
    checked wAppNode0_can, ite_true, hAppendLoop, bind_ok, uncurry, lift,
    show U64.wrapping_add 1#u64 1#u64 = 2#u64 by decide] at hApp
  have ht : t = ⟨2#u64, wNextRoot, wAfterFront⟩ :=
    congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective hApp)).symm
  rw [ht, ← realAfter_eq]
  rfl

theorem realBudget : (1 : ℕ) ≤ Coupling.Twelve.rMax := by
  unfold Coupling.Twelve.rMax Coupling.Twelve.nMax; omega

/-- Full joint satisfiability of `HonestInputPrecondition` on the real `V2-PIN-5`
withdrawal witness (`step3_withdrawal_C1_to_C2` from `WRAP3` / `WRAP4`). -/
theorem realWithdrawal_honestInput :
    HonestInputPrecondition
      (fun (_ : Unit) (_ : Unit) => realPay)
      (fun (_ : Unit) (_ : Unit) => realArgs) 1 where
  valid _ _ := realValid
  fields_match _ _ := realFields_eq
  correct_tree _ _ := realCorrectTree
  budget := realBudget

#print axioms realFields_eq
#print axioms realValid
#print axioms realCorrectTree
#print axioms realWithdrawal_honestInput
end V2.ClientProof.RealWitness
""")

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "RealWithdrawalWitness.lean").write_text("\n".join(lines))
    print(f"Generated {out_dir / 'RealWithdrawalWitness.lean'} ({len(lines)} blocks)")


def main() -> None:
    out_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof7/src")
    generate(out_dir)


if __name__ == "__main__":
    main()
