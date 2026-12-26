#!/usr/bin/env python3
"""Generate V2-PIN-5 NonVacuity.lean and TransferNonVacuity.lean from the pinned
b3replay/chain-fixtures proofs:
  - withdrawal: step3_withdrawal_C1_to_C2.{statement,proof}.bin (ae8c6915..., 1,263 queries)
  - transfer:   step2_transfer_A_to_R_C1.{statement,proof}.bin   (8434fcae..., 1,254 queries)
"""
from __future__ import annotations

import hashlib
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[1]
sys.path.insert(0, str(V2 / "b3replay"))
import replay_data as rd  # noqa: E402


def fmt_list(xs: list[int], per_line: int = 5, indent: str = "   ") -> str:
    rows = []
    for i in range(0, len(xs), per_line):
        rows.append(", ".join(str(x) for x in xs[i : i + per_line]))
    return "[" + (",\n" + indent).join(rows) + "]"


def fmt_u8_list(bs: bytes, indent: str = "   ") -> str:
    xs = list(bs)
    rows = []
    for i in range(0, len(xs), 8):
        rows.append(", ".join(f"0x{x:02x}" for x in xs[i : i + 8]))
    return "[" + (",\n" + indent).join(rows) + "]"


def scan_info(r: dict) -> tuple[list[int], list[list[int]], list[int]]:
    digs = [int.from_bytes(b, "little") for b in r["scan_digests"]]
    raws = [[struct.unpack_from("<I", b, 4 * w)[0] for w in range(8)] for b in r["scan_digests"]]
    residues = list(r["ord"])
    assert len(residues) == 21
    return digs, raws, residues


def first_unsorted_pair(residues: list[int]) -> tuple[int, int]:
    for i in range(len(residues) - 1):
        if residues[i] > residues[i + 1]:
            return i, i + 1
    raise AssertionError("Expected unsorted query order")


def emit_common_helpers(w) -> None:
    w("""private def digestOfNats (xs : List ℕ) : Payment.Digest :=
  fun i => ((xs[i.val]?.getD 0 : ℕ) : M)

private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    (List.zip xs ys).allM (fun p => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = Result.ok (decide (xs = ys)) := by
  have hfn : (fun p : U8 × U8 => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = (fun p => Result.ok (decide (p.1 = p.2))) := by
    funext p
    have hne : core.cmp.PartialEqU8.ne p.1 p.2 = Result.ok (decide (p.1 ≠ p.2)) := by
      simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne]
    rw [hne, bind_ok]
    by_cases h1 : p.1 = p.2 <;> simp [h1]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons, bind_ok]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem partialEqArray_u8_eq (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  exact all_eq_u8 a.val b.val (by rw [a.property, b.property])

private theorem partialEqArray_u8_ne_zero (a : Array U8 32#usize) (i : ℕ) (hi : i < 32)
    (hne : a.val[i]? ≠ some 0#u8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a (Array.repeat 32#usize 0#u8) =
      Result.ok false := by
  rw [partialEqArray_u8_eq]
  congr 1
  simp only [decide_eq_false_iff_not]
  intro heq
  apply hne
  have := congrArg (fun l : List U8 => l[i]?) heq
  simp only [Array.repeat_val, List.getElem?_replicate, show i < (32#usize).val from hi, ↓reduceIte] at this
  exact this

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]

private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
    aspis_statement.poseidon24.digest24_canonical_loop
  have hgo : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hge : ¬(i.val < 10) := by omega
      simp [hge, Pure.pure, Bind.bind]
    | succ k ih =>
      intro i hi
      obtain ⟨m, hm, hmlt⟩ := hlt ⟨i.val, by omega⟩
      have hge_false : ¬(m ≥ aspis_core.field.P) := by
        show ¬(aspis_core.field.P.val ≤ m.val); unfold aspis_core.field.P; change ¬(p ≤ m.val); omega
      have hadd : (Std.Usize.wrapping_add i 1#usize).val + k = 10 := by
        rw [Usize.wrapping_add_val_eq]
        have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
        change (i.val + 1) % UScalar.size .Usize + k = 10
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hlt10 : i < 10#usize := by show i.val < 10; omega
      have hidx : Array.index_usize d i = Result.ok m := by
        unfold Array.index_usize; rw [show d[i]? = some m from hm]
      rw [if_pos hlt10, hidx, bind_ok, if_neg hge_false]
      simp only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
      have hstep := ih (Std.Usize.wrapping_add i 1#usize) hadd
      unfold aspis_statement.poseidon24.digest24_canonical_loop
        aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS at hstep
      simp only [Aeneas.Std.lift, bind_ok, bind_tc_ok] at hstep
      exact hstep
  exact hgo 10 0#usize rfl

private theorem natDigest_lt_p (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    ∀ i : Fin 10, ∃ m, (m31Digest xs hlen).val[i.val]? = some m ∧ m.val < p := by
  intro i
  have hlt := hxs i
  have hlen' : i.val < xs.length := by omega
  refine ⟨m31OfNat (xs[i.val]'hlen'), ?_, ?_⟩
  · simp [m31Digest, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hlen']
  · simp only [List.getElem?_eq_getElem hlen', Option.getD_some] at hlt
    change (xs[i.val]'hlen' % 2147483648) < p
    rw [Nat.mod_eq_of_lt (by unfold p at hlt; omega)]
    exact hlt

private theorem m31Digest_match (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    DigestM31Match (m31Digest xs hlen) (digestOfNats xs) := by
  intro i
  obtain ⟨m, hm, hmlt⟩ := natDigest_lt_p xs hlen hxs i
  refine ⟨m, hm, hmlt, ?_⟩
  have hlen' : i.val < xs.length := by omega
  have heq : m = m31OfNat (xs[i.val]'hlen') := by
    simp [m31Digest, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hlen'] at hm
    exact hm.symm
  subst heq
  unfold absM31 digestOfNats
  congr 1
  simp only [List.getElem?_eq_getElem hlen', Option.getD_some]
  have hlt := hxs i
  simp only [List.getElem?_eq_getElem hlen', Option.getD_some] at hlt
  change (xs[i.val]'hlen' % 2147483648) = xs[i.val]'hlen'
  rw [Nat.mod_eq_of_lt (by unfold p at hlt; omega)]

private theorem emptyRowM31_eq_getElem (j : Fin 20) :
    aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]? = some (emptyRowM31 j.val) := by
  have hlen : j.val < aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length := by
    rw [aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [List.getElem?_eq_getElem hlen]
  simp [emptyRowM31, List.getElem?_eq_getElem hlen]

private theorem emptyRowM31_match (j : Fin 20) :
    DigestM31Match (emptyRowM31 j.val) (digestOfNats (Payment.emptyRoots[j.val]?.getD [])) := by
  have hchk : ∀ lvl : Fin 20, ∀ k : Fin 10,
      let row := (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]?.getD
        (Array.repeat 10#usize 0#u32))
      let m := row.val[k.val]?.getD 0#u32
      m.val < p ∧ m.val = (Payment.emptyRoots[lvl.val]?.getD [])[k.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 p Payment.emptyRoots
    decide
  intro k
  have hlt10 : k.val < (emptyRowM31 j.val).val.length := by
    rw [(emptyRowM31 j.val).property]; simp only [UScalar.ofNatCore_val_eq]; exact k.isLt
  refine ⟨(emptyRowM31 j.val).val[k.val], List.getElem?_eq_getElem hlt10, ?_, ?_⟩
  · have hc := (hchk j k).1
    change ((emptyRowM31 j.val).val[k.val]?.getD 0#u32).val < p at hc
    rw [List.getElem?_eq_getElem hlt10, Option.getD_some] at hc
    exact hc
  · have he := (hchk j k).2
    change ((emptyRowM31 j.val).val[k.val]?.getD 0#u32).val = _ at he
    rw [List.getElem?_eq_getElem hlt10, Option.getD_some] at he
    unfold absM31 digestOfNats
    rw [he]

private theorem bounded_append_carry_1 :
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry 1#u64 = Result.ok 1#usize := by
  unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  have h1 : (0#usize < 20#usize) := by decide
  have h2 : (1#u64 &&& 1#u64) = 1#u64 := by decide
  have h3 : Std.U64.wrapping_shr 1#u64 1#u32 = 0#u64 := by decide
  have h4 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have h2s : 2 < UScalar.size .Usize := UScalar.hSize 2#usize
    change (0 + 1) % UScalar.size .Usize = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [h1, ↓reduceIte, Aeneas.Std.lift, h2, h3, h4, bind_ok]
  rw [loop]
  have h5 : (1#usize < 20#usize) := by decide
  have h6 : (0#u64 &&& 1#u64) ≠ 1#u64 := by decide
  simp [h5, h6]

private theorem shr1_ge2 : ∀ n : Fin 20, 2 ≤ n.val →
    (Std.U64.wrapping_shr 1#u64 (U32.ofNat n.val (by have := n.isLt; change n.val ≤ 4294967295; omega)) &&& 1#u64) = 0#u64 := by
  decide

private theorem encodeWords_digestOfNats (xs : List ℕ)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    encodeWords (digestOfNats xs) =
      (List.ofFn fun i : Fin 10 => le32 (xs[i.val]?.getD 0)).flatten := by
  unfold encodeWords digestOfNats
  congr 1; congr 1; funext i
  rw [ZMod.val_natCast_of_lt (hxs i)]

private theorem encodeWords_frontierNats (f : ℕ → List ℕ)
    (hf : ∀ j : Fin 20, ∀ k : Fin 10, (f j.val)[k.val]?.getD 0 < p) :
    encodeWords (fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      digestOfNats (f j.1.val) j.2) =
    (List.ofFn fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      le32 ((f j.1.val)[j.2.val]?.getD 0)).flatten := by
  unfold encodeWords digestOfNats
  congr 1; congr 1; funext i
  let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
  rw [ZMod.val_natCast_of_lt (hf j.1 j.2)]

private def encodeList10 (xs : List ℕ) : Bytes :=
  (List.ofFn fun i : Fin 10 => le32 (xs[i.val]?.getD 0)).flatten

private def encodeFrontier20 (f : ℕ → List ℕ) : Bytes :=
  (List.ofFn fun i : Fin (20 * 10) =>
    let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
    le32 ((f j.1.val)[j.2.val]?.getD 0)).flatten

private theorem encodeFrontier20_eq_flatten (f : ℕ → List ℕ) :
    encodeFrontier20 f = (List.ofFn fun j : Fin 20 => encodeList10 (f j.val)).flatten := by
  have hmap : (List.ofFn fun j : Fin 20 => encodeList10 (f j.val)) =
      (List.ofFn fun j : Fin 20 => List.ofFn fun k : Fin 10 => le32 ((f j.val)[k.val]?.getD 0)).map List.flatten := by
    rw [List.map_ofFn]; rfl
  rw [hmap, ← List.flatten_flatten]
  unfold encodeFrontier20
  congr 1

private theorem list_split_40 (xs : List UInt8) (h : xs.length = 800) :
    xs = (List.ofFn fun j : Fin 20 => (xs.drop (40 * j.val)).take 40).flatten := by
  have hgo : ∀ (k : ℕ) (ys : List UInt8), ys.length = 40 * k →
      ys = (List.ofFn fun j : Fin k => (ys.drop (40 * j.val)).take 40).flatten := by
    intro k; induction k with
    | zero => intro ys hy; cases ys <;> simp at hy ⊢
    | succ k ih =>
      intro ys hy
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_succ]
      have htail : (ys.drop 40).length = 40 * k := by rw [List.length_drop, hy]; omega
      have hrec := ih (ys.drop 40) htail
      conv_lhs => rw [← List.take_append_drop 40 ys]
      congr 1
      rw [hrec]
      congr 1; congr 1; funext j
      rw [List.drop_drop, show 40 + 40 * j.val = 40 * (j.val + 1) by omega]
  exact hgo 20 xs h

private theorem list_split5 {α : Type} (xs : List α) (h : xs.length = 2037) :
    xs = xs.take 8 ++ (xs.drop 8).take 316 ++ (xs.drop 324).take 17 ++
         (xs.drop 341).take 848 ++ (xs.drop 1189).take 848 := by
  have h1 : xs = xs.take 8 ++ xs.drop 8 := (List.take_append_drop 8 xs).symm
  have h2 : xs.drop 8 = (xs.drop 8).take 316 ++ xs.drop 324 := by
    rw [show (324 : ℕ) = 8 + 316 by decide, ← List.drop_drop]; exact (List.take_append_drop 316 _).symm
  have h3 : xs.drop 324 = (xs.drop 324).take 17 ++ xs.drop 341 := by
    rw [show (341 : ℕ) = 324 + 17 by decide, ← List.drop_drop]; exact (List.take_append_drop 17 _).symm
  have h4 : xs.drop 341 = (xs.drop 341).take 848 ++ xs.drop 1189 := by
    rw [show (1189 : ℕ) = 341 + 848 by decide, ← List.drop_drop]; exact (List.take_append_drop 848 _).symm
  have h5 : xs.drop 1189 = (xs.drop 1189).take 848 := by
    rw [List.take_of_length_le]; rw [List.length_drop, h]
  conv_lhs => rw [h1, h2, h3, h4, h5]
  simp only [List.append_assoc]

private theorem fromLEBytes_cons_nat_iff (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb, BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]; omega

private theorem u64_to_le_bytes_small (x : U64) (hx : x.val < 256) :
    bytes (core.num.U64.to_le_bytes x).val = [x.val.toUInt8, 0, 0, 0, 0, 0, 0, 0] := by
  have hl : x.bv.toLEBytes.length = 8 := by
    have hp := (core.num.U64.to_le_bytes x).property
    unfold core.num.U64.to_le_bytes at hp
    rw [Array.from_val, List.length_map] at hp
    exact hp
  rcases hsplit : x.bv.toLEBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · have hnat : (BitVec.fromLEBytes x.bv.toLEBytes).toNat = x.val := by
      have h := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (b := x.bv) (by decide))
      rw [BitVec.toNat_cast] at h
      exact h.trans (U64.bv_toNat x)
    rw [hsplit] at hnat
    simp only [fromLEBytes_cons_nat_iff] at hnat
    have hnil : (BitVec.fromLEBytes []).toNat = 0 := rfl
    rw [hnil] at hnat
    have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
    have hb4 := b4.isLt; have hb5 := b5.isLt; have hb6 := b6.isLt; have hb7 := b7.isLt
    have e0 : b0.toNat = x.val := by omega
    have e1 : b1.toNat = 0 := by omega
    have e2 : b2.toNat = 0 := by omega
    have e3 : b3.toNat = 0 := by omega
    have e4 : b4.toNat = 0 := by omega
    have e5 : b5.toNat = 0 := by omega
    have e6 : b6.toNat = 0 := by omega
    have e7 : b7.toNat = 0 := by omega
    unfold core.num.U64.to_le_bytes bytes byte
    rw [Array.from_val, hsplit]
    change [b0.toNat.toUInt8, b1.toNat.toUInt8, b2.toNat.toUInt8, b3.toNat.toUInt8,
      b4.toNat.toUInt8, b5.toNat.toUInt8, b6.toNat.toUInt8, b7.toNat.toUInt8] = _
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl
  · simp [hsplit] at hl

private def addrOfNats (xs : List ℕ) : Payment.Address :=
  fun i => ⟨(xs[i.val]?.getD 0) % 256, Nat.mod_lt _ (by decide)⟩

private theorem addr_addrOfNats (xs : List ℕ) (hlen : xs.length = 32) :
    Run.addr (addrOfNats xs) = xs.map Nat.toUInt8 := by
  unfold Run.addr addrOfNats
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hlen])
  intro i hi _
  have hi' : i < xs.length := by rw [hlen]; simpa [List.length_ofFn] using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hi', Option.getD_some]
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8]

private theorem addrOfNats_ne_zero (xs : List ℕ) (i : Fin 32) (h : xs[i.val]?.getD 0 % 256 ≠ 0) :
    addrOfNats xs ≠ 0 := by
  intro heq
  have := congrArg Fin.val (congrFun heq i)
  exact h this

private def u8ArrOfNats (xs : List ℕ) (hlen : xs.length = 32) : Array U8 32#usize :=
  Array.from (n := 32#usize) (xs.map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map, hlen]; rfl)

private theorem u8ArrOfNats_match (xs : List ℕ) (hlen : xs.length = 32) :
    ∀ i : Fin 32, ∃ u, (u8ArrOfNats xs hlen).val[i.val]? = some u ∧
      (byte u).toNat = (addrOfNats xs i).val := by
  intro i
  have hi : i.val < xs.length := by omega
  refine ⟨u8OfByte (xs[i.val]'hi).toUInt8, ?_, ?_⟩
  · simp [u8ArrOfNats, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hi]
  · rw [byte_u8OfByte]
    simp [addrOfNats, List.getElem?_eq_getElem hi, Nat.toUInt8]

private theorem u8ArrOfNats_bytes_eq (xs : List ℕ) (hlen : xs.length = 32) :
    bytes (u8ArrOfNats xs hlen).val = xs.map Nat.toUInt8 := by
  unfold bytes u8ArrOfNats
  rw [Array.from_val, List.map_map]
  simp [Function.comp_def, byte_u8OfByte]

""")


def generate_withdrawal(wd: dict) -> str:
    p = wd["pub"]
    pr_sha = hashlib.sha256(wd["proof_bytes"]).hexdigest()
    digs, raws, residues = scan_info(wd)
    u0, u1 = first_unsorted_pair(residues)
    assert residues[u0] > residues[u1]
    assert p["append_idx"] == 1 and p["next"] == 2 and p["seq_num"] == 1 and p["anchor_seq"] == 1
    out_lane = p["nullifier"][0] & 7
    assert out_lane == 3
    pool_b = bytes(p["pool"])
    dom_b = bytes(p["domain"])
    pay_b = bytes(p["payout"])
    dst_b = bytes(p["destination"])
    del_b = bytes(p["delivery"])
    pool_nz = next(i for i, b in enumerate(pool_b) if b != 0)
    dom_nz = next(i for i, b in enumerate(dom_b) if b != 0)
    pay_nz = next(i for i, b in enumerate(pay_b) if b != 0)
    dst_nz = next(i for i, b in enumerate(dst_b) if b != 0)

    lines: list[str] = []
    w = lines.append
    w(f"""import iff.TopIff
import rev.FixtureScan
import fwd8.Fixture8

/-!
# Concrete Non-Vacuity on the Pinned `V2-PIN-5` Withdrawal (`{pr_sha[:8]}`) (`iff.NonVacuity`)

Instantiates the unified verifier equivalence (`iff.TopIff`) on the pinned `V2-PIN-5`
Option B3 withdrawal fixture `docs/v2-128/b3replay/chain-fixtures/step3_withdrawal_C1_to_C2`
(`2,037`-byte statement + `65,372`-byte proof; proof SHA-256 `{pr_sha[:16]}...`, magic
`ASPIS5F5`, `output_lane = {out_lane}`, `1,263` SHA-256 queries).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.Fixture

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff

/-! ### 1. Elaboration-time loading of `step3_withdrawal_C1_to_C2` (`V2-PIN-5`) -/

open Lean Elab Command in
run_cmd do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let cfDir := dir / ".." / ".." / "b3replay" / "chain-fixtures"
  let stmtBs ← IO.FS.readBinFile (cfDir / "step3_withdrawal_C1_to_C2.statement.bin")
  let proofBs ← IO.FS.readBinFile (cfDir / "step3_withdrawal_C1_to_C2.proof.bin")
  unless stmtBs.size == 2037 do throwError "Unexpected statement length: {{stmtBs.size}}"
  unless proofBs.size == 65372 do throwError "Unexpected proof length: {{proofBs.size}}"
  let pubList := stmtBs.data.toList.map UInt8.toNat
  let headStr := String.ofList ((proofBs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let tailList := (proofBs.extract 64952 65372).data.toList.map UInt8.toNat
  unless ((headStr.toList.map (fun c => c.toNat.toUInt8)) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "withdrawal full-head conversion failed"
  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Iff.Fixture.withdrawalPubNat (toTypeExpr (List Nat)) (toExpr pubList)
  add `V2.Refine.Iff.Fixture.withdrawalProofHead (mkConst ``String) (mkStrLit headStr)
  add `V2.Refine.Iff.Fixture.withdrawalProofTail (toTypeExpr (List Nat)) (toExpr tailList)

def fixturePubBytes : Bytes := withdrawalPubNat.map Nat.toUInt8

def fixtureProofPrefix : Bytes := Fwd8.proofPrefix
def fixtureProofHints : Bytes := Fwd8.proofHints
def fixtureProofBytes : Bytes := Fwd8.proofBytes37

theorem fixturePubBytes_length : fixturePubBytes.length = 2037 := by
  rw [fixturePubBytes, List.length_map]; rfl

theorem fixtureProofPrefix_length : fixtureProofPrefix.length = 64952 := Fwd8.prefix_size
theorem fixtureProofHints_length : fixtureProofHints.length = 420 := Fwd8.tail_size
theorem fixtureProofBytes_length : fixtureProofBytes.length = 65372 := Fwd8.withdrawal_size

private def u8OfByte (b : UInt8) : U8 :=
  U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)

private theorem byte_u8OfByte (b : UInt8) : byte (u8OfByte b) = b := by
  apply UInt8.toNat_inj.mp
  rw [byte_val]; simp [u8OfByte]

def fixtureProof : Slice U8 := Fwd8.withdrawal37

theorem fixtureProof_bytes : bytes fixtureProof.val = fixtureProofBytes := Fwd8.withdrawal_bytes

theorem fixtureProof_len : fixtureProof.val.length = 65372 := by
  rw [← bytes_length, fixtureProof_bytes, fixtureProofBytes_length]

theorem fixtureProof_take16 :
    (bytes fixtureProof.val).take 16 = Pin3Wire.pin3MagicBytes ++ [2] ++ List.replicate 7 0 :=
  Fwd8.withdrawal_take16

theorem fixtureProof_magic_pin5 :
    (bytes fixtureProof.val).take 8 = Pin3Wire.pin3MagicBytes :=
  Fwd8.withdrawal_magic_pin5

theorem fixtureProof_byte6_eq_70 : (bytes fixtureProof.val)[6]? = some (70 : UInt8) :=
  Fwd8.withdrawal_byte6_eq_70

def fixtureSlices : CanonicalPublicSlices where
  pay_bytes := Array.to_slice (Array.from (n := 316#usize)
    (((withdrawalPubNat.drop 8).take 316).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  live_tree_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((withdrawalPubNat.drop 341).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  afterstate_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((withdrawalPubNat.drop 1189).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))

theorem fixtureSlices_sizes : SliceSizes fixtureSlices := by
  have hlen : withdrawalPubNat.length = 2037 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [fixtureSlices, hlen]

/-! ### 2. Concrete public statement (`fixturePub`, `fixturePay`, `fixtureEnv`) -/

private def natAnchorRoot : List ℕ :=
  {fmt_list(p['anchor'])}

private def natNullifier : List ℕ :=
  {fmt_list(p['nullifier'])}

private def natChange : List ℕ :=
  {fmt_list(p['change'])}

private def natCurrRoot : List ℕ :=
  {fmt_list(p['current'])}

private def natNextRoot : List ℕ :=
  {fmt_list(p['next_root'])}

private def natFront0 : List ℕ :=
  {fmt_list(p['frontier'][0])}

private def natAfter1 : List ℕ :=
  {fmt_list(p['after'][1])}

private def natPoolAddr : List ℕ :=
  {fmt_u8_list(pool_b)}

private def natDomainAddr : List ℕ :=
  {fmt_u8_list(dom_b)}

private def natPayoutAddr : List ℕ :=
  {fmt_u8_list(pay_b)}

private def natDestAddr : List ℕ :=
  {fmt_u8_list(dst_b)}

private def natDeliveryAddr : List ℕ :=
  {fmt_u8_list(del_b)}

private def m31OfNat (n : ℕ) : aspis_core.field.M31 :=
  U32.ofNat (n % 2147483648) (by
    have := Nat.mod_lt n (by decide : 0 < 2147483648)
    change n % 2147483648 ≤ 4294967295; omega)

private def m31Digest (xs : List ℕ) (hlen : xs.length = 10) : Array aspis_core.field.M31 10#usize :=
  Array.from (n := 10#usize) (xs.map m31OfNat) (by rw [List.length_map, hlen]; rfl)

private def emptyRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]?.getD (Array.repeat 10#usize 0#u32)

private def frontRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 0 then m31Digest natFront0 rfl
  else emptyRowM31 j

private def afterRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 1 then m31Digest natAfter1 rfl
  else emptyRowM31 j
""")
    emit_common_helpers(w)
    w(f"""def fixturePub : PairForestTerminalStatement24 where
  payment := .Withdrawal {{
    pool := u8ArrOfNats natPoolAddr rfl
    deployment_domain := u8ArrOfNats natDomainAddr rfl
    anchor_sequence := 1#u64
    anchor_root := m31Digest natAnchorRoot rfl
    nullifier := m31Digest natNullifier rfl
    asset_id := {p['asset']}#u32
    amount := {p['amount']}#u32
    destination_token_account := u8ArrOfNats natDestAddr rfl
    change_commitment := m31Digest natChange rfl
    fee_amount := {p['fee']}#u32
    fee_payout_token_account := u8ArrOfNats natPayoutAddr rfl
    delivery_digest := u8ArrOfNats natDeliveryAddr rfl
    expiry_slot := 0#u32
  }}
  transition := {{
    live_snapshot := {{
      pool := u8ArrOfNats natPoolAddr rfl
      deployment_domain := u8ArrOfNats natDomainAddr rfl
      sequence := 1#u64
      next_pair_index := 1#u64
      current_root := m31Digest natCurrRoot rfl
      frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }}
    candidate_afterstate := {{
      next_pair_index := 2#u64
      next_root := m31Digest natNextRoot rfl
      next_frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }}
    output_lane := {out_lane}#u8
    checkpoint_sequence := 1#u64
  }}

private def frontNats (j : ℕ) : List ℕ :=
  if j = 0 then natFront0
  else Payment.emptyRoots[j]?.getD []

private def afterNats (j : ℕ) : List ℕ :=
  if j = 1 then natAfter1
  else Payment.emptyRoots[j]?.getD []

def fixturePay : Payment.Public where
  transfer := false
  asset := ({p['asset']} : M)
  fee := ({p['fee']} : M)
  amount := ({p['amount']} : M)
  anchor := digestOfNats natAnchorRoot
  nullifier := digestOfNats natNullifier
  recipient := fun _ => 0
  change := digestOfNats natChange
  nextRoot := digestOfNats natNextRoot
  appendIndex := 1
  frontier := fun j => digestOfNats (frontNats j)
  after := fun j => digestOfNats (afterNats j)
  pool := addrOfNats natPoolAddr
  domain := addrOfNats natDomainAddr
  payout := addrOfNats natPayoutAddr
  destination := addrOfNats natDestAddr
  livePool := addrOfNats natPoolAddr
  liveDomain := addrOfNats natDomainAddr
  sequenceNumber := 1
  next := 2
  current := digestOfNats natCurrRoot

def fixtureEnv : Envelope where
  anchorSequence := ⟨1, by decide⟩
  delivery := addrOfNats natDeliveryAddr

/-! ### 3. Discharging `Payment.validate`, `StatementValid`, `StatementMatch`, and `CommonCaller` -/

private theorem carry_fixture : Payment.carry fixturePay.toStatement = 1 := rfl

theorem fixture_payment_validate : Payment.validate fixturePay = some fixturePay.toStatement := by
  have hasset : ({p['asset']} : M).val < 2 ^ 31 - 1 := by
    change (({p['asset']} : ℕ) : M).val < 2 ^ 31 - 1
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee : ({p['fee']} : M).val < 2 ^ 30 := by
    change (({p['fee']} : ℕ) : M).val < 2 ^ 30
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee_pos : ({p['fee']} : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show ({p['fee']} : M).val = {p['fee']} from ZMod.val_natCast_of_lt (by unfold p; decide)] at hv
    simp at hv
  have hamt_pos : ({p['amount']} : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show ({p['amount']} : M).val = {p['amount']} from ZMod.val_natCast_of_lt (by unfold p; decide)] at hv
    simp at hv
  have hamt_lt : ({p['amount']} : M).val < 2 ^ 30 := by
    change (({p['amount']} : ℕ) : M).val < 2 ^ 30
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hpay : Payment.paymentValid fixturePay := by
    refine ⟨addrOfNats_ne_zero natPoolAddr ⟨{pool_nz}, by decide⟩ (by unfold natPoolAddr; decide),
      addrOfNats_ne_zero natDomainAddr ⟨{dom_nz}, by decide⟩ (by unfold natDomainAddr; decide),
      hfee, ?_, ?_⟩
    · exact ⟨fun h => absurd h hfee_pos, fun h => absurd h (addrOfNats_ne_zero natPayoutAddr ⟨{pay_nz}, by decide⟩ (by unfold natPayoutAddr; decide))⟩
    · intro _
      exact ⟨by
          change 0 < ({p['amount']} : M).val
          have hv : ({p['amount']} : M).val = {p['amount']} := ZMod.val_natCast_of_lt (by unfold p; decide)
          rw [hv]; decide,
        hamt_lt,
        addrOfNats_ne_zero natDestAddr ⟨{dst_nz}, by decide⟩ (by unfold natDestAddr; decide)⟩
  have htr : Payment.transitionValid fixturePay := by
    refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hne1 : j ≠ 1 := hne
    by_cases h0 : j = 0
    · subst h0
      simp only [fixturePay, carry_fixture, show 0 < 1 by decide, true_or, ↓reduceIte, afterNats]
      rfl
    · have hbit : (1 : ℕ).testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge2 : 2 ≤ j := by omega
        have hlt : 1 < 2 ^ j := calc 1 < 4 := by decide
          _ = 2 ^ 2 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge2
        simp [Nat.div_eq_of_lt hlt]
      simp only [fixturePay, carry_fixture, hbit, or_true, ↓reduceIte, afterNats, hne1]
      rfl
  have hc0 : Payment.canonicalTree fixturePay.appendIndex fixturePay.current fixturePay.frontier := by
    refine ⟨by decide, fun h => by simp [fixturePay] at h, ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := by intro h; subst h; simp [fixturePay] at hbit
    simp only [fixturePay, frontNats, hj0, ↓reduceIte]
    rfl
  have hc1 : Payment.canonicalTree fixturePay.next fixturePay.nextRoot fixturePay.after := by
    refine ⟨by decide, fun h => by simp [fixturePay] at h, ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := by
      intro h; subst h
      change Nat.testBit 2 1 = false at hbit
      exact absurd hbit (by decide)
    simp only [fixturePay, afterNats, hj1, ↓reduceIte]
    rfl
  exact (Payment.validated fixturePay fixturePay.toStatement).mpr ⟨⟨hpay, htr, hc0, hc1⟩, rfl⟩

theorem fixture_statementValid : StatementValid fixturePub := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  refine ⟨?_, u8ArrOfNats natPoolAddr rfl, u8ArrOfNats natDomainAddr rfl, rfl, rfl, ?_⟩
  · -- PaymentPublic24.validate (V2-PIN-5 Option B3: no cm[9] != 0 check)
    unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate fixturePub
    dsimp only
    rw [partialEqArray_u8_ne_zero _ {pool_nz} (by decide) (by unfold u8ArrOfNats natPoolAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_u8_ne_zero _ {dom_nz} (by decide) (by unfold u8ArrOfNats natDomainAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hasset : ¬({p['asset']}#u32 ≥ aspis_core.field.P) := by unfold aspis_core.field.P; decide
    have hamt0 : ¬({p['amount']}#u32 = 0#u32) := by decide
    have hvl : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    have hamt_lt : ¬({p['amount']}#u32 ≥ 1073741824#u32) := by decide
    have hfee_lt : ¬({p['fee']}#u32 ≥ 1073741824#u32) := by decide
    simp only [hasset, hamt0, hvl, hamt_lt, ↓reduceIte, bind_ok]
    rw [partialEqArray_u8_ne_zero _ {dst_nz} (by decide) (by unfold u8ArrOfNats natDestAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natAnchorRoot rfl hanch), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natNullifier rfl hnull), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natChange rfl hchg), bind_ok]
    simp only [↓reduceIte, hfee_lt]
    rw [partialEqArray_u8_ne_zero _ {pay_nz} (by decide) (by unfold u8ArrOfNats natPayoutAddr; decide), bind_ok]
    simp only [show (({p['fee']}#u32 = 0#u32) != false) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · -- validate_transition_24
    unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 fixturePub
    dsimp only
    have hu8_ne : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
      simp [core.cmp.impls.PartialEqU8.ne]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcap : aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
      unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      rfl
    have hseq : (1#u64 != 1#u64) = false := by decide
    have hltcap : ¬(1#u64 ≥ 1048576#u64) := by decide
    have hchk : U64.checked_add 1#u64 1#u64 = some 2#u64 := rfl
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some 2#u64) (some 2#u64) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, hcap, hltcap, hchk, Aeneas.Std.lift, hoptne,
      bind_ok, bounded_append_carry_1]
    let fArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    let aArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    have hm31_refl : ∀ x : aspis_core.field.M31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = Result.ok false := by
      intro x
      change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
      simp
    have hloop : ∀ (k : ℕ) (lvl : Usize), lvl.val + k = 20 →
        aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop fArr aArr 1#u64 1#usize lvl =
          Result.ok (.Ok ()) := by
      intro k; induction k with
      | zero =>
        intro lvl hlvl
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
        have hge : ¬(lvl < 20#usize) := by show ¬(lvl.val < 20); omega
        simp [hge]
      | succ k ih =>
        intro lvl hlvl
        have hstep_lvl : (Std.Usize.wrapping_add lvl 1#usize).val + k = 20 := by
          rw [Usize.wrapping_add_val_eq]
          have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
          change (lvl.val + 1) % UScalar.size .Usize + k = 20
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbody : aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
            fArr aArr 1#u64 1#usize lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := by show lvl.val < 20; omega
          simp only [hlt20, ↓reduceIte]
          by_cases h1 : lvl = 1#usize
          · subst h1
            simp [Aeneas.Std.lift]
          · have hne1 : (lvl != 1#usize) = true := bne_iff_ne.mpr h1
            simp only [hne1, ↓reduceIte]
            have ha_get : aArr.val[lvl.val]? = some (afterRowM31 lvl.val) := by
              simp only [aArr, Array.from_val, List.getElem?_ofFn, show lvl.val < 20 by omega, ↓reduceDIte]
            have he_get := emptyRowM31_eq_getElem ⟨lvl.val, by omega⟩
            have ha_idx : Array.index_usize aArr lvl = Result.ok (afterRowM31 lvl.val) := by
              simp [Array.index_usize, ha_get]
            have he_idx : Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl =
                Result.ok (emptyRowM31 lvl.val) := by
              simp [Array.index_usize, he_get]
            by_cases h0 : lvl.val = 0
            · have hlt1 : lvl < 1#usize := by show lvl.val < 1; omega
              have ha0 : afterRowM31 lvl.val = emptyRowM31 lvl.val := by rw [h0]; rfl
              simp [hlt1, he_idx, ha_idx, ha0, partialEqArray_refl_ne _ hm31_refl, Aeneas.Std.lift]
            · have hnotlt1 : ¬(lvl < 1#usize) := by show ¬(lvl.val < 1); omega
              have hcast : UScalar.cast .U32 lvl = U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega) := by
                apply UScalar.eq_of_val_eq
                rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by show lvl.val < 2 ^ 32; omega)]; rfl
              simp only [hnotlt1, ↓reduceIte, Aeneas.Std.lift, hcast, bind_ok]
              have hge2 : 2 ≤ lvl.val := by
                have : lvl.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
                omega
              have hshr0 := shr1_ge2 ⟨lvl.val, by omega⟩ hge2
              have hae : afterRowM31 lvl.val = emptyRowM31 lvl.val := by
                unfold afterRowM31; rw [ite_eq_right (by omega)]
              simp [hshr0, he_idx, ha_idx, hae, partialEqArray_refl_ne _ hm31_refl]
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; rw [hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl

theorem fixture_statementMatch : StatementMatch fixturePub fixturePay.toStatement where
  payment_variant := by
    have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
    have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
    have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
    refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl,
      m31Digest_match natAnchorRoot rfl hanch,
      m31Digest_match natNullifier rfl hnull,
      m31Digest_match natChange rfl hchg⟩
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
  append_index := rfl
  next_root := m31Digest_match natNextRoot rfl (by unfold natNextRoot p; decide)
  frontier := by
    intro j
    refine ⟨frontRowM31 j.val, ?_, ?_⟩
    · simp only [fixturePub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (frontRowM31 j.val) (digestOfNats (frontNats j.val))
      unfold frontRowM31 frontNats
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte]
        exact m31Digest_match natFront0 rfl (by unfold natFront0 p; decide)
      · simp only [h0, ↓reduceIte]
        exact emptyRowM31_match j
  after := by
    intro j
    refine ⟨afterRowM31 j.val, ?_, ?_⟩
    · simp only [fixturePub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (afterRowM31 j.val) (digestOfNats (afterNats j.val))
      unfold afterRowM31 afterNats
      by_cases h1 : j.val = 1
      · simp only [h1, ↓reduceIte]
        exact m31Digest_match natAfter1 rfl (by unfold natAfter1 p; decide)
      · simp only [h1, ↓reduceIte]
        exact emptyRowM31_match j

private def fixturePayBytesComputed : Bytes :=
  "ASP24WD1".toUTF8.data.toList ++
  natPoolAddr.map Nat.toUInt8 ++
  natDomainAddr.map Nat.toUInt8 ++
  u64 1 ++ le32 {p['asset']} ++
  encodeList10 natAnchorRoot ++
  encodeList10 natNullifier ++
  (le32 {p['amount']} ++ natDestAddr.map Nat.toUInt8 ++ le32 0) ++
  encodeList10 natChange ++
  le32 {p['fee']} ++
  natPayoutAddr.map Nat.toUInt8 ++
  natDeliveryAddr.map Nat.toUInt8 ++
  le32 0

theorem fixture_publicBytes_eq : publicBytes fixturePay fixtureEnv = fixturePubBytes := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  have hcurr : ∀ i : Fin 10, natCurrRoot[i.val]?.getD 0 < p := by unfold natCurrRoot p; decide
  have hnext : ∀ i : Fin 10, natNextRoot[i.val]?.getD 0 < p := by unfold natNextRoot p; decide
  have hempty_lt : ∀ j : Fin 20, ∀ k : Fin 10, (Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0 < p := by
    unfold Payment.emptyRoots p; decide
  have hf0_lt : ∀ k : Fin 10, natFront0[k.val]?.getD 0 < p := by unfold natFront0 p; decide
  have ha1_lt : ∀ k : Fin 10, natAfter1[k.val]?.getD 0 < p := by unfold natAfter1 p; decide
  have hf : ∀ j : Fin 20, ∀ k : Fin 10, (frontNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold frontNats
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact hf0_lt k
    · simp only [h0, ↓reduceIte]; exact hempty_lt j k
  have ha : ∀ j : Fin 20, ∀ k : Fin 10, (afterNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold afterNats
    by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]; exact ha1_lt k
    · simp only [h1, ↓reduceIte]; exact hempty_lt j k
  have hasset_v : ({p['asset']} : M).val = {p['asset']} := by
    change (({p['asset']} : ℕ) : M).val = {p['asset']}; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hamt_v : ({p['amount']} : M).val = {p['amount']} := by
    change (({p['amount']} : ℕ) : M).val = {p['amount']}; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hfee_v : ({p['fee']} : M).val = {p['fee']} := by
    change (({p['fee']} : ℕ) : M).val = {p['fee']}; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hnul0 : (digestOfNats natNullifier 0).val = {p['nullifier'][0]} := by
    unfold digestOfNats
    change (({p['nullifier'][0]} : ℕ) : M).val = {p['nullifier'][0]}
    exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h_hdr : "ASF24V01".toUTF8.data.toList = fixturePubBytes.take 8 := by
    unfold fixturePubBytes; decide
  have h_pay : fixturePayBytesComputed = (fixturePubBytes.drop 8).take 316 := by
    unfold fixturePayBytesComputed fixturePubBytes encodeList10
      natPoolAddr natDomainAddr natPayoutAddr natDestAddr natDeliveryAddr
      natAnchorRoot natNullifier natChange le32 u64
    decide
  have h_lane : ([({p['nullifier'][0]} : ℕ).toUInt8 &&& 7] ++ u64 1 ++ u64 1) =
      (fixturePubBytes.drop 324).take 17 := by
    unfold fixturePubBytes u64 le32; decide
  have h_live_head : u64 1 ++ encodeList10 natCurrRoot = (fixturePubBytes.drop 341).take 48 := by
    unfold fixturePubBytes encodeList10 natCurrRoot u64 le32; decide
  have hf_eq : ∀ j : Fin 20,
      encodeList10 (frontNats j.val) = (((fixturePubBytes.drop 389).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold fixturePubBytes encodeList10 frontNats natFront0 Payment.emptyRoots le32; decide)
  have h_live : u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats =
      (fixturePubBytes.drop 341).take 848 := by
    have hsp : (fixturePubBytes.drop 341).take 848 =
        (fixturePubBytes.drop 341).take 48 ++ (fixturePubBytes.drop 389).take 800 := by
      have := (List.take_append_drop 48 ((fixturePubBytes.drop 341).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 341 + 48 = 389 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_live_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((fixturePubBytes.drop 389).take 800) (by simp [fixturePubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext hf_eq)))
  have h_after_head : u64 2 ++ encodeList10 natNextRoot = (fixturePubBytes.drop 1189).take 48 := by
    unfold fixturePubBytes encodeList10 natNextRoot u64 le32; decide
  have ha_eq : ∀ j : Fin 20,
      encodeList10 (afterNats j.val) = (((fixturePubBytes.drop 1237).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold fixturePubBytes encodeList10 afterNats natAfter1 Payment.emptyRoots le32; decide)
  have h_after : u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats =
      (fixturePubBytes.drop 1189).take 848 := by
    have hsp : (fixturePubBytes.drop 1189).take 848 =
        (fixturePubBytes.drop 1189).take 48 ++ (fixturePubBytes.drop 1237).take 800 := by
      have := (List.take_append_drop 48 ((fixturePubBytes.drop 1189).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 1189 + 48 = 1237 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_after_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((fixturePubBytes.drop 1237).take 800) (by simp [fixturePubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext ha_eq)))
  unfold publicBytes Run.payment Run.state fixturePay fixtureEnv
  simp only [Bool.false_eq_true, ↓reduceIte,
    addr_addrOfNats natPoolAddr rfl, addr_addrOfNats natDomainAddr rfl,
    addr_addrOfNats natPayoutAddr rfl, addr_addrOfNats natDestAddr rfl,
    addr_addrOfNats natDeliveryAddr rfl,
    hasset_v, hamt_v, hfee_v, hnul0,
    encodeWords_digestOfNats natAnchorRoot hanch,
    encodeWords_digestOfNats natNullifier hnull,
    encodeWords_digestOfNats natChange hchg,
    encodeWords_digestOfNats natCurrRoot hcurr,
    encodeWords_digestOfNats natNextRoot hnext,
    encodeWords_frontierNats frontNats hf,
    encodeWords_frontierNats afterNats ha]
  change "ASF24V01".toUTF8.data.toList ++ fixturePayBytesComputed ++
    ([({p['nullifier'][0]} : ℕ).toUInt8 &&& 7] ++ u64 1 ++ u64 1) ++
    (u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats) ++
    (u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats) = fixturePubBytes
  rw [h_hdr, h_pay, h_lane, h_live, h_after, ← list_split5 fixturePubBytes fixturePubBytes_length]

theorem fixture_publicMatch_slices :
    PublicMatch fixturePub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) := by
  refine ⟨fixtureSlices_sizes, ?_⟩
  rw [fixture_publicBytes_eq]
  have hp : bytes fixtureSlices.pay_bytes.val = (fixturePubBytes.drop 8).take 316 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hl : bytes fixtureSlices.live_tree_bytes.val = (fixturePubBytes.drop 341).take 848 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have ha : bytes fixtureSlices.afterstate_bytes.val = (fixturePubBytes.drop 1189).take 848 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hid : bytes identifier.val = fixturePubBytes.take 8 := by
    unfold bytes identifier byte fixturePubBytes; decide
  have hlane : bytes (laneBytes fixturePub) = (fixturePubBytes.drop 324).take 17 := by
    have h1 : laneBytes fixturePub =
        [{out_lane}#u8] ++ (core.num.U64.to_le_bytes 1#u64).val ++ (core.num.U64.to_le_bytes 1#u64).val := rfl
    rw [h1]
    have hb1 : bytes (core.num.U64.to_le_bytes 1#u64).val = [1, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 1#u64 (by decide)
    unfold bytes
    simp only [List.map_append]
    change bytes [{out_lane}#u8] ++ bytes (core.num.U64.to_le_bytes 1#u64).val ++
      bytes (core.num.U64.to_le_bytes 1#u64).val = _
    rw [hb1]
    unfold bytes byte fixturePubBytes; decide
  unfold supplied
  rw [hid, hp, hlane, hl, ha, ← list_split5 fixturePubBytes fixturePubBytes_length]

theorem fixture_inputBytesMatch_slices :
    InputBytesMatch fixturePub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) :=
  (inputBytesMatch_iff_publicMatch_of_valid fixture_statementValid (some fixtureSlices) _).mpr
    fixture_publicMatch_slices

theorem fixture_commonCaller :
    CommonCaller fixturePub (some fixtureSlices) fixturePay fixtureEnv :=
  ⟨fixture_inputBytesMatch_slices, fixture_statementValid, fixture_statementMatch⟩

/-! ### 4. Unique scan order and concrete `StopsMinimal` scan boundary on `step3_withdrawal_C1_to_C2` -/

def fixtureScanBlocks (i : Fin 8) : Option Digest :=
  match i.val with
  | 0 => some {digs[0]}
  | 1 => some {digs[1]}
  | 2 => some {digs[2]}
  | _ => none

def fixtureScanRaw (i : Fin 8) : Option (Fin 8 → Fin (2 ^ 32)) :=
  match i.val with
  | 0 => some ![{', '.join(str(x) for x in raws[0])}]
  | 1 => some ![{', '.join(str(x) for x in raws[1])}]
  | 2 => some ![{', '.join(str(x) for x in raws[2])}]
  | _ => none

def fixtureResidues : List (Fin (2 ^ 21)) :=
  {fmt_list(residues, per_line=7)}

def fixtureIndices : List Line₁ := fixtureResidues.map Exchange.line.symm

theorem fixtureScan_raw_blocks (i : Fin 8) :
    fixtureScanBlocks i = (fixtureScanRaw i).map (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)) := by
  fin_cases i <;> rfl

theorem fixtureScan_unpack_blocks (i : Fin 64) :
    Partial.unpack fixtureScanBlocks i =
      (fixtureScanRaw ⟨i.val / 8, by omega⟩).bind fun f =>
        some (Exchange.line.symm ⟨(f ⟨i.val % 8, by omega⟩).val % 2 ^ 21, Nat.mod_lt _ (by decide)⟩) := by
  unfold Partial.unpack
  dsimp only
  have h1 : (finProdFinEquiv (m := 8) (n := 8)).symm i = (⟨i.val / 8, by omega⟩, ⟨i.val % 8, by omega⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> simp [finProdFinEquiv]
  rw [h1]
  dsimp only
  rw [fixtureScan_raw_blocks ⟨i.val / 8, by omega⟩]
  cases fixtureScanRaw ⟨i.val / 8, by omega⟩ with
  | none => rfl
  | some f =>
    simp only [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]
    rfl

def fixtureResidue (j : Fin 21) : Fin (2 ^ 21) :=
  fixtureResidues[j.val]'(by rw [fixtureResidues]; exact j.isLt)

def fixtureOrd (j : Fin 21) : Line₁ :=
  Exchange.line.symm (fixtureResidue j)

theorem fixture_order_eq_indices (j : Fin 21) :
    fixtureOrd j = fixtureIndices[j.val]'(by
      rw [fixtureIndices, List.length_map, fixtureResidues]; exact j.isLt) := by
  simp [fixtureOrd, fixtureResidue, fixtureIndices]

theorem fixture_order_not_sorted :
    (Exchange.line (fixtureOrd {u0})).val > (Exchange.line (fixtureOrd {u1})).val := by
  simp [fixtureOrd, fixtureResidue, fixtureResidues]

private theorem fixture_hint_first (j : Fin 21) :
    hint fixtureProofBytes j 0 = Payload.word fixtureProofHints (20 * j.val) :=
  Fwd8.hint_first j

def checkFixtureRow (j : Fin 21) : Bool :=
  Payload.word fixtureProofHints (20 * j.val) * (fastPoint (fixtureResidue j).val).1 % pNat == 1

theorem check_fixture_rows (j : Fin 21) : checkFixtureRow j = true := by
  fin_cases j <;> decide

/-- The 420 hint bytes of frozen V2-PIN-5 `step3_withdrawal_C1_to_C2.proof.bin` (`{pr_sha[:12]}...`)
uniquely determine the 21 queried fibres `fixtureOrd` (`{residues[:2]}...`). -/
theorem fixture_order_unique {{lines : Fin 21 → Line₁}}
    (geo : hints (bytes fixtureProof.val) lines) : lines = fixtureOrd := by
  rw [fixtureProof_bytes] at geo
  funext j
  apply line_of_inverse _ _ _ (geo j 0).2
  apply coord_inverse
  rw [fixture_hint_first, fixtureOrd, Equiv.apply_symm_apply]
  exact beq_iff_eq.mp (check_fixture_rows j)

/-- Concrete `StopsMinimal` scan boundary on `fixtureScanBlocks` (SHA-256 outputs at row-34
scan blocks 0, 1, 2): 7 distinct indices after 7 draws (< 21), 15 after 15 draws (< 21), and
21 after 21 draws (`stops.scan = 2`). -/
theorem fixture_stopsMinimal_scan :
    scanOrderProbe fixtureScanBlocks = some fixtureIndices ∧
    (∃ S, Partial.scan 7 (fun i : Fin 7 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card < 21) ∧
    (∃ S, Partial.scan 15 (fun i : Fin 15 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card < 21) ∧
    (∃ S, Partial.scan 21 (fun i : Fin 21 => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card = 21) := by
  have hread21 : ∀ i : Fin 21,
      Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩ =
        some (Exchange.line.symm (fixtureResidues[i.val]'(by rw [fixtureResidues]; exact i.isLt))) := by
    intro i
    rw [fixtureScan_unpack_blocks]
    fin_cases i <;> rfl
  have hscan_full : scanOrderProbe fixtureScanBlocks = some fixtureIndices := by
    unfold scanOrderProbe
    have h := scan_distinct_prefix (Partial.unpack fixtureScanBlocks) [] fixtureIndices
      (by simp [fixtureIndices, fixtureResidues])
      (by simp [fixtureIndices, fixtureResidues])
      (by simpa [fixtureIndices] using (show fixtureResidues.Nodup by decide).map Exchange.line.symm.injective)
      (fun i => by
        simpa [fixtureIndices] using hread21 ⟨i.val, by
          have := i.isLt; simp [fixtureIndices, fixtureResidues] at this; exact this⟩)
    simpa using h
  have hscan_prefix : ∀ (n : ℕ) (hn : n ≤ 21) (rs : List (Fin (2 ^ 21)))
      (hlen : rs.length = n) (_hnd : rs.Nodup)
      (_hmatch : ∀ i : Fin n, Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩ =
        some (Exchange.line.symm (rs[i.val]'(by rw [hlen]; exact i.isLt)))),
      Partial.scan n (fun i : Fin n => Partial.unpack fixtureScanBlocks ⟨i.val, by omega⟩) ∅ =
        some (rs.map Exchange.line.symm).toFinset ∧ (rs.map Exchange.line.symm).toFinset.card = n := by
    intro n hn rs hlen hnd hmatch
    have hgo : ∀ (k : ℕ) (stream : Fin k → Option Line₁) (acc : Finset Line₁) (xs : List Line₁)
        (hxl : xs.length = k), xs.Nodup → (∀ x ∈ xs, x ∉ acc) → acc.card + k ≤ 21 →
        (∀ i : Fin k, stream i = some (xs[i.val]'(by rw [hxl]; exact i.isLt))) →
        Partial.scan k stream acc = some (acc ∪ xs.toFinset) := by
      intro k; induction k with
      | zero =>
        intro stream acc xs hxl _ _ _ _
        cases xs with
        | nil => simp [Partial.scan]
        | cons _ _ => simp at hxl
      | succ k ih =>
        intro stream acc xs hxl hxnd hdisj hcard hst
        cases xs with
        | nil => simp at hxl
        | cons a xs =>
          have hlt21 : acc.card ≠ 21 := by omega
          have h0 : stream 0 = some a := by simpa using hst ⟨0, Nat.zero_lt_succ k⟩
          rw [Partial.scan, ite_eq_right hlt21, h0]
          simp only [Option.bind_eq_bind, Option.bind_some]
          have ha_not : a ∉ acc := hdisj a List.mem_cons_self
          have hcard' : (insert a acc).card + k ≤ 21 := by
            rw [Finset.card_insert_of_notMem ha_not]; omega
          have hdisj' : ∀ x ∈ xs, x ∉ insert a acc := by
            intro x hx hmem
            rcases Finset.mem_insert.mp hmem with rfl | hacc
            · exact (List.nodup_cons.mp hxnd).1 hx
            · exact hdisj x (List.mem_cons_of_mem _ hx) hacc
          have hrec := ih (Fin.tail stream) (insert a acc) xs (by simpa using hxl)
            (List.nodup_cons.mp hxnd).2 hdisj' hcard' (fun i => hst i.succ)
          have hins : @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => Classical.propDecidable (a = b)) a acc =
              @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => instDecidableEqProd a b) a acc := by
            ext x; simp
          rw [hins, hrec]
          congr 1; ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]; tauto
    have hscan := hgo n _ ∅ (rs.map Exchange.line.symm) (by rw [List.length_map, hlen])
      (hnd.map Exchange.line.symm.injective) (by simp) (by simpa using hn)
      (fun i => by simpa using hmatch i)
    rw [Finset.empty_union] at hscan
    exact ⟨hscan, by rw [List.toFinset_card_of_nodup (hnd.map Exchange.line.symm.injective), List.length_map, hlen]⟩
  refine ⟨hscan_full, ?_, ?_, ?_⟩
  · let rs7 := fixtureResidues.take 7
    have h7 := hscan_prefix 7 (by decide) rs7 rfl (by decide) (fun i => by
      simpa [rs7] using hread21 ⟨i.val, by omega⟩)
    exact ⟨_, h7.1, by omega⟩
  · let rs15 := fixtureResidues.take 15
    have h15 := hscan_prefix 15 (by decide) rs15 rfl (by decide) (fun i => by
      simpa [rs15] using hread21 ⟨i.val, by omega⟩)
    exact ⟨_, h15.1, by omega⟩
  · have h21 := hscan_prefix 21 le_rfl fixtureResidues rfl (by decide) hread21
    exact ⟨fixtureIndices.toFinset, h21.1, h21.2⟩

/-! ### 5. Non-vacuous specialization of the headline equivalence & soundness bounds -/

/-- Headline biconditional specialized to the concrete V2-PIN-5 withdrawal fixture
(`step3_withdrawal_C1_to_C2`, proof SHA-256 `{pr_sha[:12]}...`), with `CommonCaller` fully
discharged and zero `solana_hash` axioms. -/
theorem fixture_verify_iff_model_recorded_pure {{Q : ℕ}}
    {{s : SolanaDigest}} {{z : Exchange.Trace}}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z))
      fixturePub (some fixtureSlices) fixtureProof s = Result.ok (.Ok ()) ↔
    ModelAccepted fixturePay fixtureEnv Q z fixtureProofBytes := by
  rw [← fixtureProof_bytes]
  exact verify_iff_model_recorded_pure alloc fixture_commonCaller hClean

/-- Soundness bound at `Q = 2^96` specialized to the V2-PIN-5 withdrawal public payment
and envelope. -/
theorem fixture_soundness_bound_at_2_96 (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  iff_soundness_bound_at_2_96 fixturePay fixtureEnv alloc u bch

/-- Soundness bound at `Q = 2^127` specialized to the V2-PIN-5 withdrawal public payment
and envelope. -/
theorem fixture_soundness_bound_at_2_127 (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  iff_soundness_bound_at_2_127 fixturePay fixtureEnv alloc u bch

#print axioms fixture_payment_validate
#print axioms fixture_statementValid
#print axioms fixture_statementMatch
#print axioms fixture_publicBytes_eq
#print axioms fixture_publicMatch_slices
#print axioms fixture_inputBytesMatch_slices
#print axioms fixture_commonCaller
#print axioms fixture_order_unique
#print axioms fixture_order_eq_indices
#print axioms fixture_order_not_sorted
#print axioms fixture_stopsMinimal_scan
#print axioms fixture_verify_iff_model_recorded_pure
#print axioms fixture_soundness_bound_at_2_96
#print axioms fixture_soundness_bound_at_2_127

end V2.Refine.Iff.Fixture
end
""")
    return "\n".join(lines)


def generate_transfer(tr: dict) -> str:
    p = tr["pub"]
    pr_sha = hashlib.sha256(tr["proof_bytes"]).hexdigest()
    _, _, residues = scan_info(tr)
    u0, u1 = first_unsorted_pair(residues)
    assert residues[u0] > residues[u1]
    assert p["append_idx"] == 1 and p["next"] == 2 and p["seq_num"] == 1 and p["anchor_seq"] == 0
    out_lane = p["nullifier"][0] & 7
    assert out_lane == 2
    pool_b = bytes(p["pool"])
    dom_b = bytes(p["domain"])
    pay_b = bytes(p["payout"])
    del_b = bytes(p["delivery"])
    pool_nz = next(i for i, b in enumerate(pool_b) if b != 0)
    dom_nz = next(i for i, b in enumerate(dom_b) if b != 0)
    pay_nz = next(i for i, b in enumerate(pay_b) if b != 0)

    lines: list[str] = []
    w = lines.append
    w(f"""import iff.NonVacuity

/-!
# Concrete Non-Vacuity on the Pinned `V2-PIN-5` Transfer (`{pr_sha[:8]}`) (`iff.TransferNonVacuity`)

Instantiates the unified verifier equivalence (`iff.TopIff`) on the pinned `V2-PIN-5`
Option B3 transfer fixture `docs/v2-128/b3replay/chain-fixtures/step2_transfer_A_to_R_C1`
(`2,037`-byte statement + `65,372`-byte proof; proof SHA-256 `{pr_sha[:16]}...`, magic
`ASPIS5F5`, `output_lane = {out_lane}`, `1,254` SHA-256 queries).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.TransferFixture

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff

/-! ### 1. Elaboration-time loading of `step2_transfer_A_to_R_C1` (`V2-PIN-5`) -/

open Lean Elab Command in
run_cmd do
  let cfDir := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / ".." / "b3replay" / "chain-fixtures"
  let stmtBs ← IO.FS.readBinFile (cfDir / "step2_transfer_A_to_R_C1.statement.bin")
  let proofBs ← IO.FS.readBinFile (cfDir / "step2_transfer_A_to_R_C1.proof.bin")
  unless stmtBs.size == 2037 do throwError "Unexpected statement length: {{stmtBs.size}}"
  unless proofBs.size == 65372 do throwError "Unexpected proof length: {{proofBs.size}}"
  let pubList := stmtBs.data.toList.map UInt8.toNat
  let magic16 := (proofBs.extract 0 16).data.toList.map UInt8.toNat
  let headStr := String.ofList ((proofBs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let bodyStr := String.ofList ((proofBs.extract 16 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let tailList := (proofBs.extract 64952 65372).data.toList.map UInt8.toNat
  unless (magic16.map Nat.toUInt8 ++ bodyStr.toList.map (fun c => c.toNat.toUInt8) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "transfer proof byte conversion failed"
  unless ((headStr.toList.map (fun c => c.toNat.toUInt8)) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "transfer full-head conversion failed"
  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Iff.TransferFixture.transferPubNat (toTypeExpr (List Nat)) (toExpr pubList)
  add `V2.Refine.Iff.TransferFixture.transferProofMagic16 (toTypeExpr (List Nat)) (toExpr magic16)
  add `V2.Refine.Iff.TransferFixture.transferProofHead (mkConst ``String) (mkStrLit headStr)
  add `V2.Refine.Iff.TransferFixture.transferProofBody (mkConst ``String) (mkStrLit bodyStr)
  add `V2.Refine.Iff.TransferFixture.transferProofTail (toTypeExpr (List Nat)) (toExpr tailList)

def transferPubBytes : Bytes := transferPubNat.map Nat.toUInt8
def transferProofMagic16Bytes : Bytes := transferProofMagic16.map Nat.toUInt8
def transferProofBodyBytes : Bytes :=
  List.ofFn fun i : Fin 64936 => (transferProofBody.toList[i.val]?.getD ' ').toNat.toUInt8
def transferProofPrefix : Bytes := transferProofMagic16Bytes ++ transferProofBodyBytes
def transferProofHints : Bytes := transferProofTail.map Nat.toUInt8
def transferProofBytes : Bytes := transferProofPrefix ++ transferProofHints

theorem transferPubBytes_length : transferPubBytes.length = 2037 := by
  rw [transferPubBytes, List.length_map]; rfl
theorem transferProofMagic16_length : transferProofMagic16Bytes.length = 16 := by
  rw [transferProofMagic16Bytes, List.length_map]; rfl
theorem transferProofBody_length : transferProofBodyBytes.length = 64936 := by
  rw [transferProofBodyBytes, List.length_ofFn]
theorem transferProofPrefix_length : transferProofPrefix.length = 64952 := by
  rw [transferProofPrefix, List.length_append, transferProofMagic16_length, transferProofBody_length]
theorem transferProofHints_length : transferProofHints.length = 420 := by
  rw [transferProofHints, List.length_map]; rfl
theorem transferProofBytes_length : transferProofBytes.length = 65372 := by
  rw [transferProofBytes, List.length_append, transferProofPrefix_length, transferProofHints_length]

private def u8OfByte (b : UInt8) : U8 :=
  U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)

private theorem byte_u8OfByte (b : UInt8) : byte (u8OfByte b) = b := by
  apply UInt8.toNat_inj.mp
  rw [byte_val]; simp [u8OfByte]

private theorem map_byte_u8OfByte (xs : Bytes) : (xs.map u8OfByte).map byte = xs := by
  rw [List.map_map]
  have eq : byte ∘ u8OfByte = id := funext byte_u8OfByte
  rw [eq, List.map_id]

def transferProof : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (transferProofBytes.map u8OfByte)
    (by rw [List.length_map, transferProofBytes_length]; rfl))

theorem transferProof_bytes : bytes transferProof.val = transferProofBytes := by
  unfold bytes transferProof
  rw [Array.val_to_slice, Array.from_val]
  exact map_byte_u8OfByte transferProofBytes

theorem transferProof_take16 :
    (bytes transferProof.val).take 16 = Pin3Wire.pin3MagicBytes ++ [2] ++ List.replicate 7 0 := by
  rw [transferProof_bytes, transferProofBytes, transferProofPrefix, List.append_assoc,
    List.take_append_of_le_length (by rw [transferProofMagic16_length]),
    List.take_of_length_le (by rw [transferProofMagic16_length])]
  unfold transferProofMagic16Bytes transferProofMagic16 Pin3Wire.pin3MagicBytes
  decide

theorem transferProof_magic_pin5 :
    (bytes transferProof.val).take 8 = Pin3Wire.pin3MagicBytes := by
  have h := congrArg (List.take 8) transferProof_take16
  rw [List.take_take] at h
  simpa [Pin3Wire.pin3MagicBytes_length, List.append_assoc] using h

theorem transferProof_byte6_eq_70 : (bytes transferProof.val)[6]? = some (70 : UInt8) := by
  have h := congrArg (fun l : Bytes => l[6]?) transferProof_magic_pin5
  rw [List.getElem?_take_of_lt (by decide)] at h
  exact h.trans (by unfold Pin3Wire.pin3MagicBytes; decide)

def transferSlices : CanonicalPublicSlices where
  pay_bytes := Array.to_slice (Array.from (n := 316#usize)
    (((transferPubNat.drop 8).take 316).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  live_tree_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((transferPubNat.drop 341).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  afterstate_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((transferPubNat.drop 1189).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))

theorem transferSlices_sizes : SliceSizes transferSlices := by
  have hlen : transferPubNat.length = 2037 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [transferSlices, hlen]

/-! ### 2. Concrete transfer public statement (`transferPub`, `transferPay`, `transferEnv`) -/

private def natAnchorRoot : List ℕ :=
  {fmt_list(p['anchor'])}

private def natNullifier : List ℕ :=
  {fmt_list(p['nullifier'])}

private def natRecipient : List ℕ :=
  {fmt_list(p['recipient'])}

private def natChange : List ℕ :=
  {fmt_list(p['change'])}

private def natCurrRoot : List ℕ :=
  {fmt_list(p['current'])}

private def natNextRoot : List ℕ :=
  {fmt_list(p['next_root'])}

private def natFront0 : List ℕ :=
  {fmt_list(p['frontier'][0])}

private def natAfter1 : List ℕ :=
  {fmt_list(p['after'][1])}

private def natPoolAddr : List ℕ :=
  {fmt_u8_list(pool_b)}

private def natDomainAddr : List ℕ :=
  {fmt_u8_list(dom_b)}

private def natPayoutAddr : List ℕ :=
  {fmt_u8_list(pay_b)}

private def natDeliveryAddr : List ℕ :=
  {fmt_u8_list(del_b)}

private def m31OfNat (n : ℕ) : aspis_core.field.M31 :=
  U32.ofNat (n % 2147483648) (by
    have := Nat.mod_lt n (by decide : 0 < 2147483648)
    change n % 2147483648 ≤ 4294967295; omega)

private def m31Digest (xs : List ℕ) (hlen : xs.length = 10) : Array aspis_core.field.M31 10#usize :=
  Array.from (n := 10#usize) (xs.map m31OfNat) (by rw [List.length_map, hlen]; rfl)

private def emptyRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]?.getD (Array.repeat 10#usize 0#u32)

private def frontRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 0 then m31Digest natFront0 rfl else emptyRowM31 j

private def afterRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 1 then m31Digest natAfter1 rfl else emptyRowM31 j
""")
    emit_common_helpers(w)
    w(f"""def transferPub : PairForestTerminalStatement24 where
  payment := .PrivateTransfer {{
    pool := u8ArrOfNats natPoolAddr rfl
    deployment_domain := u8ArrOfNats natDomainAddr rfl
    anchor_sequence := 0#u64
    anchor_root := m31Digest natAnchorRoot rfl
    nullifier := m31Digest natNullifier rfl
    asset_id := {p['asset']}#u32
    recipient_commitment := m31Digest natRecipient rfl
    change_commitment := m31Digest natChange rfl
    fee_amount := {p['fee']}#u32
    fee_payout_token_account := u8ArrOfNats natPayoutAddr rfl
    delivery_digest := u8ArrOfNats natDeliveryAddr rfl
    expiry_slot := 0#u32
  }}
  transition := {{
    live_snapshot := {{
      pool := u8ArrOfNats natPoolAddr rfl
      deployment_domain := u8ArrOfNats natDomainAddr rfl
      sequence := 1#u64
      next_pair_index := 1#u64
      current_root := m31Digest natCurrRoot rfl
      frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }}
    candidate_afterstate := {{
      next_pair_index := 2#u64
      next_root := m31Digest natNextRoot rfl
      next_frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }}
    output_lane := {out_lane}#u8
    checkpoint_sequence := 0#u64
  }}

private def frontNats (j : ℕ) : List ℕ :=
  if j = 0 then natFront0 else Payment.emptyRoots[j]?.getD []

private def afterNats (j : ℕ) : List ℕ :=
  if j = 1 then natAfter1 else Payment.emptyRoots[j]?.getD []

def transferPay : Payment.Public where
  transfer := true
  asset := ({p['asset']} : M)
  fee := ({p['fee']} : M)
  amount := (0 : M)
  anchor := digestOfNats natAnchorRoot
  nullifier := digestOfNats natNullifier
  recipient := digestOfNats natRecipient
  change := digestOfNats natChange
  nextRoot := digestOfNats natNextRoot
  appendIndex := 1
  frontier := fun j => digestOfNats (frontNats j)
  after := fun j => digestOfNats (afterNats j)
  pool := addrOfNats natPoolAddr
  domain := addrOfNats natDomainAddr
  payout := addrOfNats natPayoutAddr
  destination := fun _ => 0
  livePool := addrOfNats natPoolAddr
  liveDomain := addrOfNats natDomainAddr
  sequenceNumber := 1
  next := 2
  current := digestOfNats natCurrRoot

def transferEnv : Envelope where
  anchorSequence := ⟨0, by decide⟩
  delivery := addrOfNats natDeliveryAddr

/-! ### 3. Discharging `Payment.validate`, `StatementValid`, `StatementMatch`, and `CommonCaller` -/

private theorem carry_transfer : Payment.carry transferPay.toStatement = 1 := rfl

theorem transfer_payment_validate : Payment.validate transferPay = some transferPay.toStatement := by
  have hasset : ({p['asset']} : M).val < 2 ^ 31 - 1 := by
    change (({p['asset']} : ℕ) : M).val < 2 ^ 31 - 1
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee : ({p['fee']} : M).val < 2 ^ 30 := by
    change (({p['fee']} : ℕ) : M).val < 2 ^ 30
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee_pos : ({p['fee']} : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show ({p['fee']} : M).val = {p['fee']} from ZMod.val_natCast_of_lt (by unfold p; decide)] at hv
    simp at hv
  have hpay : Payment.paymentValid transferPay := by
    refine ⟨addrOfNats_ne_zero natPoolAddr ⟨{pool_nz}, by decide⟩ (by unfold natPoolAddr; decide),
      addrOfNats_ne_zero natDomainAddr ⟨{dom_nz}, by decide⟩ (by unfold natDomainAddr; decide),
      hfee, ?_, fun h => by simp [transferPay] at h⟩
    exact ⟨fun h => absurd h hfee_pos, fun h => absurd h (addrOfNats_ne_zero natPayoutAddr ⟨{pay_nz}, by decide⟩ (by unfold natPayoutAddr; decide))⟩
  have htr : Payment.transitionValid transferPay := by
    refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hne1 : j ≠ 1 := hne
    by_cases h0 : j = 0
    · subst h0
      simp only [transferPay, carry_transfer, show 0 < 1 by decide, true_or, ↓reduceIte, afterNats]
      rfl
    · have hbit : (1 : ℕ).testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge2 : 2 ≤ j := by omega
        have hlt : 1 < 2 ^ j := calc 1 < 4 := by decide
          _ = 2 ^ 2 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge2
        simp [Nat.div_eq_of_lt hlt]
      simp only [transferPay, carry_transfer, hbit, or_true, ↓reduceIte, afterNats, hne1]
      rfl
  have hc0 : Payment.canonicalTree transferPay.appendIndex transferPay.current transferPay.frontier := by
    refine ⟨by decide, fun h => by simp [transferPay] at h, ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := by intro h; subst h; simp [transferPay] at hbit
    simp only [transferPay, frontNats, hj0, ↓reduceIte]
    rfl
  have hc1 : Payment.canonicalTree transferPay.next transferPay.nextRoot transferPay.after := by
    refine ⟨by decide, fun h => by simp [transferPay] at h, ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := by
      intro h; subst h
      change Nat.testBit 2 1 = false at hbit
      exact absurd hbit (by decide)
    simp only [transferPay, afterNats, hj1, ↓reduceIte]
    rfl
  exact (Payment.validated transferPay transferPay.toStatement).mpr ⟨⟨hpay, htr, hc0, hc1⟩, rfl⟩

theorem transfer_statementValid : StatementValid transferPub := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  refine ⟨?_, u8ArrOfNats natPoolAddr rfl, u8ArrOfNats natDomainAddr rfl, rfl, rfl, ?_⟩
  · -- PaymentPublic24.validate (V2-PIN-5 Option B3: no cm[9] != 0 check)
    unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate transferPub
    dsimp only
    rw [partialEqArray_u8_ne_zero _ {pool_nz} (by decide) (by unfold u8ArrOfNats natPoolAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_u8_ne_zero _ {dom_nz} (by decide) (by unfold u8ArrOfNats natDomainAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hasset : ¬({p['asset']}#u32 ≥ aspis_core.field.P) := by unfold aspis_core.field.P; decide
    have hvl : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    have hfee_lt : ¬({p['fee']}#u32 ≥ 1073741824#u32) := by decide
    simp only [hasset, ↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natAnchorRoot rfl hanch), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natNullifier rfl hnull), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natRecipient rfl hrec), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natChange rfl hchg), bind_ok]
    simp only [↓reduceIte, hvl, bind_ok, hfee_lt]
    rw [partialEqArray_u8_ne_zero _ {pay_nz} (by decide) (by unfold u8ArrOfNats natPayoutAddr; decide), bind_ok]
    simp only [show (({p['fee']}#u32 = 0#u32) != false) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 transferPub
    dsimp only
    have hu8_ne : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
      simp [core.cmp.impls.PartialEqU8.ne]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcap : aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
      unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      rfl
    have hseq : (1#u64 != 1#u64) = false := by decide
    have hltcap : ¬(1#u64 ≥ 1048576#u64) := by decide
    have hchk : U64.checked_add 1#u64 1#u64 = some 2#u64 := rfl
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some 2#u64) (some 2#u64) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, hcap, hltcap, hchk, Aeneas.Std.lift, hoptne,
      bind_ok, bounded_append_carry_1]
    let fArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    let aArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    have hm31_refl : ∀ x : aspis_core.field.M31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = Result.ok false := by
      intro x
      change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
      simp
    have hloop : ∀ (k : ℕ) (lvl : Usize), lvl.val + k = 20 →
        aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop fArr aArr 1#u64 1#usize lvl =
          Result.ok (.Ok ()) := by
      intro k; induction k with
      | zero =>
        intro lvl hlvl
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
        have hge : ¬(lvl < 20#usize) := by show ¬(lvl.val < 20); omega
        simp [hge]
      | succ k ih =>
        intro lvl hlvl
        have hstep_lvl : (Std.Usize.wrapping_add lvl 1#usize).val + k = 20 := by
          rw [Usize.wrapping_add_val_eq]
          have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
          change (lvl.val + 1) % UScalar.size .Usize + k = 20
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbody : aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
            fArr aArr 1#u64 1#usize lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := by show lvl.val < 20; omega
          simp only [hlt20, ↓reduceIte]
          by_cases h1 : lvl = 1#usize
          · subst h1; simp [Aeneas.Std.lift]
          · have hne1 : (lvl != 1#usize) = true := bne_iff_ne.mpr h1
            simp only [hne1, ↓reduceIte]
            have ha_get : aArr.val[lvl.val]? = some (afterRowM31 lvl.val) := by
              simp only [aArr, Array.from_val, List.getElem?_ofFn, show lvl.val < 20 by omega, ↓reduceDIte]
            have he_get := emptyRowM31_eq_getElem ⟨lvl.val, by omega⟩
            have ha_idx : Array.index_usize aArr lvl = Result.ok (afterRowM31 lvl.val) := by
              simp [Array.index_usize, ha_get]
            have he_idx : Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl =
                Result.ok (emptyRowM31 lvl.val) := by
              simp [Array.index_usize, he_get]
            by_cases h0 : lvl.val = 0
            · have hlt1 : lvl < 1#usize := by show lvl.val < 1; omega
              have ha0 : afterRowM31 lvl.val = emptyRowM31 lvl.val := by rw [h0]; rfl
              simp [hlt1, he_idx, ha_idx, ha0, partialEqArray_refl_ne _ hm31_refl, Aeneas.Std.lift]
            · have hnotlt1 : ¬(lvl < 1#usize) := by show ¬(lvl.val < 1); omega
              have hcast : UScalar.cast .U32 lvl = U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega) := by
                apply UScalar.eq_of_val_eq
                rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by show lvl.val < 2 ^ 32; omega)]; rfl
              simp only [hnotlt1, ↓reduceIte, Aeneas.Std.lift, hcast, bind_ok]
              have hge2 : 2 ≤ lvl.val := by
                have : lvl.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
                omega
              have hshr0 := shr1_ge2 ⟨lvl.val, by omega⟩ hge2
              have hae : afterRowM31 lvl.val = emptyRowM31 lvl.val := by
                unfold afterRowM31; rw [ite_eq_right (by omega)]
              simp [hshr0, he_idx, ha_idx, hae, partialEqArray_refl_ne _ hm31_refl]
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; rw [hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl

theorem transfer_statementMatch : StatementMatch transferPub transferPay.toStatement where
  payment_variant := by
    have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
    have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
    have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
    have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
    refine ⟨rfl, ?_, rfl, ?_, rfl,
      m31Digest_match natAnchorRoot rfl hanch,
      m31Digest_match natNullifier rfl hnull,
      m31Digest_match natRecipient rfl hrec,
      m31Digest_match natChange rfl hchg⟩
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
  append_index := rfl
  next_root := m31Digest_match natNextRoot rfl (by unfold natNextRoot p; decide)
  frontier := by
    intro j
    refine ⟨frontRowM31 j.val, ?_, ?_⟩
    · simp only [transferPub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (frontRowM31 j.val) (digestOfNats (frontNats j.val))
      unfold frontRowM31 frontNats
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte]; exact m31Digest_match natFront0 rfl (by unfold natFront0 p; decide)
      · simp only [h0, ↓reduceIte]; exact emptyRowM31_match j
  after := by
    intro j
    refine ⟨afterRowM31 j.val, ?_, ?_⟩
    · simp only [transferPub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (afterRowM31 j.val) (digestOfNats (afterNats j.val))
      unfold afterRowM31 afterNats
      by_cases h1 : j.val = 1
      · simp only [h1, ↓reduceIte]; exact m31Digest_match natAfter1 rfl (by unfold natAfter1 p; decide)
      · simp only [h1, ↓reduceIte]; exact emptyRowM31_match j

private def transferPayBytesComputed : Bytes :=
  "ASP24PT1".toUTF8.data.toList ++
  natPoolAddr.map Nat.toUInt8 ++
  natDomainAddr.map Nat.toUInt8 ++
  u64 0 ++ le32 {p['asset']} ++
  encodeList10 natAnchorRoot ++
  encodeList10 natNullifier ++
  encodeList10 natRecipient ++
  encodeList10 natChange ++
  le32 {p['fee']} ++
  natPayoutAddr.map Nat.toUInt8 ++
  natDeliveryAddr.map Nat.toUInt8 ++
  le32 0

theorem transfer_publicBytes_eq : publicBytes transferPay transferEnv = transferPubBytes := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  have hcurr : ∀ i : Fin 10, natCurrRoot[i.val]?.getD 0 < p := by unfold natCurrRoot p; decide
  have hnext : ∀ i : Fin 10, natNextRoot[i.val]?.getD 0 < p := by unfold natNextRoot p; decide
  have hempty_lt : ∀ j : Fin 20, ∀ k : Fin 10, (Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0 < p := by
    unfold Payment.emptyRoots p; decide
  have hf0_lt : ∀ k : Fin 10, natFront0[k.val]?.getD 0 < p := by unfold natFront0 p; decide
  have ha1_lt : ∀ k : Fin 10, natAfter1[k.val]?.getD 0 < p := by unfold natAfter1 p; decide
  have hf : ∀ j : Fin 20, ∀ k : Fin 10, (frontNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold frontNats
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact hf0_lt k
    · simp only [h0, ↓reduceIte]; exact hempty_lt j k
  have ha : ∀ j : Fin 20, ∀ k : Fin 10, (afterNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold afterNats
    by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]; exact ha1_lt k
    · simp only [h1, ↓reduceIte]; exact hempty_lt j k
  have hasset_v : ({p['asset']} : M).val = {p['asset']} := by
    change (({p['asset']} : ℕ) : M).val = {p['asset']}; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hfee_v : ({p['fee']} : M).val = {p['fee']} := by
    change (({p['fee']} : ℕ) : M).val = {p['fee']}; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hnul0 : (digestOfNats natNullifier 0).val = {p['nullifier'][0]} := by
    unfold digestOfNats
    change (({p['nullifier'][0]} : ℕ) : M).val = {p['nullifier'][0]}
    exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h_hdr : "ASF24V01".toUTF8.data.toList = transferPubBytes.take 8 := by
    unfold transferPubBytes; decide
  have h_pay : transferPayBytesComputed = (transferPubBytes.drop 8).take 316 := by
    unfold transferPayBytesComputed transferPubBytes encodeList10
      natPoolAddr natDomainAddr natPayoutAddr natDeliveryAddr
      natAnchorRoot natNullifier natRecipient natChange le32 u64
    decide
  have h_lane : ([({p['nullifier'][0]} : ℕ).toUInt8 &&& 7] ++ u64 0 ++ u64 1) =
      (transferPubBytes.drop 324).take 17 := by
    unfold transferPubBytes u64 le32; decide
  have h_live_head : u64 1 ++ encodeList10 natCurrRoot = (transferPubBytes.drop 341).take 48 := by
    unfold transferPubBytes encodeList10 natCurrRoot u64 le32; decide
  have hf_eq : ∀ j : Fin 20,
      encodeList10 (frontNats j.val) = (((transferPubBytes.drop 389).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold transferPubBytes encodeList10 frontNats natFront0 Payment.emptyRoots le32; decide)
  have h_live : u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats =
      (transferPubBytes.drop 341).take 848 := by
    have hsp : (transferPubBytes.drop 341).take 848 =
        (transferPubBytes.drop 341).take 48 ++ (transferPubBytes.drop 389).take 800 := by
      have := (List.take_append_drop 48 ((transferPubBytes.drop 341).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 341 + 48 = 389 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_live_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((transferPubBytes.drop 389).take 800) (by simp [transferPubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext hf_eq)))
  have h_after_head : u64 2 ++ encodeList10 natNextRoot = (transferPubBytes.drop 1189).take 48 := by
    unfold transferPubBytes encodeList10 natNextRoot u64 le32; decide
  have ha_eq : ∀ j : Fin 20,
      encodeList10 (afterNats j.val) = (((transferPubBytes.drop 1237).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold transferPubBytes encodeList10 afterNats natAfter1 Payment.emptyRoots le32; decide)
  have h_after : u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats =
      (transferPubBytes.drop 1189).take 848 := by
    have hsp : (transferPubBytes.drop 1189).take 848 =
        (transferPubBytes.drop 1189).take 48 ++ (transferPubBytes.drop 1237).take 800 := by
      have := (List.take_append_drop 48 ((transferPubBytes.drop 1189).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 1189 + 48 = 1237 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_after_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((transferPubBytes.drop 1237).take 800) (by simp [transferPubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext ha_eq)))
  unfold publicBytes Run.payment Run.state transferPay transferEnv
  simp only [↓reduceIte,
    addr_addrOfNats natPoolAddr rfl, addr_addrOfNats natDomainAddr rfl,
    addr_addrOfNats natPayoutAddr rfl, addr_addrOfNats natDeliveryAddr rfl,
    hasset_v, hfee_v, hnul0,
    encodeWords_digestOfNats natAnchorRoot hanch,
    encodeWords_digestOfNats natNullifier hnull,
    encodeWords_digestOfNats natRecipient hrec,
    encodeWords_digestOfNats natChange hchg,
    encodeWords_digestOfNats natCurrRoot hcurr,
    encodeWords_digestOfNats natNextRoot hnext,
    encodeWords_frontierNats frontNats hf,
    encodeWords_frontierNats afterNats ha]
  change "ASF24V01".toUTF8.data.toList ++ transferPayBytesComputed ++
    ([({p['nullifier'][0]} : ℕ).toUInt8 &&& 7] ++ u64 0 ++ u64 1) ++
    (u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats) ++
    (u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats) = transferPubBytes
  rw [h_hdr, h_pay, h_lane, h_live, h_after, ← list_split5 transferPubBytes transferPubBytes_length]

theorem transfer_publicMatch_slices :
    PublicMatch transferPub (some transferSlices) (publicBytes transferPay transferEnv) := by
  refine ⟨transferSlices_sizes, ?_⟩
  rw [transfer_publicBytes_eq]
  have hp : bytes transferSlices.pay_bytes.val = (transferPubBytes.drop 8).take 316 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hl : bytes transferSlices.live_tree_bytes.val = (transferPubBytes.drop 341).take 848 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have ha : bytes transferSlices.afterstate_bytes.val = (transferPubBytes.drop 1189).take 848 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hid : bytes identifier.val = transferPubBytes.take 8 := by
    unfold bytes identifier byte transferPubBytes; decide
  have hlane : bytes (laneBytes transferPub) = (transferPubBytes.drop 324).take 17 := by
    have h1 : laneBytes transferPub =
        [{out_lane}#u8] ++ (core.num.U64.to_le_bytes 0#u64).val ++ (core.num.U64.to_le_bytes 1#u64).val := rfl
    rw [h1]
    have hb0 : bytes (core.num.U64.to_le_bytes 0#u64).val = [0, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 0#u64 (by decide)
    have hb1 : bytes (core.num.U64.to_le_bytes 1#u64).val = [1, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 1#u64 (by decide)
    unfold bytes
    simp only [List.map_append]
    change bytes [{out_lane}#u8] ++ bytes (core.num.U64.to_le_bytes 0#u64).val ++
      bytes (core.num.U64.to_le_bytes 1#u64).val = _
    rw [hb0, hb1]
    unfold bytes byte transferPubBytes; decide
  unfold supplied
  rw [hid, hp, hlane, hl, ha, ← list_split5 transferPubBytes transferPubBytes_length]

theorem transfer_inputBytesMatch_slices :
    InputBytesMatch transferPub (some transferSlices) (publicBytes transferPay transferEnv) :=
  (inputBytesMatch_iff_publicMatch_of_valid transfer_statementValid (some transferSlices) _).mpr
    transfer_publicMatch_slices

theorem transfer_commonCaller :
    CommonCaller transferPub (some transferSlices) transferPay transferEnv :=
  ⟨transfer_inputBytesMatch_slices, transfer_statementValid, transfer_statementMatch⟩

/-! ### 4. Unique scan order on the pinned V2-PIN-5 transfer (`{pr_sha[:8]}`, `1,254` queries) -/

def transferResidues : List (Fin (2 ^ 21)) :=
  {fmt_list(residues, per_line=7)}

def transferResidue (j : Fin 21) : Fin (2 ^ 21) :=
  transferResidues[j.val]'(by rw [transferResidues]; exact j.isLt)

def transferOrd (j : Fin 21) : Line₁ :=
  Exchange.line.symm (transferResidue j)

theorem transfer_order_not_sorted :
    (Exchange.line (transferOrd {u0})).val > (Exchange.line (transferOrd {u1})).val := by
  simp [transferOrd, transferResidue, transferResidues]

private theorem transfer_hint_first (j : Fin 21) :
    hint transferProofBytes j 0 = Payload.word transferProofHints (20 * j.val) := by
  unfold hint Payload.word transferProofBytes
  have hget (k : ℕ) : (transferProofPrefix ++ transferProofHints)[64952 + 20 * j.val + k]? =
      transferProofHints[20 * j.val + k]? := by
    rw [List.getElem?_append_right (by rw [transferProofPrefix_length]; omega),
      transferProofPrefix_length, show 64952 + 20 * j.val + k - 64952 = 20 * j.val + k by omega]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
  have h0 := hget 0; simp only [Nat.add_zero] at h0
  rw [h0, hget 1, hget 2, hget 3]

def checkTransferRow (j : Fin 21) : Bool :=
  Payload.word transferProofHints (20 * j.val) * (fastPoint (transferResidue j).val).1 % pNat == 1

theorem check_transfer_rows (j : Fin 21) : checkTransferRow j = true := by
  fin_cases j <;> decide

theorem transfer_order_unique {{lines : Fin 21 → Line₁}}
    (geo : hints (bytes transferProof.val) lines) : lines = transferOrd := by
  rw [transferProof_bytes] at geo
  funext j
  apply line_of_inverse _ _ _ (geo j 0).2
  apply coord_inverse
  rw [transfer_hint_first, transferOrd, Equiv.apply_symm_apply]
  exact beq_iff_eq.mp (check_transfer_rows j)

/-! ### 5. Headline equivalence specialized to the pinned V2-PIN-5 transfer (`{pr_sha[:8]}`) -/

theorem transfer_verify_iff_model_recorded_pure {{Q : ℕ}}
    {{s : SolanaDigest}} {{z : Exchange.Trace}}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z))
      transferPub (some transferSlices) transferProof s = Result.ok (.Ok ()) ↔
    ModelAccepted transferPay transferEnv Q z transferProofBytes := by
  rw [← transferProof_bytes]
  exact verify_iff_model_recorded_pure alloc transfer_commonCaller hClean

#print axioms transferProof_magic_pin5
#print axioms transferProof_byte6_eq_70
#print axioms transfer_payment_validate
#print axioms transfer_statementValid
#print axioms transfer_statementMatch
#print axioms transfer_publicBytes_eq
#print axioms transfer_commonCaller
#print axioms transfer_order_unique
#print axioms transfer_verify_iff_model_recorded_pure

end V2.Refine.Iff.TransferFixture
end
""")
    return "\n".join(lines)


def main() -> None:
    tr, wd = rd.load_both()
    nv = generate_withdrawal(wd)
    tnv = generate_transfer(tr)
    (HERE / "NonVacuity.lean").write_text(nv)
    (HERE / "TransferNonVacuity.lean").write_text(tnv)
    print(f"Wrote NonVacuity.lean ({len(nv)} B) and TransferNonVacuity.lean ({len(tnv)} B)")


if __name__ == "__main__":
    main()
