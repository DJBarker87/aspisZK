#!/usr/bin/env python3
"""Generate docs/v2-128/refine/iff/Pin5TraceData.lean from the pinned V2-PIN-5
withdrawal fixture (b3replay/chain-fixtures/step3_withdrawal_C1_to_C2, 1,263 queries).

Uses 2-level <=16-arm bit-packed Nat dispatch tables so LCNF codegen stays
linear (< 5 s) and kernel verification compiles in < 10 s at < 5 GiB RSS.
"""
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[1]
sys.path.insert(0, str(V2 / 'b3replay'))
import replay_data as rd

_, wd = rd.load_both()
pub, claims, proof = wd['pub_bytes'], wd['claims_bytes'], wd['proof_bytes']
assert sha256(proof).hexdigest() == 'ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f'

ks = [q['key'] for q in wd['trans_qs']] + [q[0] for q in wd['merkle_qs']]
NQ = len(ks)
assert NQ == 1263
N_SIB0, N_SIB1, N_SIB2 = 330, 330, 290
SIB1_BASE = NQ + N_SIB0
SIB2_BASE = SIB1_BASE + N_SIB1
N_PARENTS = 1010
N_PC = 2 * N_PARENTS

ds = [int.from_bytes(sha256(k).digest(), 'little') for k in ks]
d2i = {d: i for i, d in enumerate(ds)}
assert len(d2i) == NQ

claims_nat = int.from_bytes(claims, 'little')
sib0 = [int.from_bytes(proof[32440+32*k:32440+32*(k+1)], 'little') for k in range(N_SIB0)]
sib1 = [int.from_bytes(proof[43544+32*k:43544+32*(k+1)], 'little') for k in range(N_SIB1)]
sib2 = [int.from_bytes(proof[54648+32*k:54648+32*(k+1)], 'little') for k in range(N_SIB2)]
sib0_map = {v: k for k, v in enumerate(sib0)}
sib1_map = {v: k for k, v in enumerate(sib1)}
sib2_map = {v: k for k, v in enumerate(sib2)}

leaf_map = {}
for slot in range(21):
    o = 12952 + 928 * slot
    l0 = b'\x10q' + proof[o:o+512] + proof[o+672:o+704]
    l1 = b'\x10\xf1' + proof[o+512:o+672] + proof[o+704:o+736]
    l2 = b'\x10r' + proof[o+736:o+896] + proof[o+896:o+928]
    leaf_map[l0] = (8, slot)
    leaf_map[l1] = (9, slot)
    leaf_map[l2] = (10, slot)

def resolve_ref(val):
    if val in d2i: return d2i[val]
    if val in sib0_map: return NQ + sib0_map[val]
    if val in sib1_map: return SIB1_BASE + sib1_map[val]
    if val in sib2_map: return SIB2_BASE + sib2_map[val]
    raise ValueError(f'Unresolved node ref: {hex(val)}')

def enc_spec(tag, a=0, b=0, c=0):
    assert 0 <= tag < 16 and 0 <= a < 4096 and 0 <= b < 4096 and 0 <= c < 256
    return tag + (a << 4) + (b << 16) + (c << 28)

spec_words = []
parent_entries = []
frames = {}
leaf_slot_idx = [[0]*21 for _ in range(3)]
for i, k in enumerate(ks):
    if i == 0:
        spec_words.append(enc_spec(0))
    elif i < 190:
        if k.startswith(b'UNPROVED:V2:F5G:PRIVATE-SALTED:P3\x02'):
            st = d2i[int.from_bytes(k[34:66], 'little')]
            spec_words.append(enc_spec(7, st))
        elif len(k) == 33 and k[32] == 1:
            st = d2i[int.from_bytes(k[:32], 'little')]
            spec_words.append(enc_spec(2, st))
        elif len(k) == 34 and k[32] == 1:
            st = d2i[int.from_bytes(k[:32], 'little')]
            spec_words.append(enc_spec(3, st, k[33]))
        elif len(k) == 35 and k[32] == 1:
            st = d2i[int.from_bytes(k[:32], 'little')]
            spec_words.append(enc_spec(4, st, k[33], k[34]))
        elif len(k) == 33 and k[32] == 2:
            st = d2i[int.from_bytes(k[:32], 'little')]
            spec_words.append(enc_spec(5, st))
        elif len(k) == 36 and k[32:] == b'\x02\x00\x00\x00':
            st = d2i[int.from_bytes(k[:32], 'little')]
            spec_words.append(enc_spec(6, st))
        else:
            st = d2i[int.from_bytes(k[:32], 'little')]
            assert k[32] == 0 and k[33] >= 160
            r = k[33] - 160
            frames[i] = r
            spec_words.append(enc_spec(1, st, r))
    else:
        if k in leaf_map:
            tag, slot = leaf_map[k]
            spec_words.append(enc_spec(tag, slot))
            leaf_slot_idx[tag - 8][slot] = i
        elif len(k) == 66 and k[:2] == b'R\x02':
            Lv = int.from_bytes(k[2:34], 'little')
            Rv = int.from_bytes(k[34:66], 'little')
            spec_words.append(enc_spec(11, resolve_ref(Lv), resolve_ref(Rv)))
            parent_entries.append((i, Lv, Rv))
        else:
            raise ValueError(f'Unknown key at {i}, len {len(k)}')

assert len(spec_words) == NQ and len(parent_entries) == N_PARENTS and len(set(spec_words[:190])) == 190

dig_unrank = sorted(range(NQ), key=lambda i: ds[i])
dig_rank = [0] * NQ
for r, i in enumerate(dig_unrank): dig_rank[i] = r

pchild_vals = []
for (_, Lv, Rv) in parent_entries:
    pchild_vals.append(Lv); pchild_vals.append(Rv)
assert len(set(pchild_vals)) == N_PC
pc_unrank = sorted(range(N_PC), key=lambda i: pchild_vals[i])
pc_rank = [0] * N_PC
for r, i in enumerate(pc_unrank): pc_rank[i] = r

parent_ord = [N_PARENTS] * NQ
for ord_idx, (t_idx, _, _) in enumerate(parent_entries): parent_ord[t_idx] = ord_idx

tx_unrank = sorted(range(190), key=lambda i: spec_words[i])
tx_rank = [0] * 190
for r, i in enumerate(tx_unrank): tx_rank[i] = r

def locate(d_val, n=0):
    i = d2i[d_val]
    k = ks[i]
    if k[32:] == b'\x02':
        return locate(int.from_bytes(k[:32], 'little'), n+1)
    r = frames[i]
    if r <= 3:
        cur = i
        for step in range(r, 0, -1):
            adv = d2i[int.from_bytes(ks[cur][:32], 'little')]
            cur = d2i[int.from_bytes(ks[adv][:32], 'little')]
        return (0, r, n)
    elif 6 <= r <= 14:
        cur = i
        for step in range(r, 5, -1):
            adv = d2i[int.from_bytes(ks[cur][:32], 'little')]
            cur = d2i[int.from_bytes(ks[adv][:32], 'little')]
        return (cur, r, n)
    return (i, r, n)

def stage_id(r):
    if r <= 3: return 0
    if r == 4: return 1
    if 5 <= r <= 14: return 2
    if r == 15: return 3
    if r == 16: return 4
    if 17 <= r <= 26: return 5
    if r == 27: return 6
    if r == 30: return 7
    if r == 31: return 8
    if r == 32: return 9
    if r == 33: return 10
    if r == 34: return 11
    if r == 35: return 12
    if r == 49: return 13
    return 14

def pos_co(r, suf, n):
    if suf == b'\x01':
        if r == 34: return (0, n)
        if r <= 3: return (r, 0)
        if 5 <= r <= 14: return (r-5, 0)
        if 17 <= r <= 26: return (r-17, 0)
        if 50 <= r <= 55: return (r-50, 0)
        return (0, 0)
    if len(suf) == 2 and suf[0] == 1: return (suf[1], 0)
    if len(suf) == 3 and suf[0] == 1:
        if r == 27: return (suf[1], suf[2])
        if r == 30: return (2*(suf[1]-1)+suf[2], 0)
    raise ValueError((r, suf, n))

sq_indices, sq_codes = [], []
for i in range(190):
    k = ks[i]
    if 33 <= len(k) <= 35 and k[32] == 1:
        j, r, n = locate(int.from_bytes(k[:32], 'little'))
        col, off = pos_co(r, k[32:], n)
        sq_indices.append(i)
        sq_codes.append(((j * 16 + stage_id(r)) * 64 + col) * 16 + off)
assert len(sq_indices) == 104 and len(set(sq_codes)) == 104
sq_order = sorted(range(104), key=lambda m: sq_codes[m])
sq_unrank_idx = [sq_indices[m] for m in sq_order]
sq_rank_of = [104] * 190
for r, idx in enumerate(sq_unrank_idx): sq_rank_of[idx] = r

def emit_packed_table_2lvl(name, vals, bits, per_chunk, fanout=16):
    """2-level dispatch with at most `fanout` match arms per function (linear LCNF!)."""
    mask = (1 << bits) - 1
    chunks = []
    for c in range(0, len(vals), per_chunk):
        acc = 0
        for j, v in enumerate(vals[c:c+per_chunk]):
            assert 0 <= v <= mask
            acc |= (v << (bits * j))
        chunks.append(acc)
    out = []
    if len(chunks) <= fanout:
        out.append(f'private def {name}Chunk (c : ℕ) : ℕ :=')
        out.append('  match c with')
        for idx, ch in enumerate(chunks):
            out.append(f'  | {idx} => {hex(ch)}')
        out.append('  | _ => 0')
    else:
        ngroups = (len(chunks) + fanout - 1) // fanout
        for g in range(ngroups):
            sub = chunks[g*fanout:(g+1)*fanout]
            out.append(f'private def {name}G{g} (c : ℕ) : ℕ :=')
            out.append('  match c with')
            for idx, ch in enumerate(sub):
                out.append(f'  | {idx} => {hex(ch)}')
            out.append('  | _ => 0')
        out.append(f'private def {name}Chunk (c : ℕ) : ℕ :=')
        out.append(f'  match c / {fanout} with')
        for g in range(ngroups):
            out.append(f'  | {g} => {name}G{g} (c % {fanout})')
        out.append('  | _ => 0')
    out.append(f'def {name} (i : ℕ) : ℕ := ({name}Chunk (i / {per_chunk}) >>> ({bits} * (i % {per_chunk}))) % {1 << bits}')
    return '\n'.join(out)

def emit_dispatch(thm_name, pred, n, nchunks, prefix):
    cases = ' '.join(f'| {c} => exact hrun {prefix}_c{c}' for c in range(nchunks))
    return f"""theorem {thm_name} (i : ℕ) (hi : i < {n}) : {pred} i = true := by
  have hc : ∀ b < {nchunks}, ∀ j < 128, 128 * b + j < {n} → {pred} (128 * b + j) = true := by
    intro b hb j hj hlt
    have hrun : ∀ h : (List.range 128).all (fun k => let idx := 128 * b + k; if idx < {n} then {pred} idx else true) = true,
        {pred} (128 * b + j) = true := fun h => by
      have h1 := all_lt_128 _ h j hj; dsimp only at h1; rwa [ite_eq_left hlt] at h1
    match b with
    {cases}
    | _ + {nchunks} => omega
  exact check_chunks (N := {n}) {pred} hc i hi"""

# ---------------- Part 1: Pin5TraceData.lean ----------------
dlines = []
dlines.append(f"""import iff.NonVacuity

/-!
# Bit-Packed Tables and Decidable Certificates for Pinned `V2-PIN-5` Trace (`iff.Pin5TraceData`)

Contains the bit-packed `Nat` tables for the `{NQ}`-query SHA-256 oracle log
(`step3_withdrawal_C1_to_C2`) and all chunked `decide` certificates (sorted rank/unrank
injectivity for `{NQ}` digests and `{N_PC}` parent children, `190` transcript
specs, `104` squeeze routes, and `63` leaf slots). Kept separate from
`iff.Pin5Trace` so proof edits recompile in a few seconds.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.Accepting

open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Refine.Fwd8

def frozenClaimsNat : ℕ := {hex(claims_nat)}
def frozenClaimsBytes : Bytes := encoded 80 (wordAt frozenClaimsNat)
theorem frozenClaimsBytes_length : frozenClaimsBytes.length = 80 := encoded_length 80 _
theorem frozenClaimsBytes_wordsOK : wordsOK frozenClaimsBytes 80 := encoded_wordsOK (by decide) _
""")

dlines.append(emit_packed_table_2lvl('frozenDigestNat', ds, 256, 8, 16))
dlines.append(emit_packed_table_2lvl('frozenSpecWord', spec_words, 36, 32, 16))
dlines.append(emit_packed_table_2lvl('digRank', dig_rank, 12, 64, 16))
dlines.append(emit_packed_table_2lvl('digUnrank', dig_unrank, 12, 64, 16))
dlines.append(emit_packed_table_2lvl('parentIdx', [p[0] for p in parent_entries], 12, 64, 16))
dlines.append(emit_packed_table_2lvl('parentOrd', parent_ord, 12, 64, 16))
dlines.append(emit_packed_table_2lvl('pcRank', pc_rank, 12, 64, 16))
dlines.append(emit_packed_table_2lvl('pcUnrank', pc_unrank, 12, 64, 16))
dlines.append(emit_packed_table_2lvl('txRank', tx_rank, 8, 64, 16))
dlines.append(emit_packed_table_2lvl('txUnrank', tx_unrank, 8, 64, 16))
dlines.append(emit_packed_table_2lvl('sqRank', sq_rank_of, 8, 64, 16))
dlines.append(emit_packed_table_2lvl('sqUnrank', sq_unrank_idx, 8, 64, 16))
dlines.append(emit_packed_table_2lvl('leaf0Idx', leaf_slot_idx[0], 12, 32, 16))
dlines.append(emit_packed_table_2lvl('leaf1Idx', leaf_slot_idx[1], 12, 32, 16))
dlines.append(emit_packed_table_2lvl('leaf2Idx', leaf_slot_idx[2], 12, 32, 16))

dlines.append(f"""
def frozenDigest (i : ℕ) : Digest := mkDigest (frozenDigestNat i)
def specTag (i : ℕ) : ℕ := frozenSpecWord i % 16
def specA (i : ℕ) : ℕ := (frozenSpecWord i >>> 4) % 4096
def specB (i : ℕ) : ℕ := (frozenSpecWord i >>> 16) % 4096
def specC (i : ℕ) : ℕ := (frozenSpecWord i >>> 28) % 256

def nodeRefNat (ref : ℕ) : ℕ :=
  if ref < {NQ} then frozenDigestNat ref
  else if ref < {SIB1_BASE} then sibAt0 (ref - {NQ})
  else if ref < {SIB2_BASE} then sibAt1 (ref - {SIB1_BASE})
  else sibAt2 (ref - {SIB2_BASE})

def nodeRefDigest (ref : ℕ) : Digest := mkDigest (nodeRefNat ref)

def parentChildNat (c : ℕ) : ℕ :=
  let idx := parentIdx (c / 2)
  if c % 2 = 0 then nodeRefNat (specA idx) else nodeRefNat (specB idx)

def digOkAt (i : ℕ) : Bool :=
  let r := digRank i
  decide (r < {NQ} ∧ digUnrank r = i ∧ frozenDigestNat i < 2 ^ 256)

def digMonoAt (r : ℕ) : Bool :=
  if r + 1 < {NQ} then decide (frozenDigestNat (digUnrank r) < frozenDigestNat (digUnrank (r + 1)))
  else true

def pcOkAt (c : ℕ) : Bool :=
  let r := pcRank c
  decide (r < {N_PC} ∧ pcUnrank r = c ∧ parentChildNat c < 2 ^ 256)

def pcMonoAt (r : ℕ) : Bool :=
  if r + 1 < {N_PC} then decide (parentChildNat (pcUnrank r) < parentChildNat (pcUnrank (r + 1)))
  else true

def specOkAt (i : ℕ) : Bool :=
  let t := specTag i; let a := specA i; let b := specB i; let c := specC i
  match t with
  | 0 => decide (i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0)
  | 1 => decide (0 < i ∧ i < 190 ∧ a < i ∧ (shape b).isSome ∧ b < 56 ∧ c = 0)
  | 2 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b = 0 ∧ c = 0)
  | 3 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b < 256 ∧ c = 0)
  | 4 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b < 256 ∧ c < 256)
  | 5 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b = 0 ∧ c = 0)
  | 6 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b = 0 ∧ c = 0)
  | 7 => decide (0 < i ∧ i < 190 ∧ a < i ∧ b = 0 ∧ c = 0)
  | 8 => decide (190 ≤ i ∧ a < 21 ∧ leaf0Idx a = i)
  | 9 => decide (190 ≤ i ∧ a < 21 ∧ leaf1Idx a = i)
  | 10 => decide (190 ≤ i ∧ a < 21 ∧ leaf2Idx a = i)
  | 11 => decide (190 ≤ i ∧ parentOrd i < {N_PARENTS} ∧ parentIdx (parentOrd i) = i)
  | _ => false""")

dlines.append("""
def backSpec (start : ℕ) : ℕ → ℕ → Option ℕ
  | 0, idx =>
    if specTag idx = 1 ∧ specB idx = start then
      if start = 0 then (if specTag (specA idx) = 0 then some (specA idx) else none) else some idx
    else none
  | n + 1, idx =>
    if specTag idx = 1 ∧ specB idx = start + n + 1 ∧ specTag (specA idx) = 5 then
      backSpec start n (specA (specA idx))
    else none

def locateSpec (idx n : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => none
  | fuel + 1 =>
    if specTag idx = 5 then locateSpec (specA idx) (n + 1) fuel
    else if specTag idx = 1 then
      let r := specB idx
      if n ≠ 0 ∧ r ≠ 34 then none
      else if r ≤ 3 then (backSpec 0 r idx).map fun j => (j, r, n)
      else if 6 ≤ r ∧ r ≤ 14 then (backSpec 5 (r - 5) idx).map fun j => (j, r, n)
      else some (idx, r, n)
    else none

def sqSuffix (i : ℕ) : Bytes :=
  match specTag i with
  | 2 => [1]
  | 3 => [1, (specB i).toUInt8]
  | 4 => [1, (specB i).toUInt8, (specC i).toUInt8]
  | _ => []

def routeSpec (i : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if specTag i = 2 ∨ specTag i = 3 ∨ specTag i = 4 then do
    let (j, r, n) ← locateSpec (specA i) 0 8
    let (col, off) ← position r (sqSuffix i) n
    some (j, (stageOf r).1.ctorIdx, col, off)
  else none

def routeCode (i : ℕ) : ℕ :=
  match routeSpec i with | some (j, s, c, o) => ((j * 16 + s) * 64 + c) * 16 + o | none => 0

def isLeafSpec (i : ℕ) : Bool :=
  let t := specTag i; decide (t = 8 ∨ t = 9 ∨ t = 10)

theorem check_chunks {N : ℕ} (P : ℕ → Bool)
    (hc : ∀ c < (N + 127) / 128, ∀ j < 128, 128 * c + j < N → P (128 * c + j) = true)
    (i : ℕ) (hi : i < N) : P i = true := by
  have h1 := hc (i / 128) (by omega) (i % 128) (Nat.mod_lt _ (by decide)) (by omega)
  rwa [Nat.div_add_mod] at h1

theorem all_lt_128 (f : ℕ → Bool) (h : (List.range 128).all f = true) :
    ∀ j < 128, f j = true := fun j hj => (List.all_eq_true.mp h) j (List.mem_range.mpr hj)

theorem strictMono_of_step {N : ℕ} (f : ℕ → ℕ)
    (hstep : ∀ r, r + 1 < N → f r < f (r + 1)) :
    ∀ a b, a < b → b < N → f a < f b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h; exact hstep a hb
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hstep b hb)
""")

nq_chunks = (NQ + 127) // 128
pc_chunks = (N_PC + 127) // 128
for c in range(nq_chunks):
    dlines.append(f"private theorem digOk_c{c} : (List.range 128).all (fun j => let i := {128*c} + j; if i < {NQ} then digOkAt i else true) = true := by decide")
for c in range(nq_chunks):
    dlines.append(f"private theorem digMono_c{c} : (List.range 128).all (fun j => let r := {128*c} + j; if r < {NQ} then digMonoAt r else true) = true := by decide")
for c in range(nq_chunks):
    dlines.append(f"private theorem specOk_c{c} : (List.range 128).all (fun j => let i := {128*c} + j; if i < {NQ} then specOkAt i else true) = true := by decide")
for c in range(pc_chunks):
    dlines.append(f"private theorem pcOk_c{c} : (List.range 128).all (fun j => let idx := {128*c} + j; if idx < {N_PC} then pcOkAt idx else true) = true := by decide")
for c in range(pc_chunks):
    dlines.append(f"private theorem pcMono_c{c} : (List.range 128).all (fun j => let r := {128*c} + j; if r < {N_PC} then pcMonoAt r else true) = true := by decide")

dlines.append(emit_dispatch('digOk_all', 'digOkAt', NQ, nq_chunks, 'digOk'))
dlines.append(emit_dispatch('digMono_all_bool', 'digMonoAt', NQ, nq_chunks, 'digMono'))
dlines.append(emit_dispatch('specOk_all', 'specOkAt', NQ, nq_chunks, 'specOk'))
dlines.append(emit_dispatch('pcOk_all', 'pcOkAt', N_PC, pc_chunks, 'pcOk'))
dlines.append(emit_dispatch('pcMono_all_bool', 'pcMonoAt', N_PC, pc_chunks, 'pcMono'))

dlines.append(f"""
theorem txRank_ok :
    (List.range 190).all (fun i => let r := txRank i; decide (r < 190 ∧ txUnrank r = i)) = true := by decide

theorem txMono_ok :
    (List.range 189).all (fun r => decide (frozenSpecWord (txUnrank r) < frozenSpecWord (txUnrank (r + 1)))) = true := by decide

theorem salts0_nodup :
    (List.range 21).all (fun a => (List.range 21).all fun b =>
      decide (a = b ∨ withdrawalOpenSalt0.getD a 0 % 2 ^ 256 ≠ withdrawalOpenSalt0.getD b 0 % 2 ^ 256)) = true := by decide
theorem salts1_nodup :
    (List.range 21).all (fun a => (List.range 21).all fun b =>
      decide (a = b ∨ withdrawalOpenSalt1.getD a 0 % 2 ^ 256 ≠ withdrawalOpenSalt1.getD b 0 % 2 ^ 256)) = true := by decide
theorem salts2_nodup :
    (List.range 21).all (fun a => (List.range 21).all fun b =>
      decide (a = b ∨ withdrawalOpenSalt2.getD a 0 % 2 ^ 256 ≠ withdrawalOpenSalt2.getD b 0 % 2 ^ 256)) = true := by decide

theorem routeSpec_ok :
    (List.range 190).all (fun i =>
      if specTag i = 2 ∨ specTag i = 3 ∨ specTag i = 4 then
        match routeSpec i with
        | some (j, _, _, _) =>
          let r := sqRank i
          decide (j < i ∧ r < 104 ∧ sqUnrank r = i)
        | none => false
      else true) = true := by decide

theorem sqMono_ok :
    (List.range 103).all (fun r =>
      decide (routeCode (sqUnrank r) < routeCode (sqUnrank (r + 1)))) = true := by decide

theorem slotBounds_ok :
    (List.range 190).all (fun k =>
      if specTag k = 2 ∨ specTag k = 3 ∨ specTag k = 4 then
        match locateSpec (specA k) 0 8 with
        | some (_, r₀, n₀) =>
          match position r₀ (sqSuffix k) n₀ with
          | some (c₀, o₀) =>
            let t := (stageOf r₀).1
            let cnt := match t with
              | .copy => 4 | .theta => 1 | .equality => 10 | .mu => 1 | .eta => 1
              | .masked => 10 | .ood => 3 | .affineBatch => 58 | .kappa => 1
              | .fold₀ => 2 | .fold₁ => 2 | .queries => 1 | .residual => 1
              | .finalBatch => 1 | .finalRounds => 6
            let w := match t with | .ood => 16 | .queries => 8 | _ => 1
            decide (c₀ < cnt ∧ o₀ < w)
          | none => false
        | none => false
      else true) = true := by decide

theorem leaf_spec_count : ((List.range {NQ}).filter isLeafSpec).length = 63 := by decide

end V2.Refine.Iff.Accepting
end
""")

data_path = HERE / 'Pin5TraceData.lean'
data_path.write_text('\n'.join(dlines) + '\n')
print(f"Wrote {data_path} ({data_path.stat().st_size} bytes)")
