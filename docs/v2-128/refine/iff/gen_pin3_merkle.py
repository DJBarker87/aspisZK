#!/usr/bin/env python3
"""Generate docs/v2-128/refine/iff/Pin3MerkleData.lean from the frozen V2-PIN-3
withdrawal bundle (refine/rev/withdrawal.bin) and query log (model4/queries.bin).

Provides:
- `txChainList` (86 producer indices in newest-first order) and `txChainClock`
- `rowPosNat` / `rowOutNat` / `parseSteps_ok` (all 41 rows of `parseProof`)
- 2-level <=16-arm bit-packed sorted Merkle layer tables (`layerRef0`, `layerRef1`, `layerRef2`)
  and `decide` certificates for all 63 leaves, 1,034 parents, 974 siblings, 3 roots,
  and all 105 geometry inverse hints (`21 x 5`).
"""
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[1]

bundle = (V2 / 'refine/rev/withdrawal.bin').read_bytes()
pub, claims, proof = bundle[:2037], bundle[2037:2117], bundle[2117:]
assert sha256(proof).hexdigest() == '5406a31451950239062bfde2be949c4356628421c6dbb541b08e20f745a5d628'

raw_q = (V2 / 'model4/queries.bin').read_bytes()
assert sha256(raw_q).hexdigest() == '100ebb659c3a45e09ebdbceb1d5dfa076bcc9e5c3ed13fb5e1b02ea4630709cf'

ks = []
pos = 0
while pos < len(raw_q):
    n = int.from_bytes(raw_q[pos:pos+2], 'little')
    ks.append(raw_q[pos+2:pos+2+n])
    pos += 2 + n
assert len(ks) == 1287

ds = [int.from_bytes(sha256(k).digest(), 'little') for k in ks]
d2i = {d: i for i, d in enumerate(ds)}

sib0 = [int.from_bytes(proof[32440+32*k:32440+32*(k+1)], 'little') for k in range(338)]
sib1 = [int.from_bytes(proof[43544+32*k:43544+32*(k+1)], 'little') for k in range(338)]
sib2 = [int.from_bytes(proof[54648+32*k:54648+32*(k+1)], 'little') for k in range(298)]

tags = []
for idx in range(190):
    k = ks[idx]
    if idx == 0:
        t = (0, 0, 0, 0)
    elif len(k) == 66 and k[:34] == b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3\x02":
        prev = d2i[int.from_bytes(k[34:], 'little')]
        t = (7, prev, 0, 0)
    else:
        prev = d2i[int.from_bytes(k[:32], 'little')]
        suf = k[32:]
        if suf == b"\x01": t = (2, prev, 0, 0)
        elif len(suf) == 2 and suf[0] == 1: t = (3, prev, suf[1], 0)
        elif len(suf) == 3 and suf[0] == 1: t = (4, prev, suf[1], suf[2])
        elif suf == b"\x02": t = (5, prev, 0, 0)
        elif suf == b"\x02\x00\x00\x00": t = (6, prev, 0, 0)
        elif suf[0] == 0 and suf[1] >= 160: t = (1, prev, suf[1]-160, 0)
        else: raise ValueError(f"Unknown key at {idx}")
    tags.append(t)

# Producer chain (oldest first, then reversed for Lean newest-first)
chain_asc = [i for i, t in enumerate(tags) if t[0] in (0, 1, 5, 6, 7)]
assert len(chain_asc) == 86
for p_idx, idx in enumerate(chain_asc):
    if p_idx == 0:
        assert idx == 0
    else:
        assert tags[idx][1] == chain_asc[p_idx - 1]
chain_desc = list(reversed(chain_asc))

# Row positions and parseProof row transitions
rows = list(range(28)) + list(range(30, 36)) + list(range(49, 56))
row_pos = {tags[i][2]: i for i in chain_asc if tags[i][0] == 1}
assert sorted(row_pos.keys()) == sorted(rows)

# For each row r, compute row_out (output state index after squeezeRow)
row_out = {}
for r in rows:
    p = row_pos[r]
    if r == 34:
        # 3 scan blocks: cur -> adv -> adv -> adv
        cur = p
        for _ in range(3):
            adv = [i for i, t in enumerate(tags) if t == (5, cur, 0, 0)][0]
            cur = adv
        row_out[r] = cur
    elif r == 27:
        adv = [i for i, t in enumerate(tags) if t == (6, p, 0, 0)][0]
        res = [i for i, t in enumerate(tags) if t == (7, adv, 0, 0)][0]
        row_out[r] = res
    else:
        adv = [i for i, t in enumerate(tags) if t == (5, p, 0, 0)][0]
        row_out[r] = adv

# Verify row chain continuity
cur_state = 0
for r in rows:
    p = row_pos[r]
    assert tags[p][1] == cur_state, f"Row {r}: prev {tags[p][1]} != {cur_state}"
    cur_state = row_out[r]
assert cur_state == 189

# Query locations (in scan order)
r34 = row_pos[34]
scan_blocks = []
cur = r34
for _ in range(3):
    sq = [i for i, t in enumerate(tags) if t == (2, cur, 0, 0)][0]
    adv = [i for i, t in enumerate(tags) if t == (5, cur, 0, 0)][0]
    scan_blocks.append((sq, adv))
    cur = adv

real_locs = []
for sq, _ in scan_blocks:
    d = ds[sq]
    for w in range(8):
        q = ((d >> (32 * w)) & 0xFFFFFFFF) & ((1 << 21) - 1)
        if q not in real_locs and len(real_locs) < 21:
            real_locs.append(q)
assert len(real_locs) == 21
real_folded_locs = [q // 4 for q in real_locs]

# Build sorted Merkle layer tables: entry = ((n << 21) + i) << 12 | ref
def build_tree(locs, sibs, sib_base, tree_idx):
    layer = {}
    for slot, loc in enumerate(locs):
        o = 12952 + 928 * slot
        if tree_idx == 0:
            leaf = b'\x10q' + proof[o:o+512] + proof[o+672:o+704]
        elif tree_idx == 1:
            leaf = b'\x10\xf1' + proof[o+512:o+672] + proof[o+704:o+736]
        else:
            leaf = b'\x10r' + proof[o+736:o+896] + proof[o+896:o+928]
        layer[(0, loc)] = d2i[int.from_bytes(sha256(leaf).digest(), 'little')]
    sib_ptr = 0
    for n in range(21):
        act = sorted(set(loc >> n for loc in locs))
        act_set = set(act)
        miss = sorted(set((i ^ 1) for i in act if (i ^ 1) not in act_set))
        for m_idx in miss:
            layer[(n, m_idx)] = sib_base + sib_ptr
            sib_ptr += 1
        parents = sorted(set(loc >> (n + 1) for loc in locs))
        for p_idx in parents:
            def get_dig(ref):
                if ref < 1287: return ds[ref]
                if ref < 1625: return sib0[ref - 1287]
                if ref < 1963: return sib1[ref - 1625]
                return sib2[ref - 1963]
            ld = get_dig(layer[(n, 2 * p_idx)])
            rd = get_dig(layer[(n, 2 * p_idx + 1)])
            br = b'R\x02' + ld.to_bytes(32, 'little') + rd.to_bytes(32, 'little')
            layer[(n + 1, p_idx)] = d2i[int.from_bytes(sha256(br).digest(), 'little')]
    assert sib_ptr == len(sibs)
    entries = sorted((((n << 21) + i) << 12) | ref for (n, i), ref in layer.items())
    return entries

m0 = build_tree(real_locs, sib0, 1287, 0)
m1 = build_tree(real_locs, sib1, 1625, 1)
m2 = build_tree(real_folded_locs, sib2, 1963, 2)
assert len(m0) == 717 and len(m1) == 717 and len(m2) == 637

def emit_2level_packed(lines, name, vals, bits, group_sz=64):
    """Emit a 2-level <=16-arm bit-packed Nat table."""
    n = len(vals)
    mask = (1 << bits) - 1
    groups = []
    for g in range(0, n, group_sz):
        chunk = vals[g:g+group_sz]
        acc = 0
        for idx, v in enumerate(chunk):
            assert 0 <= v <= mask
            acc |= (v << (bits * idx))
        groups.append(acc)
    assert len(groups) <= 16
    for gi, gv in enumerate(groups):
        lines.append(f"private def {name}_g{gi} : ℕ := {gv}")
    lines.append(f"def {name} (i : ℕ) : ℕ :=")
    lines.append(f"  let v := match i / {group_sz} with")
    for gi in range(len(groups)):
        lines.append(f"    | {gi} => {name}_g{gi}")
    lines.append(f"    | _ => 0")
    lines.append(f"  (v >>> ({bits} * (i % {group_sz}))) % {1 << bits}")
    lines.append("")

lines = []
lines.append("import iff.Pin3Trace")
lines.append("")
lines.append("/-!")
lines.append("# Frozen V2-PIN-3 (`5406a314`) Producer Chain, Merkle Layer Tables, and Hints (`iff.Pin3MerkleData`)")
lines.append("")
lines.append("Generated by `gen_pin3_merkle.py`. Uses 2-level <=16-arm bit-packed `Nat` tables and")
lines.append("binary search so compilation stays fast (< 20 s, < 5 GiB RSS).")
lines.append("-/")
lines.append("")
lines.append("noncomputable section")
lines.append("set_option autoImplicit false")
lines.append("set_option maxRecDepth 4096")
lines.append("set_option maxHeartbeats 800000")
lines.append("")
lines.append("namespace V2.Refine.Iff.Accepting")
lines.append("open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Sound.GeomDec")
lines.append("open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8")
lines.append("")

# txChainList (newest first)
lines.append(f"def txChainList : List ℕ := {chain_desc}")
lines.append("")

# rowPos / rowOut packed for r < 56 (12 bits each)
row_pos_arr = [row_pos.get(r, 0) for r in range(56)]
row_out_arr = [row_out.get(r, 0) for r in range(56)]
emit_2level_packed(lines, "rowPosNat", row_pos_arr, 12, 64)
emit_2level_packed(lines, "rowOutNat", row_out_arr, 12, 64)

# realLocs list
lines.append(f"def realLocsList : List ℕ := {real_locs}")
lines.append(f"def realFoldedLocsList : List ℕ := {real_folded_locs}")
lines.append("")

# 3 sorted Merkle entry tables (38 bits each: (n<<21 + i)<<12 | ref)
emit_2level_packed(lines, "merkleEntry0", m0, 38, 64)
emit_2level_packed(lines, "merkleEntry1", m1, 38, 64)
emit_2level_packed(lines, "merkleEntry2", m2, 38, 64)

# Binary search returning ref (low 12 bits) for key = (n <<< 21) + i
lines.append("""def bsearchRef (f : ℕ → ℕ) (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if hi ≤ lo then 0
    else
      let mid := (lo + hi) / 2
      let e := f mid
      let k := e >>> 12
      if k = target then e % 4096
      else if k < target then bsearchRef f target fuel (mid + 1) hi
      else bsearchRef f target fuel lo mid

def layerRef0 (n i : ℕ) : ℕ := bsearchRef merkleEntry0 ((n <<< 21) + i) 11 0 717
def layerRef1 (n i : ℕ) : ℕ := bsearchRef merkleEntry1 ((n <<< 21) + i) 11 0 717
def layerRef2 (n i : ℕ) : ℕ := bsearchRef merkleEntry2 ((n <<< 21) + i) 11 0 637

def insertSortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rec ins (a : ℕ) : List ℕ → List ℕ
      | [] => [a]
      | y :: ys => if a < y then a :: y :: ys else if a = y then y :: ys else y :: ins a ys
    ins x (insertSortNat xs)

def activeList (locs : List ℕ) (n : ℕ) : List ℕ :=
  insertSortNat (locs.map (· / 2 ^ n))

def sibOf (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

def missList (locs : List ℕ) (n : ℕ) : List ℕ :=
  let act := activeList locs n
  insertSortNat ((act.map sibOf).filter (fun s => !act.contains s))

-- Verify all 63 leaves match layerRef at n = 0
theorem merkle_leaves_ok :
    (List.range 21).all (fun k =>
      decide (layerRef0 0 (realLocsList.getD k 0) = leaf0Idx k ∧
              layerRef1 0 (realLocsList.getD k 0) = leaf1Idx k ∧
              layerRef2 0 (realFoldedLocsList.getD k 0) = leaf2Idx k)) = true := by
  decide

-- Verify all 358 + 358 + 318 = 1,034 parents match frozenTrace specs
def checkTreeParents (locs : List ℕ) (ref : ℕ → ℕ → ℕ) : Bool :=
  (List.range 21).all fun n =>
    (activeList locs (n + 1)).all fun i =>
      let p := ref (n + 1) i
      decide (p < 1287 ∧ specTag p = 11 ∧ specA p = ref n (2 * i) ∧ specB p = ref n (2 * i + 1))

theorem c1_parents_ok : checkTreeParents realLocsList layerRef0 = true := by decide
theorem c2_parents_ok : checkTreeParents realLocsList layerRef1 = true := by decide
theorem v_parents_ok : checkTreeParents realFoldedLocsList layerRef2 = true := by decide

-- Verify all 338 + 338 + 298 = 974 siblings match sibAt0/1/2 in exact order
theorem c1_sibs_ok :
    ((List.range 21).flatMap fun n => (missList realLocsList n).map (layerRef0 n)) =
      (List.range 338).map (1287 + ·) := by decide

theorem c2_sibs_ok :
    ((List.range 21).flatMap fun n => (missList realLocsList n).map (layerRef1 n)) =
      (List.range 338).map (1625 + ·) := by decide

theorem v_sibs_ok :
    ((List.range 21).flatMap fun n => (missList realFoldedLocsList n).map (layerRef2 n)) =
      (List.range 298).map (1963 + ·) := by decide

-- Verify the 3 top roots at level 21
theorem merkle_roots_ok :
    layerRef0 21 0 < 1287 ∧ frozenDigestNat (layerRef0 21 0) = withdrawalRoot0 ∧
    layerRef1 21 0 < 1287 ∧ frozenDigestNat (layerRef1 21 0) = withdrawalRoot1 ∧
    layerRef2 21 0 < 1287 ∧ frozenDigestNat (layerRef2 21 0) = withdrawalRoot2 := by
  decide

-- Verify the 86-element producer chain links, tags, and strict clock monotonicity
def tickOfRow (r : ℕ) : ℕ :=
  if r = 4 then 11
  else if r = 5 then 21
  else if r = 15 then 31
  else if r = 16 then 41
  else if 17 ≤ r ∧ r ≤ 26 then 51 + (r - 17)
  else if r = 27 then 61
  else if r = 30 then 71
  else if r = 31 then 81
  else if r = 32 then 91
  else if r = 33 then 101
  else if r = 34 then 111
  else if r = 35 then 121
  else if r = 49 then 131
  else if 50 ≤ r ∧ r ≤ 55 then 141 + (r - 50)
  else 0

def maxTick : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    let tx := if specTag x = 0 then 1 else if specTag x = 1 then tickOfRow (specB x) else 0
    max tx (maxTick xs)

def chainValid : List ℕ → ℕ → Bool
  | [], c => decide (c = 0)
  | [a], c => decide (a = 0 ∧ specTag 0 = 0 ∧ c = 1)
  | a :: b :: rest, c =>
    let t := specTag a
    let okTag := decide (a < 190 ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 7) ∧ specA a = b)
    let tk := if t = 1 then tickOfRow (specB a) else 0
    if tk = 0 then okTag && chainValid (b :: rest) c
    else okTag && decide (tk = c) &&
      let prevC := maxTick (b :: rest)
      decide (prevC < tk) && chainValid (b :: rest) prevC

theorem txChain_ok : chainValid txChainList 146 = true ∧ txChainList.length = 86 := by decide

-- Verify all 41 parseProof row indices and exact squeeze/advance transitions
def parseRowIds : List ℕ := List.range 28 ++ List.range' 30 6 ++ List.range' 49 7

def hasSq (p : ℕ) (tag b c : ℕ) : Bool :=
  (List.range 190).any fun i =>
    decide (specTag i = tag ∧ specA i = p ∧ specB i = b ∧ specC i = c)

def checkParseRow (st : ℕ) (r : ℕ) : Option ℕ :=
  let p := rowPosNat r
  if !(decide (p < 190 ∧ specTag p = 1 ∧ specA p = st ∧ specB p = r)) then none
  else if r = 34 then
    let a1 := p + 2; let a2 := p + 4; let a3 := p + 6
    if decide (a3 < 190 ∧
      specTag (p + 1) = 2 ∧ specA (p + 1) = p ∧
      specTag a1 = 5 ∧ specA a1 = p ∧
      specTag (p + 3) = 2 ∧ specA (p + 3) = a1 ∧
      specTag a2 = 5 ∧ specA a2 = a1 ∧
      specTag (p + 5) = 2 ∧ specA (p + 5) = a2 ∧
      specTag a3 = 5 ∧ specA a3 = a2 ∧
      rowOutNat r = a3) then some a3 else none
  else if r = 27 then
    let adv := p + 4; let res := p + 5
    if decide (res < 190 ∧
      specTag (p + 1) = 4 ∧ specA (p + 1) = p ∧ specB (p + 1) = 0 ∧ specC (p + 1) = 0 ∧
      specTag (p + 2) = 4 ∧ specA (p + 2) = p ∧ specB (p + 2) = 1 ∧ specC (p + 2) = 0 ∧
      specTag (p + 3) = 4 ∧ specA (p + 3) = p ∧ specB (p + 3) = 2 ∧ specC (p + 3) = 0 ∧
      specTag adv = 6 ∧ specA adv = p ∧
      specTag res = 7 ∧ specA res = adv ∧
      rowOutNat r = res) then some res else none
  else if r = 30 then
    let adv := rowOutNat r
    if decide (adv < 190 ∧ specTag adv = 5 ∧ specA adv = p) &&
       (List.range 29).all (fun i =>
         decide (specTag (p + 1 + 2 * i) = 4 ∧ specA (p + 1 + 2 * i) = p ∧
                 specB (p + 1 + 2 * i) = i + 1 ∧ specC (p + 1 + 2 * i) = 0 ∧
                 specTag (p + 2 + 2 * i) = 4 ∧ specA (p + 2 + 2 * i) = p ∧
                 specB (p + 2 + 2 * i) = i + 1 ∧ specC (p + 2 + 2 * i) = 1)) then
      some adv
    else none
  else if r = 32 ∨ r = 33 then
    let adv := rowOutNat r
    if decide (adv < 190 ∧ specTag adv = 5 ∧ specA adv = p ∧
      specTag (p + 1) = 3 ∧ specA (p + 1) = p ∧ specB (p + 1) = 0 ∧
      specTag (p + 2) = 3 ∧ specA (p + 2) = p ∧ specB (p + 2) = 1) then
      some adv
    else none
  else
    let adv := rowOutNat r
    if decide (adv < 190 ∧ specTag adv = 5 ∧ specA adv = p ∧
      specTag (p + 1) = 2 ∧ specA (p + 1) = p) then
      some adv
    else none

theorem parseRows_ok : parseRowIds.foldlM checkParseRow 0 = some 189 := by decide

-- Verify OOD draws (indices 83, 84, 85) have nonzero coordinate 1 mod pNat (so not in Record.excluded)
theorem ood_draws_nonconst :
    ((frozenDigestNat 83 % pNat ^ 5) / pNat) % pNat ≠ 0 ∧
    ((frozenDigestNat 84 % pNat ^ 5) / pNat) % pNat ≠ 0 ∧
    ((frozenDigestNat 85 % pNat ^ 5) / pNat) % pNat ≠ 0 := by decide

-- Verify scan blocks match Rev.Withdrawal.blocks (indices 160, 162, 164)
theorem scan_blocks_match :
    rowPosNat 34 = 159 ∧
    frozenDigestNat 160 = 43942945748658321316458416229342889458469902618964956516879333046438668016552 ∧
    frozenDigestNat 162 = 7897943178132658272081352552910647651514238670307732609197537458724358246716 ∧
    frozenDigestNat 164 = 68287552264322267607750335645989228591051088647991667347201940426759885585601 := by
  decide

-- Verify all 21 x 5 = 105 geometry inverse hints via fastPoint
noncomputable def hintWordNat (j k : ℕ) : ℕ :=
  let o := 20 * j + 4 * k
  withdrawalTail.getD o 0 + 256 * withdrawalTail.getD (o + 1) 0 +
  65536 * withdrawalTail.getD (o + 2) 0 + 16777216 * withdrawalTail.getD (o + 3) 0

def divisorNat (loc k : ℕ) : ℕ :=
  let c := fastPoint loc
  let lo := (loc / 4) * 4
  let x0 := (fastPoint lo).1
  let nx0 := (2 * x0 * x0 + pNat - 1) % pNat
  let x3 := (fastPoint (lo + 3)).1
  let nx3 := (2 * x3 * x3 + pNat - 1) % pNat
  match k with
  | 0 => c.1
  | 1 => c.2
  | 2 => nx0
  | 3 => nx3
  | _ => (2 * nx0 * nx0 + pNat - 1) % pNat

theorem all_hints_ok :
    (List.range 21).all (fun j =>
      let loc := realLocsList.getD j 0
      (List.range 5).all (fun k =>
        let h := hintWordNat j k
        decide (h < pNat ∧ (h * divisorNat loc k) % pNat = 1))) = true := by
  decide

end V2.Refine.Iff.Accepting
""")

out_path = HERE / 'Pin3MerkleData.lean'
out_path.write_text('\n'.join(lines))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes, {len(lines)} lines)")
