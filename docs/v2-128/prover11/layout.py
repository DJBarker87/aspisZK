"""Generate finite evaluators and their simulation proofs from PIN-5."""
import argparse
import hashlib
import re
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("src", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
src = args.src
source = (src / "AspisV2Prover/Funs.lean").read_text()
assert hashlib.sha256(source.encode()).hexdigest() == "6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8"
defs = dict(re.findall(r"^def\s+(\S+)(.*?)(?=\n\n)", source, re.M | re.S))
root = "aspis_statement.pool_v1."
tree = root + "pair_tree_hiding."
forest = root + "pair_forest_hiding."
profile = root + "pair_tree_profile."
fee = root + "fee_conservation."
prefixes = (tree, forest, profile, fee)
names = {}
header = """namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
"""

def emit(module, imports, body):
    s = "".join("import " + x + "\n" for x in imports) + header + body + "end\nend V2.Prover11\n"
    p = src / (module + ".lean")
    if args.check:
        assert p.read_text() == s, module
    else:
        p.write_text(s)

constants = {
    "TRACE_ROWS": (1024, "trace_rows"),
    "INPUT_OCCUPANCY_AUX_ROW": (969, "occ_i"),
    "OUTPUT_OCCUPANCY_AUX_ROW": (970, "occ_o"),
    "INPUT_SELECTED_SIDE_COLUMN": (10, "POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN,occ_col"),
    "OCCUPANCY_COMMITMENT_COLUMN_END": (10, "occ_col"),
    "PATH_AUX_ROW_START": (864, "POOL_V1_PAIR_PATH_AUX_ROW_START,pose_end"),
    "VALUE_AUX_ROW_START": (960, "value_start"),
    "POSEIDON_ROW_END": (864, "pose_end"),
    "FOREST_PATH_AUX_ROW_START_V1": (912, "path_start"),
    "FOREST_VALUE_AUX_ROW_START_V1": (1008, "value_forest"),
}

def build(name, short, fuel=0, spec=""):
    sig, body = defs[name].split(":=", 1)
    b, ty = re.split(r":\s*Result ", sig, maxsplit=1)
    params = " ".join(re.findall(r"\((\w+) :", b))
    simp = ["add_eq", "sub_eq", "mul_eq", "widen_eq", "narrow_eq", "Aeneas.Std.lift"]
    rules = []
    if short == "freeCell":
        simp.append("POOL_V1_PAIR_TRACE_BLOCK_ROWS")
    for n in sorted(names, key=len, reverse=True):
        if n in body:
            body, num = re.subn(re.escape(n) + r"(?![\w.])", names[n], body)
            if num:
                rules.append(names[n] + "_ok")
    for pr in prefixes:
        body = body.replace(pr, "")
    for c, (v, th) in constants.items():
        if "POOL_V1_PAIR_" + c in body:
            body = body.replace("POOL_V1_PAIR_" + c, "some " + str(v) + "#usize")
            simp.append(th)
    for a, z in [
        ("Std.Usize.wrapping_add", "plus"), ("Std.Usize.wrapping_mul", "times"),
        ("Std.Usize.wrapping_sub", "minus"), ("UScalar.cast", "narrow"),
        ("core.convert.num.FromUsizeU16.from", "widen"),
        ("Array.index_usize", "readArray"),
        ("core.iter.range.IteratorRange.next core.iter.range.StepUsize", "successor"),
        ("alloc.vec.Vec.push", "push"),
    ]:
        body = body.replace(a, z)
    extra = [
        ("core.slice.iter.IteratorSliceIter.next", "iterStep", "iterStep_ok"),
        ("Array.index_mut_usize", "readMut", "readMut_ok"),
        ("Array.update", "writeArray", "writeArray_ok"),
        ("Slice.index_usize", "readSlice", "sl"),
        ("SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter", "start", ""),
        ("core.result.Result.Insts.CoreOpsTry.branch", "branch", "branch_ok"),
        ("alloc.vec.Vec.try_reserve_exact alloc.alloc.Global", "reserve", "(reserve_ok lib)"),
    ]
    for a, z, rule in extra:
        if a in body:
            body = body.replace(a, z)
            if rule:
                rules.append(rule)
    for op, fun, rule in [("index", "readVec", "get"), ("index_mut", "changeVec", "put")]:
        pat = r"alloc.vec.Vec\." + op + r" \(core.slice.index.SliceIndexUsizeSlice\s+PoolV1PairCopyRowLinkV1\)"
        body, hits = re.subn(pat, fun, body)
        if hits:
            rules.append(rule)
    body, hits = re.subn(r"core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual[\s\S]*?\bresidual\d*\b", "none", body)
    if hits:
        rules.append("skip")
    body = re.sub(r"level\s*([/%])\s*POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK",
                  lambda m: "some (UScalar.ofNatCore (level.val " + m[1] + " 4) (lt_of_le_of_lt (Nat." +
                  ("div_le_self" if m[1] == "/" else "mod_le") + " _ _) level.hBounds) : Usize)", body)
    body = re.sub(r"\b(ok|lift)\b", "some", body)
    # Preserve nested binds in the Aeneas emission when Lean elaborates do blocks.
    if short in ("filterLinksStep","shiftRowsStep","addPathsStep"):
        body = re.sub(r"(←\n +)((?:if |match )[\s\S]*?)(?=\n    (?:let |some )|\n      let level1 )",
                      lambda m: m[1] + "(" + m[2] + ")", body)
    body = re.sub(r"\blink\b", "edge", body)
    if fuel:
        body = body.replace("  loop\n", "  iterateN\n")
        k = body.rfind("\n    ")
        body = body[:k] + "\n    " + str(fuel) + body[k+4:]
    names[name] = short
    for pr in prefixes:
        ty = ty.replace(pr, "")
        b = b.replace(pr, "")
    rules += ["successor_ok", "readArray_ok", "quotient", "remainder", "push_ok"]
    s = f"\ndef {short}{b}: Option {ty}:={body}\n\n"
    s += f"theorem {short}_ok{spec}{b}: Sim ({name} {params}) ({short} {params}) := by\n"
    s += f"  unfold {name} {short}\n"
    if short == "filterLinksStep":
        s += """  simp only [add_eq,Aeneas.Std.lift]
  split
  · refine seq (sl _ _) ?_
    intro edge
    refine seq ?_ ?_
    · cases h : edge.kind <;> exact ret _
    · rintro ⟨k,b⟩
      cases b
      · refine seq (push_ok _ _) (fun w => seq (ret _) (fun i => ret _))
      · refine seq (ret _) (fun w => seq (ret _) (fun i => ret _))
  · exact ret _
"""
    elif fuel and short in ("valuesLoop","pathsLoop","forestPathsLoop"):
        s += "  apply repeat_ok\n  intro x\n  first | exact " + rules[0] + " .. | apply " + rules[0] + "\n"
    elif fuel:
        s += "  apply repeat_ok\n  intro x\n  first | apply " + rules[0] + " | (rcases x with ⟨a,b,c⟩; apply " + rules[0] + ") | (rcases x with ⟨a,b⟩; apply " + rules[0] + ")\n"
    else:
        s += "  try simp only [" + ",".join(simp) + "]\n"
        # Both base-row routines use scalar binds exclusively.
        scalar = short in ("treeBase", "forestBase")
        bind = "    | refine seq ?_ (fun x => ?_)\n"
        s += "  repeat' first\n" + (bind if scalar else "") + "    | exact ret _\n"
        s += "".join("    | apply " + (f"({t} lib)" if t in ("partialBit_ok", "forestAux_ok") else t) + "\n" for t in rules)
        if not scalar:
            s += "    | refine seq ?_ (fun ⟨a,b⟩ => ?_)\n" + bind
        s += "    | dsimp only\n    | split\n"
    if short == "forestSchedule":
        s = s.replace("    | split", "    | refine simIf ?_ ?_\n    | split")
    s += f"\n#print axioms {short}_ok\n"
    return s

base = build(profile+"pool_v1_pair_path_base_row_v1", "treeBase")
base += build(forest+"pool_v1_pair_forest_path_base_row_v1", "forestBase")
emit("Bases11", ["Cells11"], base)
aux = build(tree + "occupancy_aux_cell_is_used", "occupancy")
for ns, stem, nick, fuel in [(tree,"value","values",4), (tree,"path","paths",22),
                            (forest,"forest_path","forestPaths",25)]:
    f = ns + stem + "_aux_cell_is_used"
    aux += build(f + "_loop.body", nick+"Step")
    aux += build(f + "_loop", nick+"Loop", fuel)
    aux += build(f, nick)
aux += build(tree + "pool_v1_pair_aux_cell_is_relation_used_v1", "treeAux")
aux += build(fee + "partial_bit_cell", "bitCell")
emit("Aux11", ["Bases11"], aux)
names[fee+"is_partial_bit_cell"] = "partialBit"
cells = build(forest+"forest_aux_cell_is_used", "forestAux", spec=" (lib : AnySpec)")
cells += build(forest+"forest_poseidon_row", "poseidon")
cells += build(forest+"pool_v1_pair_forest_relation_free_mask_cell_v1", "freeCell",
               spec=" (lib : AnySpec)").replace("row %\n            POOL_V1_PAIR_TRACE_BLOCK_ROWS",
                 "some (UScalar.ofNatCore (row.val % 16) (lt_of_le_of_lt (Nat.mod_le _ _) row.hBounds) : Usize)")
emit("Free11", ["Any11"], cells)

# Each of the 57 Poseidon blocks has three free rows. Of the following
# 96 rows, 24 are fully occupied and another 24 use columns 0 to 8.
# In the last block, account separately for value, occupancy and fee bits.
totals = []
for c in range(16):
    occupied = (9 * (c <= 10) + (c < 3) + (c < 2) + (c <= 10) + (c < 10)
                + (3 <= c <= 12) + (2 <= c <= 15) + (10 <= c <= 15))
    total = 57 * 3 + 96 - 24 - 24 * (c <= 8) + 16 - occupied
    totals.append(total)
    emit(f"Column11_{c}", ["Count11"],
         f"""theorem column_{c} : countCells (idx {c}) 1024 0 = some {total} := by
  decide +kernel
#print axioms column_{c}
""")
assert sum(totals) == 3773
emit("Total11", [f"Column11_{c}" for c in range(16)],
     "theorem free_total : countColumns 16 0 = some 3773 := by\n"
     "  simp only [countColumns, Nat.reduceAdd, " +
     ", ".join(f"column_{c}" for c in range(16)) + "]\n  <;> rfl\n#print axioms free_total\n")

def loop_pair(name, short, fuel):
    return build(name+".body", short+"Step") + build(name, short, fuel)

cap = loop_pair(tree+"endpoint_counts_loop", "capLoop", 137)
cap += build(tree+"endpoint_counts", "capacity")
cap += build(tree+"link", "mkLink")
# The forest and tree translations define identical functions at these two sites.
names[forest+"endpoint_counts"] = "capacity"
names[forest+"link"] = "mkLink"
emit("Capacity11", ["Ops11"], cap)

schedule = tree+"build_pool_v1_pair_copy_row_schedule_v1"
first = loop_pair(schedule+"_loop0", "carries", 8)
first += loop_pair(schedule+"_loop1_loop0", "sources", 4)
first += loop_pair(schedule+"_loop1_loop1", "appends", 21)
emit("Loops11", ["Capacity11"], first)
names[tree+"endpoint_counts"] = "checkCapacity"
names[forest+"endpoint_counts"] = "checkCapacity"
finish = loop_pair(schedule+"_loop1", "members", 22)
finish += build(schedule, "treeSchedule")
emit("Tree11", ["Loops11","Sparse11"], finish)


filtered = loop_pair(forest+"links_without_private_paths_loop","filterLinks",128)
filtered += build(forest+"links_without_private_paths", "retained")
emit("Retained11", ["Capacity11"], filtered)

path = build(forest+"pool_v1_pair_forest_membership_hash_block_v1","hashBlock")
path += build(forest+"forest_private_path_links","pathLinks")
full = forest + "build_pool_v1_pair_forest_copy_row_schedule_v1"
path += loop_pair(full+"_loop0", "shiftRows",65)
path += loop_pair(full+"_loop1", "addPaths",25)
emit("Path11", ["Capacity11"], path)
finish = """private theorem simIf {α} {p : Prop} [Decidable p] {a b : Result α} {u v : Option α}
    (h : Sim a u) (k : Sim b v) : Sim (if p then a else b) (if p then u else v) := by
  split <;> assumption
""" + build(full,"forestSchedule",spec=" (lib : TryReserveExactSpec)")
finish += loop_pair(forest+"pool_v1_pair_forest_copy_active_rows_v1_loop", "endpoints",137)
emit("Schedule11", ["Tree11","Retained11","Path11"], finish)

edges = [(16*i+11, 16*(i+1)) for i in [1,2,25,27,28,30,31]]
edges += [(11,28),(12,412),(44,428),(60,428),(44,960),(460,962),(508,964),
          (960,966),(962,966),(964,967),(966,967),(64,969),(865,969),(523,970),
          (475,540),(523,540),(970,528)]
edges += [(16*i+11,16*(i+1)+delta) for i in range(33,53) for delta in (12,0)]
rows = [r+48 if r >= 864 else r for pair in edges for r in pair]
prev = 3
for level in range(24):
    block = level + (4 if level <= 20 else 33)
    row = 913 + 4 * level
    rows.extend([16*prev+11,row,row+1,16*block+12,row+1,16*block])
    prev = block
assert len(rows) == 272 and len(set(rows)) == 214 and max(rows) < 1024

def literal(xs):
    return "[\n  " + ",\n  ".join(", ".join(f"{x}#u16" for x in xs[i:i+12])
                                   for i in range(0,len(xs),12)) + "]"
emit("Numbers11", ["Ends11"], f"""
def numbers : List U16 := {literal(rows)}

def readSchedule : Option (ℕ × List U16) := do
  let .Ok links ← forestSchedule | none
  some (links.val.length,links.val.flatMap pairEnds)

theorem schedule_eq : readSchedule = some (136,numbers) := by decide +kernel

#print axioms schedule_eq
""")

emit("Ids11", ["Numbers11"], f"""
def ids : List U16 := {literal(sorted(set(rows)))}

theorem isSorted : ids.Pairwise (fun a b => a.val < b.val) := by decide +kernel
theorem id_count : ids.length = 214 := by decide +kernel
theorem size_bound : ∀ x ∈ ids, x.val < 1024 := by decide +kernel
theorem same : ∀ x, x ∈ ids ↔ x ∈ numbers := by
  have h : (∀ x ∈ ids, x ∈ numbers) ∧ (∀ x ∈ numbers, x ∈ ids) := by decide +kernel
  exact fun x => ⟨h.1 x, h.2 x⟩

#print axioms isSorted
#print axioms same
""")
