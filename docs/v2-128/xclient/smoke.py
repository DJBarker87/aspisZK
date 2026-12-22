"""Generate symbolic equations for each missing inventory item and the new helpers."""
import csv
from pathlib import Path
import re
import sys
from textwrap import indent

here = Path(__file__).resolve().parent
raw = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
if not __debug__:
    sys.exit("run without -O")

trace = "aspis_statement.pool_v1.f5w24_trace."
prover = "f5w24_prover."
wallet = prover + "client_wallet."
sessions = {
    "start_attempt": "ProverSessionC1",
    "finish_c1": "ProverSessionC1",
    "finish_c2": "ProverSessionC2",
    "finish_folded": "ProverSessionFolded",
    "prove_f5w24_with_nonce_store": "client_nonce",
}

def targets():
    with (here.parent / "coupling14/inventory.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if any(row[k] != "-" for k in ("AspisV2", "AspisV2Prover", "AspisV2Pool")):
                continue
            name = row["name"]
            if row["source"].endswith("local_payment_v2.rs"):
                prefix = wallet
            elif row["source"].endswith("f5w24_trace.rs"):
                prefix = trace
            else:
                prefix = prover + (sessions[name] + "." if name in sessions else "")
            yield name, prefix + name

names = dict(targets())
assert len(names) == 26
for name in ("locate", "find_input", "owner_matches", "output", "salts", "conserves",
             "root_and_path_24", "super_root_siblings_24", "live_matches", "transfer", "withdrawal"):
    names[name] = wallet + name
for name in ("pack_folded", "wallet_driver.run_callbacks", "deserialize_top_leaves",
             "deserialize_c1_packed", "deserialize_c2_packed", "deserialize_q1_packed"):
    names[name] = prover + name

lines = ["""import AspisV2Client.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
namespace AspisV2Client
"""]
table = ["item\tdeclaration\tline\tsmoke"]
checks = []
for name, path in names.items():
    hit, = re.finditer(r"^def\s+" + re.escape(path) + r"(?=\s)(.*?)(?=\n\n)", raw, re.M | re.S)
    binders, body = hit[1].split(":= do\n", 1)
    binders, typ = re.split(r"\s+:\s+(?=Result\b)", binders.strip(), maxsplit=1)
    args = re.findall(r"\(([\w«»]+)\s*:", binders)
    assert args and "_" not in args and not re.search(r"\bsorry\b", body), path
    call = path + " " + " ".join(args)
    theorem = "smoke_" + name.replace(".", "_")
    # Compare the actual declaration with its one-step expansion. No concrete
    # tree, field numeral or recurrence is evaluated by these equations.
    lines.append(f"""theorem {theorem}
  {binders} :
    {call} =
    (do
{indent(body, '    ')} : {typ.strip()}) := by
  rfl
""")
    checks.append(theorem)
    table.append(f"{name}\t{path}\t{raw.count(chr(10), 0, hit.start())+1}\t{theorem}")

# Four guard tests independently specify the early exits and returned mutable state.
for kind in ("c1", "c2", "folded"):
    theorem = "reversed_" + kind
    lines.append(f"""theorem {theorem}
    (ws : f5w24_prover.WorkerScratch24) (bytes : Slice Std.U8)
    (seed : Array Std.U8 32#usize) (lo hi : Std.Usize) (h : lo > hi) :
    f5w24_prover.{kind}_subtrees_range_24 ws bytes seed lo hi =
      ok (core.result.Result.Err verifier.Error.Semantic, ws) := by
  unfold f5w24_prover.{kind}_subtrees_range_24
  rw [ite_eq_left h]
""")
    checks.append(theorem)
lines.append("""theorem bad_sequence
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (snapshot : aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (pair : Array aspis_core.field.M31 10#usize)
    (h : (snapshot.sequence != snapshot.next_pair_index) = true) :
    aspis_statement.pool_v1.f5w24_trace.build_late_append_24 trace snapshot pair =
      ok (core.result.Result.Err (), trace) := by
  unfold aspis_statement.pool_v1.f5w24_trace.build_late_append_24
  rw [ite_eq_left h]
""")
checks.append("bad_sequence")
# The assumptions describe exactly one response at the external boundary.
lines.append("""open f5w24_prover in
theorem reservation_error
    (statement : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (large small : SharedLoPoints) (hash : Host) (seed : Array Std.U8 32#usize)
    (e : verifier.Error) (h : wallet_driver.reserve_seed seed = ok (core.result.Result.Err e)) :
    wallet_driver.prove_f5w24_attempt statement trace large small hash seed =
      ok (core.result.Result.Err e) := by
  rw [smoke_wallet_driver_prove_f5w24_attempt, h]
  simp only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

open f5w24_prover in
theorem reserved_serial
    (statement : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (large small : SharedLoPoints) (hash : Host) (seed : Array Std.U8 32#usize)
    (h : wallet_driver.reserve_seed seed = ok (core.result.Result.Ok none)) :
    wallet_driver.prove_f5w24_attempt statement trace large small hash seed =
      prove_f5w24_attempt Host.Insts.Aspis_coreDigestDigest32 statement trace large small hash seed := by
  rw [smoke_wallet_driver_prove_f5w24_attempt, h]
  simp only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
""")
checks.extend(["reservation_error", "reserved_serial"])
lines.append("end AspisV2Client\n")
lines.extend("#print axioms AspisV2Client." + name for name in checks)
out.write_text("\n".join(lines) + "\n")
Path("functions.tsv").write_text("\n".join(table) + "\n")
