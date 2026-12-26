"""Add a single extraction root to a scratch copy of the folded source."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve()
assert tree != Path(__file__).resolve().parents[3]
path = tree / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
with path.open("a") as f:
    f.write("""
pub fn client_worker_root() -> Result<WorkerScratch24, Error> {
    WorkerScratch24::new()
}
""")
