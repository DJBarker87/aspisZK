"""Pin the Rust inputs used by a larger-domain benchmark."""
from hashlib import sha256
from pathlib import Path
import sys
probe=Path('crates/aspis-r1-cost-probe/src')
files=[probe/(s+'.rs') for s in ['candidate','compact','fast_domain','host_commitment','multiproof','one_tx','prover','r1_semantic','sampler','transcript','verifier','weights']]
files += [Path('crates/aspis-core/src')/s for s in ['field/wide_exact.rs','r0/domain.rs','r0/mod.rs']]
files += [Path('programs/r1-cost-probe/src/lib.rs')]
for name in sorted(files):
    print(sha256(name.read_bytes()).hexdigest(),name,sep='  ')
