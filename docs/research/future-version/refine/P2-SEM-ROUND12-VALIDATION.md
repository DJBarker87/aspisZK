# Round 12 focused validation

| Target | Successful attempt | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---|---:|---:|
| AspisDigSourceAlignment | P2-SEM-r12-alignment-1 | 0 | 0:09.98 | 4491964 | 0 |
| AspisDigSourceRho | P2-SEM-r12-rho-2 | 0 | 0:05.07 | 4472624 | 0 |
| AspisSemanticSourcePublic | P2-SEM-r12-public-2 | 0 | 0:05.55 | 4527672 | 0 |
| AspisSemanticHsem | P2-SEM-r12-hsem-1 | 0 | 0:04.39 | 4517704 | 0 |
| AspisSemanticDigestFact | P2-SEM-r12-digestfact-1 | 0 | 0:03.41 | 4524224 | 0 |
| AspisSemanticHsemDigest | P2-SEM-r12-hsemdigest-1 | 0 | 0:03.07 | 4525692 | 0 |
| AspisDigSourceRelation | P2-SEM-r12-relation-final-1 | 0 | 0:05.14 | 4496104 | 0 |
| AspisSemanticSourceClaims | P2-SEM-r12-claims-final-1 | 0 | 0:06.13 | 4491252 | 0 |
| AspisSemanticSourceFinish | P2-SEM-r12-finish-final-1 | 0 | 0:05.83 | 4531748 | 0 |
| AspisSemanticSourceTerminal | P2-SEM-r12-terminal-final-1 | 0 | 0:06.04 | 4528548 | 0 |
| AspisSemanticSourceEquation | P2-SEM-r12-equation-final-1 | 0 | 0:03.87 | 4519092 | 0 |
| AspisSemanticRound12Audit | P2-SEM-r12-audit-1 | 0 | 0:04.29 | 4519544 | 0 |

COMPILES.json records every exact command, source hash, launch revision, LEAN_PATH, wall/RSS/swap/cgroup limits, stdout and failed attempt. Only final-source exit-zero entries without sorryAx are accepted. DEPENDENCIES.json records reused source/object hashes. The focused final audit imports the new modules and prints their complete hypothesis/axioms lists once. No full frozen-manifest, package-wide, runtime or SBF replay is claimed.
