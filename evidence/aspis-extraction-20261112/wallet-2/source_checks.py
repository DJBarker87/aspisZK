#!/usr/bin/env python3
"""Status: target not yet established. Source/document probes, not semantic proofs.
Each predicate is shown to reject a planted input, then accept the actual source.
Compiled mutations and runtime byte audits are recorded separately.
"""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parents[3];crate=root/'crates/aspis-wallet'
spend=(crate/'src/spend.rs').read_text().split('#[cfg(test)]')[0]
readme=' '.join((crate/'README.md').read_text().lower().split())
notes=(crate/'src/notes.rs').read_text().split('#[cfg(test)]')[0]
checks=[]
def check(name,actual,mutant,predicate,scope):
    assert not predicate(mutant),(name,'plant did not FIRE')
    assert predicate(actual),(name,'real did not PASS')
    checks.append(dict(item=name,plant='FIRE',real='PASS',scope=scope,source_sha256=hashlib.sha256(actual.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
entry='RealR1_client::prove_for_publication_os'
def os_entry(s):return s.count(entry)==1 and 'prove_for_publication_durable' not in s and 'deterministic_provider' not in s
check('E3/R1-one-OS-entry',spend,spend.replace(entry,'RealR1_client::deterministic_provider'),os_entry,'source-call selection only; actual OS entry exercised by local proofs and nonce-refusal test')
def excluded(s):return all(x in s for x in ['storage at rest','device compromise','side channels','recipient-side disclosure','k8 exclusions'])
check('K8-named-exclusions',readme,readme.replace('device compromise','device security established'),excluded,'documentation declaration only; no storage/compromise guarantee')
def ledger_clauses(s):return all(x in s for x in ['exactly one','per device','symlink','redirect','truncate/remove','older backup','exclusive lock','path stability'])
check('E2-environment-disclosure',readme,readme.replace('older backup','arbitrary backup'),ledger_clauses,'operational clauses documented; runtime environment assumptions are not discharged')
def no_lane_filter(s):return 'pool_v1_pair_forest_deposit_lane_v1' not in s and 'pool_v1_pair_forest_output_lane_v1' not in s and 'lane_selector' not in s
check('K3/C3-no-selector',notes,notes+'\nfn lane_selector() {}\n',no_lane_filter,'source-name probe; semantic lane-filter plants are in plants-18')
pinned=['programs','crates/aspis-prover','crates/aspis-statement','crates/aspis-r1-cost-probe','Cargo.toml','Cargo.lock']
diff=subprocess.check_output(['git','diff','--name-only','ea976ef67b6','--',*pinned],cwd=root,text=True)
assert not diff
checks.append(dict(item='G-ONCHAIN/G-PROVER-source-boundary',real='PASS',changed_paths=[],base='ea976ef67b607cd4895de3663cc24d4e05965f87',scope='git source/tree boundary; ELF hashes audited independently'))
result=dict(status='target not yet established',revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),checks=checks)
out=pathlib.Path(sys.argv[1]);out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
