#!/usr/bin/env python3
"""Status: target not yet established. Audit one new receipt; reuse unchanged rows."""
from pathlib import Path
import copy, hashlib, json, re, shutil

root = Path('docs/research/future-version')
rec = root / 'refine'
source = root / 'lean/refine/AspisStateSystemFundingGap10.lean'
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
status = dict(status='target not yet established',
    RuntimeAtomic6_status='named unadopted hypothesis with the owner; unused',
    poolSystemFundingOwner10_status='NEW UNADOPTED occurrence-local proposal; not assumed')
compiled = json.loads((rec / 'STATE-ROUND10-COMPILES.json').read_text())['attempts'][-1]
prior = json.loads((rec / 'VAULT-CONFIG-ROUND5-COMPILES.json').read_text())['attempts'][0]
allowed = set(re.findall(r"\b[A-Za-z_][\w.]*\b", ' '.join(re.findall(
    r'depends on axioms: \[(.*?)\]', prior['receipt']['stdout.log'], re.S))))

def validate(entry):
    assert entry['exit'] == 0
    assert entry['source_sha256'] == sha(source)
    assert entry['LEAN_PATH'] == entry['lean_path']
    assert entry['LEAN_PATH'].startswith('/home/') and '$' not in entry['LEAN_PATH']
    assert entry['LEAN_PATH'] in entry['command'] and entry['swaps'] == '0'
    output = entry['receipt_files']['stdout.log']
    assert not re.search(r'error(?:\(|:)', output) and 'sorryAx' not in output
    declarations = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", output, re.S)
    assert len(declarations) == 4
    assert {a.strip() for _, names in declarations for a in names.split(',')} <= allowed
    return declarations

plants = []
for name, change in [
    ('wrong-hash', lambda x: x.update(source_sha256='0' * 64)),
    ('nonzero-exit', lambda x: x.update(exit=1)),
    ('sorryAx', lambda x: x['receipt_files'].update({'stdout.log': 'sorryAx'})),
    ('nonliteral-LEAN_PATH', lambda x: x.update(LEAN_PATH='recorded lean_path_pool_bind.txt')),
    ('unknown-axiom', lambda x: x['receipt_files'].update({'stdout.log':
        x['receipt_files']['stdout.log'].replace('[propext,', '[unexpectedAxiom,')})),
]:
    bad = copy.deepcopy(compiled)
    change(bad)
    try:
        validate(bad)
    except AssertionError:
        plants.append(dict(plant=name, rejected=True))
    else:
        raise AssertionError(name)

declarations = validate(compiled)
output = compiled['receipt_files']['stdout.log']
(rec / 'STATE-ROUND10-CHECKS.md').write_text(
    '# STATE round 10 — exact compiler output\n\n'
    'Status: target not yet established. RuntimeAtomic6 is UNADOPTED, unused. '
    'poolSystemFundingOwner10 is a NEW UNADOPTED proposal, not assumed.\n\n'
    'Attempt: `' + compiled['attempt'] + '`.\n\n```text\n' + output + '```\n')
(rec / 'STATE-ROUND10-AXIOMS.json').write_text(json.dumps(dict(**status,
    module=source.stem, source_sha256=sha(source), attempt=compiled['attempt'],
    declarations=[dict(name=name, axioms=[a.strip() for a in names.split(',')])
        for name, names in declarations],
    new_axioms=[], comparison='Subset of VAULT-CONFIG-ROUND5-COMPILES.json successful System row output; no external discharge.',
    plants=plants), indent=2) + '\n')

system = root / 'lean/refine/contracts/RuntimeCpi_poolSystem.lean'
assert sha(system) == prior['source_sha256']
dependency_record = rec / 'VAULT-CONFIG-ROUND5-REUSE.json'
dependencies = json.loads(dependency_record.read_text())
for entry in dependencies['direct_imports']:
    path = root / 'lean/refine' / (entry['module'].replace('.', '/') + '.lean')
    assert sha(path) == entry['source_sha256']
(rec / 'STATE-ROUND10-REUSE.json').write_text(json.dumps(dict(**status,
    merged_future_version='622b7d4abac',
    unchanged_source=dict(file=str(system), source_sha256=sha(system), recompiled=False,
        receipt=dict(record='VAULT-CONFIG-ROUND5-COMPILES.json', attempt=prior['attempt'], exit=0),
        host_source='/home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RuntimeCpi_poolSystem.lean',
        host_object='/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x20/contracts/RuntimeCpi_poolSystem.olean',
        host_object_sha256='9ad8243f978f14e267b0e99ff96d9ef9ab53ab1176ab25be674c62bb4640ce15'),
    direct_imports_rechecked=dependencies['direct_imports'],
    transitive_receipt_record=str(dependency_record), transitive_receipt_record_sha256=sha(dependency_record),
    earlier_STATE_receipts='STATE-ROUND9-COMPILES.json and STATE-ROUND9-REUSE.json; no earlier STATE module recompiled',
    available_unused_token_projection='VAULT-CONFIG-ROUND4-COMPILES.json; contracts/RuntimeCpi_poolTokenTransferChecked.lean',
    validation='Local source hashes matched recorded receipt hashes; System host source and object hashes read over ssh. No full replay.'), indent=2) + '\n')

(rec / 'STATE-ROUND10-INPUTS.json').write_text(json.dumps(dict(**status,
    branch='aspis/state-20261117', merged_future_version='622b7d4abac',
    read_briefs=[dict(file=str(p), sha256=sha(p)) for p in
        [Path('/Users/dominic/aspis-lead-infra/prompts/state-' + str(i) + '.txt') for i in range(1, 10)]],
    new_source=dict(file=str(source), sha256=sha(source)),
    inspected_adopted_projection=dict(file=str(system), sha256=sha(system),
        finding='systemFields5 only constrains config target ownership; no funding-source System-owner success requirement'),
    new_trust_premises_assumed=[], proposed_row='AspisContracts.RuntimeCpi.poolSystemFundingOwner10',
    stop_condition_fired=True, wallet_actions=False, rust_or_emission_changes=False), indent=2) + '\n')

evidence = Path('evidence/aspis-extraction-20261112/state/round10')
evidence.mkdir(parents=True, exist_ok=True)
for script in ['compile.sh', 'collect.py']:
    shutil.copyfile(rec / ('STATE-ROUND10-' + script), evidence / ('round10-' + script))
print(json.dumps(dict(new_modules=1, plants=plants, new_axioms=[], source_sha256=sha(source))))
