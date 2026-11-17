#!/usr/bin/env python3
"""Status: target not yet established.
Narrow source-shape probes, not semantic conformance or extraction evidence.
Each probe first rejects a planted source edit, then accepts the recorded source.
"""
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parents[3]
WALLET = ROOT / 'crates/aspis-wallet'

def read(name):
    return (WALLET / 'src' / name).read_text()

rules = [
    ('K1', 'notes.rs', 'let nullifier_key = sample_digest(rng)?;',
     'let nullifier_key = [M31(0); 8];'),
    ('K2', 'notes.rs', '& 0x7fff_ffff', '& 0x3fff_ffff'),
    ('K4', 'notes.rs', 'let owner = derive_owner_key(&nullifier_key);',
     'let owner = nullifier_key;'),
    ('K6', 'notes.rs', 'encrypt_note_v1(&mut rng, recipient, context, opening)',
     'clear_note_payload(opening)'),
    ('K7', 'lib.rs', 'getrandom::fill(bytes).map_err(|_| Error::Failed)',
     'getrandom::fill(bytes).or_else(|_| deterministic_fill(bytes))'),
    ('B1', 'terminal.rs', 'encode_pair_forest_terminal_instruction_data_v1(&body, hints)',
     'body.to_vec()'),
    ('B2', 'terminal.rs', 'pool_v1_pair_forest_terminal_bump_hints_v1(',
     'noncanonical_bumps('),
    ('R1/E3', 'spend.rs', 'RealR1_client::prove_for_publication_os(',
     'RealR1_client::prove_for_publication_in('),
    ('P1', 'spend.rs', 'charge_call(&mut self.remaining_calls)?;',
     'self.remaining_calls = u32::MAX;'),
    ('P2', 'spend.rs', 'request: PoolV1PairForestTerminalRequestV1,',
     'pub request: PoolV1PairForestTerminalRequestV1,'),
    ('C1', 'notes.rs', 'value == 0 || value >= VALUE_LIMIT',
     'value >= VALUE_LIMIT'),
    ('C2', 'notes.rs', 'if accepted_commitment(&commitment) {',
     'if true {'),
]
results = []
for item, file, required, planted in rules:
    source = read(file)
    def check(text):
        return required in text if planted in required else (required in text and planted not in text)
    assert required in source, (item, 'stale probe')
    mutant = source.replace(required, planted)
    assert not check(mutant), (item, 'plant escaped')
    assert check(source), (item, 'source failed')
    results.append(dict(item=item, probe='source shape only', plant='FIRE', real='PASS'))

source = read('spend.rs')
artifact = source.split('pub struct ProofArtifact {',1)[1].split('\n}',1)[0]
def projection_check(text):
    return all(x not in text for x in ['audit:', 'attempts:', 'keys:', 'selected_account_index:'])
assert not projection_check(artifact + '\n keys: [[u8;32];8],')
assert projection_check(artifact)
results.append(dict(item='K5/B3/E1\u2032',probe='artifact fields only',plant='FIRE',real='PASS'))
notes = read('notes.rs')
def no_selection(text):
    return 'select_lane(' not in text and 'pool_v1_pair_forest_deposit_lane_v1' not in text
assert not no_selection(notes + '\nselect_lane(note);')
assert no_selection(notes)
results.append(dict(item='K3/C3',probe='named lane-selector exclusion only',plant='FIRE',real='PASS'))
print(json.dumps({'status':'target not yet established','results':results},indent=2))

original = (ROOT / 'crates/aspis-pool-wallet-v1/src/lib.rs').read_text()
body = original[original.index('use aspis_core::field'):]
reused = read('envelope.rs').split('\n\n',1)[1]
assert reused.split('#[cfg(test)]',1)[0] == body.split('#[cfg(test)]',1)[0], 'envelope production provenance changed'
