"""Read the linked V2-PIN-5 b3replay records and emit balanced byte literals for Lean."""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'model4'))
from packet import blob

CHAIN_DIR = HERE.parent / 'b3replay'
TRANSFER = 'step2_transfer_A_to_R_C1'
WITHDRAWAL = 'step3_withdrawal_C1_to_C2'


def load_fixture(name):
    return (CHAIN_DIR / 'chain-fixtures' / name).read_bytes()


def generate():
    files = {}
    rows = (CHAIN_DIR / 'chain-fixtures.tsv').read_text().splitlines()[1:]
    for row in rows:
        rel, length, digest = row.split()
        name = Path(rel).name
        data = load_fixture(name)
        if len(data) != int(length) or hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(rel)
        files[name] = data
    if len(files) != 31:
        raise ValueError(f'Unexpected fixture manifest length: {len(files)}')
    for stem in (TRANSFER, WITHDRAWAL):
        proof = files[f'{stem}.proof.bin']
        if proof[:8] != b'ASPIS5F5':
            raise ValueError(f'Expected ASPIS5F5 proof magic in {stem}.proof.bin, got {proof[:8]!r}')
    deposit = json.loads(files['step1_deposit_A.json'])['opened_note_A']
    first = json.loads(files[TRANSFER+'.json'])
    second = json.loads(files[WITHDRAWAL+'.json'])
    change = first['opened_output_note_C1']
    end = second['opened_output_note_C2']
    for created, spent in [(deposit, first['opened_input_note_A']),
                           (change, second['opened_input_note_C1'])]:
        for field in ['commitment', 'owner_key', 'asset_id', 'salt', 'value']:
            if created[field] != spent[field]:
                raise ValueError('Broken link at '+field)
    if not (deposit['owner_key'] == change['owner_key'] == end['owner_key'] and
            deposit['asset_id'] == end['asset_id'] == 77 and
            (deposit['lane_id'], deposit['leaf_index']) == (0, 0) and
            first['fee_amount'] == second['fee_amount'] == 37 and
            (deposit['value'], first['opened_output_note_R']['value'], change['value'],
             second['withdrawal_amount'], end['value']) == (1000, 600, 363, 250, 76)):
        raise ValueError('Unexpected amounts or ownership')
    src = '''import Mathlib.Data.List.OfFn
noncomputable section
namespace V2Model.D1Route.Linked
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure Sized (α : Type) (n : ℕ) where
  data : List α
  size : data.length = n

abbrev Blob := Sized UInt8

def cat {α : Type} {m n : ℕ} (a : Sized α m) (b : Sized α n) : Sized α (m + n) :=
  ⟨a.data ++ b.data, by rw [List.length_append, a.size, b.size]⟩

def packed (n x : ℕ) : Blob n :=
  ⟨List.ofFn (fun i : Fin n => (x >>> (8 * i.val)).toUInt8), List.length_ofFn⟩
'''
    for prefix, stem in [('transfer', TRANSFER), ('withdrawal', WITHDRAWAL)]:
        for kind, length in [('statement', 2037), ('proof', 65372)]:
            data = files[f'{stem}.{kind}.bin']
            if len(data) != length:
                raise ValueError(stem)
            name = prefix + kind.title()
            src += f'def {name} : Blob {length} := {blob(data)}\n'
            src += f'#print axioms {name}\n'
    return src + 'end V2Model.D1Route.Linked\n'
