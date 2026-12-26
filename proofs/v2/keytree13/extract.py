"""Emit wallet-only Rust from the versioned wallet sources into a fresh directory."""
from pathlib import Path
from hashlib import sha256
import re
import sys

v2 = Path(__file__).resolve().parent.parent
root = v2.parent.parent
out = Path(sys.argv[1])
out.mkdir(exist_ok=False)
def source(rel, manifest, prefix=root):
    text = (prefix / rel).read_bytes()
    assert f'{sha256(text).hexdigest()}  {rel}' in (v2 / manifest).read_text().splitlines()
    return text.decode()

def wallet(name):
    rel = 'v2-browser-wallet/src/' + name + '.rs'
    text = source(rel, 'pin16/folded-client.sha256')
    assert text == source(rel, 'pin18/pin18-client-r12.sha256')
    assert rel not in (v2 / 'pin20/pin20-client-r13.sha256').read_text()
    return text

keys, note, history = map(wallet, ('keys_v2', 'note_format_v2', 'history_v2'))
cli = source('docs/v2-128/cli-wallet/src/main.rs', 'pin20/pin20-client-r13.sha256', v2/'pin20/files')

def cut(s, first, last):
    start = s.index(first)
    return s[start:s.index(last, start)]

def crate(name, body):
    d = out / name
    d.mkdir()
    (d/'Cargo.toml').write_text(f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n[lib]\npath="lib.rs"\n[workspace]\n')
    (d/'Cargo.lock').write_text(f'version = 4\n[[package]]\nname = "{name}"\nversion = "0.1.0"\n')
    (d/'lib.rs').write_text(body)

planner = cut(cli, 'struct SplitPart {', 'fn random_below') + cut(cli,'fn plan_split(', '/// Spendable notes as')
planner = planner.replace('fn plan_split(', 'pub fn plan_split(').replace('&mut dyn FnMut','&mut impl FnMut')
# Aeneas does not accept a return in the selection loop.
planner = planner.replace('for j in 0..k {','let mut failed = None;\n    for j in 0..k {').replace(
    'return Err("internal: no candidate note".into());',
    'failed = Some("internal: no candidate note".into()); break;').replace(
    'below(cands.len())?', 'match below(cands.len()) { Ok(i) => i, Err(e) => {failed = Some(e); break;} }').replace(
    'if remainder == 0', 'if let Some(e) = failed { return Err(e); }\n    if remainder == 0')
import plan
crate('planner', plan.lower(planner, cut))

# Specialise the TreeV1 arm. Give each distinct HKDF call a typed interface.
# The Lean instance supplies the byte labels and interprets these calls.
domains = dict(re.findall(r'pub const (\w+): &\[u8\] = b"([^"]+)";', keys))
for name, suffix in zip(('KEYTREE_SALT','VIEW_SALT','INFO_SPEND','INFO_VIEW','INFO_XWING',
                         'INFO_CHANGE_ENVELOPE','INFO_NK_ADDR','INFO_NK_CHG','INFO_SPENT_TAG'),
                        ('',':view-salt',':spend',':view',':xwing',':change-envelope',
                         ':nk-addr',':nk-chg',':spent-tag'), strict=True):
    assert domains[name] == 'aspis:v2:keytree:v1' + suffix
assert 'pub const MAX_ADDRESS_INDEX: u32 = 1 << 20;' in keys
assert 'pub const ISSUE_BASE: u32 = 1 << 16;' in keys
assert 'pub const IVK_DEFAULT_ISSUE: u32 = 64;' in keys
def method(name):
    return cut(keys, 'fn '+name+'(', '\n    }')
def arm(name):
    return cut(method(name), 'KeyScheme::TreeV1 => {','\n            }').split('{',1)[1]
def lower(s):
    s = re.sub(r'Hkdf::<Sha256>::new\(Some\((\w+)\), &(?:\*)?([\w.]+)\)',r'O::\1(\2)',s)
    s = re.sub(r'hk_expand\(&([\w.()]+), &\[(\w+)\]\)',r'O::\2(\1)',s)
    return (s.replace('hk_expand(&p, &[INFO_NK_ADDR, &d.to_le_bytes()])','O::INFO_NK_ADDR(p, d)')
            .replace('hk_expand(&p, &[INFO_NK_CHG, &sb])','O::INFO_NK_CHG(p, sb)')
            .replace('encode_digest24_canonical(change_salt)','change_salt')
            .replace('self.master','master').replace('self.prk_spend()', 'prk_spend::<K,D,O>(master)')
            .replace('self.prk_view()', 'prk_view::<K,D,O>(master)')
            .replace('derive_identity_key_24(&seed)', 'O::identity(seed)')
            .replace('(XWingDecapsulationKey::from_seed(*xs), ChangeNoteKey::from_bytes(*ck))','(xs, ck)'))
body = """#![allow(non_snake_case)]
pub trait Ops<K,D> {
    fn KEYTREE_SALT(x:K)->K;
    fn VIEW_SALT(x:K)->K;
    fn INFO_SPEND(x:K)->K;
    fn INFO_VIEW(x:K)->K;
    fn INFO_XWING(x:K)->K;
    fn INFO_CHANGE_ENVELOPE(x:K)->K;
    fn INFO_NK_ADDR(x:K,d:u32)->K;
    fn INFO_NK_CHG(x:K,salt:D)->K;
    fn INFO_SPENT_TAG(x:K)->K;
    fn identity(x:K)->D;
    fn owner(x:D)->D;
}
"""
for name, args, result, expr in [
        ('prk_spend','','K','let root =' + method('prk_spend').split('        let root =')[1]),
        ('prk_view','','K',method('prk_view').split('{',1)[1]),
        ('viewing_keys','','(K,K)',arm('viewing_keys')),
        ('nk_addr',',d:u32','Option<D>',cut(method('nk_addr'),'if d >=','match self.scheme')
         .replace('MAX_ADDRESS_INDEX','1048576').replace('Err(KeysError::AddressIndexTooLarge)','None')
         + arm('nk_addr').replace('Ok(','Some(')),
        ('nk_chg',',change_salt:D','D',arm('nk_chg')),
        ('tag_key','','K',method('tag_key').split('{',1)[1]),
        ('owner_addr',',d:u32','Option<D>',method('owner_addr').split('{',1)[1].replace(
            'self.nk_addr(d)?','nk_addr::<K,D,O>(master,d)?').replace(
            'Ok(encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk)))','Some(O::owner(nk))')),
        ('owner_issue',',k:u32','Option<D>',method('owner_issue').split('{',1)[1].replace(
            'self.owner_addr(ISSUE_BASE','owner_addr::<K,D,O>(master,65536u32').replace(
            '.ok_or(KeysError::AddressIndexTooLarge)',''))]:
    body += f'pub fn {name}<K:Copy,D,O:Ops<K,D>>(master:K{args})->{result} {{\n    {lower(expr).strip()}\n}}\n'
crate('tree', body)

sampler = cut(note, 'fn identity_block_24', '/// Derive the width-24 spending (`nullifier_key`) deterministically from a 32-byte account seed.')
crate('sampler', """pub trait Digest32: Copy {fn digest(self, input:&[&[u8]])->[u8;32];}
#[derive(Clone,Copy)]
pub struct M31(pub u32);
impl M31 {pub const ZERO: Self = M31(0);}
pub type Digest24 = [M31;10];
const P:u32 = 2147483647;
""" + re.search(r'const IDENTITY_KEY_24_DOMAIN: .*;', note)[0]+'\n'+sampler.replace('block.zeroize();',''))

import history as records
crate('records', records.lower(keys, history, cut))

adapter = """
pub fn run(notes:&super::Notes, amount:u32, fee:u32,
    choose:&mut impl FnMut(usize)->Result<usize,String>)->super::Plan {
    plan_split(notes,amount,fee,choose).map(|o| o.map(|v|
        v.into_iter().map(|p| (p.note_cm,p.note_value,p.amount)).collect()))
}
"""
original = cut(cli,'struct SplitPart {','fn random_below') + cut(cli,'fn plan_split(','/// Spendable notes as')
(out/'compare.rs').write_text('mod source {\n'+original+adapter+'}\nmod indexed {\n'
    +(out/'planner/lib.rs').read_text()+adapter+'}\n'+Path(__file__).with_name('parity.rs').read_text())

import view
crate('view', view.lower(keys, cut))
