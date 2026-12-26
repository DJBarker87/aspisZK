"""Stage only the R13 wallet modules needed for the focused parity checks."""
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
v2 = here.parent
root = v2.parents[1]
work = Path(sys.argv[1])
work.mkdir(exist_ok=False)
manifest = (v2 / 'pin18/pin18-client-r12.sha256').read_text().splitlines()
changes = (v2 / 'pin20/pin20-client-r13.sha256').read_text()

def wallet(name):
    rel = 'v2-browser-wallet/src/' + name
    data = (root / rel).read_bytes()
    if name == 'local_payment_v2.rs':
        sys.path.insert(0,str(v2 / 'pin18'))
        from v2_pin6 import client_core
        data = client_core(data.decode()).encode()
    assert f'{sha256(data).hexdigest()}  {rel}' in manifest and rel not in changes
    return data.decode()

for m in ['keys', 'history', 'envelope', 'pq_address', 'received', 'note_format', 'scan_resolve']:
    name = m + '_v2.rs'
    src = wallet(name)
    if m not in ('history', 'scan_resolve'):
        src = src.split('#[cfg(test)]\nmod tests')[0]
    if m == 'envelope':
        for fn in ('encode_plaintext', 'decode_plaintext'):
            src = src.replace('fn '+fn+'(', 'pub(crate) fn '+fn+'(')
    (work / name).write_text(src)
(work / 'bip39_english.txt').write_text(wallet('bip39_english.txt'))
text = wallet('local_payment_v2.rs')
(work / 'local_payment_v2.rs').write_text(text[text.index('pub fn hex('):text.index('use aspis_r1_cost_probe::f5w24_prover::client_wallet as pure;')])
notice = (v2 / 'notices/notice.rs').read_text()
assert sha256(notice.encode()).hexdigest() == 'bfd187f150fa47836a497b477ee10b7a98ca5a52b787c9a5eeec26358646c7c8'
# Stop at the same point in seal, just before encapsulation.
binding = notice[notice.index('fn binding('):notice.index('pub fn issue(')]
token = notice[notice.index('let token = format!'):notice.index('let mut live')]
reader = notice[notice.index('    if !token.is_ascii()'):notice.index('    let (ss, ct)')]
(work / 'invoice.rs').write_text(binding + """
fn token(pool:&Handle, domain:&Handle, address:&str, handle:Handle, pk:XWingPublicKey) -> String {
""" + token.replace('&d.master().to_bytes(), &d.domain, &address', 'pool, domain, address') + """
    token
}
fn parse(token:&str,address:&str,pool:&Handle,domain:&Handle)->Result<(Handle,XWingPublicKey),String>{
""" + reader + """
    Ok((handle,pk))
}
""")
for f in ['parity.rs','rust.sh']:
    (work / f).write_bytes((here / f).read_bytes())
