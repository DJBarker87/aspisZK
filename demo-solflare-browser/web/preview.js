// Design preview only (?preview=1): replays a recorded/synthetic event timeline. No wallet, no RPC, no wasm.
// The events have exactly the shape the real worker posts, so the same progress view renders both.
const params = new URL(location.href).searchParams;
const speed = Number(params.get('speed')) > 0 ? Number(params.get('speed')) : 1;
let seed = 7;
const alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const fakeSig = () => Array.from({length:88}, () => alphabet[(seed = (seed * 1103515245 + 12345) & 0x7fffffff) % 58]).join('');

// Timeline builders: [milliseconds, event]. Shaped after the measured pass-10/11 runs
// (proof about 16 s; one allowance tx, open, 16 writes, verify, close, sweep).
function txRun(id, n, t, step = 330) {
  const out = [[t, {t:'plan', id, add:n}]], sigs = Array.from({length:n}, fakeSig);
  sigs.forEach((s, i) => out.push([t + 60 + i * 35, {t:'tx', id, sig:s, state:'prepared'}]));
  const sendAt = t + 60 + n * 35 + 100;
  sigs.forEach((s, i) => out.push([sendAt + i * 40, {t:'tx', id, sig:s, state:'sent'}]));
  const confAt = sendAt + n * 40 + 700;
  sigs.forEach((s, i) => out.push([confAt + i * step, {t:'tx', id, sig:s, state:'confirmed'}]));
  const finAt = confAt + n * step + 500;
  sigs.forEach((s, i) => out.push([finAt + i * 60, {t:'tx', id, sig:s, state:'finalized'}]));
  return [out, finAt + n * 60];
}
export function timeline(name, relayed = false) {
  const ev = []; const add = (list) => ev.push(...list);
  if (name === 'payment' || name === 'withdrawal') {
    ev.push([0, {t:'stage', id:'prove', state:'active'}]);
    ev.push([16200, {t:'stage', id:'prove', state:'done', seconds:16.2}]);
    let l, end;
    if (relayed) {ev.push([16300, {t:'stage', id:'request', state:'active'}]); ev.push([17200, {t:'stage', id:'request', state:'done'}]); end = 17300;}
    else {
    ev.push([16300, {t:'stage', id:'approve', state:'active', note:'Approve in wallet (preview)'}]);
    ev.push([19000, {t:'note', id:'approve', text:'Sending'}]);
    [l, end] = txRun('approve', 1, 19200, 400); add(l);}
    [l, end] = txRun('upload', 1, end + 200, 300); add(l);
    [l, end] = txRun('upload', 16, end + 100, 380); add(l);
    [l, end] = txRun('verify', 1, end + 200, 400); add(l);
    [l, end] = txRun('settle', 1, end + 200, 400); add(l);
    [l, end] = txRun('settle', 1, end + 100, 400); add(l);
    ev.push([end + 100, {t:'stage', id:'settle', state:'done'}]);
    ev.push([end + 200, {t:'stage', id:'balance', state:'active'}]);
    ev.push([end + 1000, {t:'stage', id:'balance', state:'done'}]);
    return [ev.sort((a, b) => a[0] - b[0]), end + 1100];
  }
  if (name === 'deposit') {
    ev.push([0, {t:'stage', id:'sign', state:'active', note:'Approve in wallet (preview)'}]);
    ev.push([2500, {t:'stage', id:'sign', state:'done'}]);
    const [l, end] = txRun('send', 1, 2600, 500); add(l);
    ev.push([end + 100, {t:'stage', id:'balance', state:'active'}], [end + 800, {t:'stage', id:'balance', state:'done'}]);
    return [ev.sort((a, b) => a[0] - b[0]), end + 900];
  }
  return [[[0, {t:'stage', id:'balance', state:'active'}], [1800, {t:'stage', id:'balance', state:'done'}]], 1900];
}

const bal = {main:0, pub:10000, contacts:{1:0, 2:0, 3:0, 4:0}};
const mkBalance = (value) => ({totals:[{asset:77, value:String(value)}], notes:value ? [{value, asset:77, slot:1000, spent:false, status:'unspent'}] : [], warnings:[], scan_seconds:.4, transactions:9, through_slot:1000});
const idxOf = v => Number(String(v).split(':')[1] || 0);
export async function playPreview(name, c) {
  if (c.busy) return; c.busy = true;
  const btn = c.$({identity:'#connect', deposit:'#deposit', payment:'#prove', scan:'#scan', withdrawal:'#withdraw', balance:'#scan'}[name]);
  btn.disabled = true; btn.setAttribute('aria-busy', 'true');
  const started = performance.now(), sleep = ms => new Promise(r => setTimeout(r, ms / speed));
  const profileTotal = () => {const i = idxOf(c.$('#scan-select').value); return i ? bal.contacts[i] ?? 0 : bal.main;};
  try {
    if (name === 'identity') {
      c.status.textContent = 'Connecting'; await sleep(600); c.status.textContent = '';
      c.setLimit('deposit', bal.pub); c.fillProfiles({destination:'7Hq3demoXyZ9destinationAcct4'}); c.setPublic(bal.pub);
      c.showBalance(mkBalance(bal.main)); c.after('identity'); return;
    }
    if (name === 'scan' || name === 'balance') {
      await sleep(700); const i = idxOf(c.$('#scan-select').value), v = i ? bal.contacts[i] ?? 0 : 0;
      c.showBalance(mkBalance(profileTotal())); c.after('scan', {value:v, commitment:'preview-' + i + '-' + v, status:v ? 'unspent' : undefined}); return;
    }
    const amount = c.amountOf(name), [tl, end] = timeline(name, c.relayed), t0 = performance.now();
    c.ui.begin(c.relayed && (name === 'payment' || name === 'withdrawal') ? name + 'Relayed' : name); c.view('progress');
    for (const [at, e] of tl) {
      const wait = at / speed - (performance.now() - t0); if (wait > 0) await new Promise(r => setTimeout(r, wait));
      c.ui.dispatch(e);
    }
    const wait = end / speed - (performance.now() - t0); if (wait > 0) await new Promise(r => setTimeout(r, wait));
    const seconds = (performance.now() - started) / 1000 * speed;
    if (name === 'deposit') {bal.main += amount; bal.pub -= amount; c.setPublic(bal.pub);}
    if (name === 'payment') {bal.main -= amount; const i = idxOf(c.$('#recipient-select').value); bal.contacts[i] = (bal.contacts[i] ?? 0) + amount;}
    if (name === 'withdrawal') {bal.main -= amount; bal.pub += amount; c.setPublic(bal.pub);}
    c.setLimit('deposit', bal.pub);
    await c.ui.finish({seconds, signatures: 1, amount: name === 'withdrawal' ? amount : undefined});
    c.showBalance(mkBalance(profileTotal())); c.after(name, {step_seconds: seconds, settlement: {destination:'7Hq3demoXyZ9destinationAcct4', balance_after: bal.pub}});
  } finally {c.busy = false; btn.removeAttribute('aria-busy'); btn.disabled = name === 'deposit' || name === 'payment' || name === 'withdrawal' ? false : btn.disabled;}
}
