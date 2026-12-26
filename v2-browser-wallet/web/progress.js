// Staged progress view. Every visual change is driven by an event passed to dispatch();
// nothing here advances on a timer except the elapsed-seconds clock of the running stage.
//
// Event vocabulary (posted by flow-worker.js / rpc_bridge.js, or replayed by preview.js):
//   {t:'stage', id, state:'active'|'done'|'error', seconds?, note?}
//   {t:'plan',  id, add}                       add transaction slots to a stage (n is real)
//   {t:'tx',    id, sig, state:'prepared'|'sent'|'confirmed'|'finalized'}
//   {t:'note',  id, text}
// The stage list is data (FLOWS); the relayer flow reuses the same stages by omitting 'approve'.
const S = {
  prove:   {id:'prove',   label:'Proving', done:'Proved', hint:'usually ~16 s'},
  approve: {id:'approve', label:'Approve in wallet', done:'Approved', auto:true},
  upload:  {id:'upload',  label:'Uploading', done:'Uploaded'},
  verify:  {id:'verify',  label:'Verifying', done:'Verified', auto:true},
  request: {id:'request', label:'Request sent', done:'Request sent', auto:false},
  settle:  {id:'settle',  label:'Settling', done:'Settled'},
  balance: {id:'balance', label:'Scanning', done:'Updated'},
  sign:    {id:'sign',    label:'Approve in wallet', done:'Approved'},
  send:    {id:'send',    label:'Shielding', done:'Shielded', auto:true},
};
const over = (s, o) => ({...s, ...o});
export const FLOWS = {
  payment:    {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool',
               stages:[S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},
  withdrawal: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet',
               stages:[S.prove, S.approve, S.upload, S.verify, S.settle, S.balance]},
  deposit:    {title:'Shield funds', doneTitle:'Shielded', scene:'deposit', motion:'in', sink:'Pool', dest:'Wallet', stages:[S.sign, S.send, S.balance]},
  scan:       {title:'Receive', doneTitle:'Received', stages:[S.balance]},
  balance:    {title:'Balance', doneTitle:'Updated', stages:[S.balance]},
  // Relayer flow (planned): the page sends request + proof + carrier to the relayer and signs nothing for the payment.
  // Same stages, no wallet approval; the relayer's events are fed to dispatch() unchanged.
paymentRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'inside', sink:'Pool', relayed:true,
               stages:[S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},
  withdrawalRelayed: {title:'Pay', doneTitle:'Proof verified', scene:'proof', motion:'out', sink:'Pool', dest:'Wallet', relayed:true,
               stages:[S.prove, S.request, over(S.upload,{label:'Relayer uploading'}), over(S.verify,{auto:false}), over(S.settle,{label:'Settled',done:'Settled'}), S.balance]},
};
const GROUPS = {
  proof: [{label:'Securing on your device', stages:['prove']}, {label:'Sending', stages:['request','approve','upload']}, {label:'Confirmed by Solana', stages:['verify','settle']}],
  deposit: [{label:'Approve in wallet', stages:['sign']}, {label:'Confirmed by Solana', stages:['send']}],
};
// Proving progress is time-based: the prover sends no events while it runs. The bar rises with elapsed time towards 95%,
// reaching about 82% at the expected proving time, and jumps to full when the worker reports that the proof is done.
// The expected time starts at PROVE_SECONDS (two local runs, 1 Dec 2026, headless Chromium, release-quick wasm) and is
// replaced by this device's last measured proving time in the same page session.
export const PROVE_SECONDS = 16;
let proveSeconds = PROVE_SECONDS;
export function proveFraction(elapsedSeconds, expectedSeconds = proveSeconds) {
  return 0.95 * (1 - Math.exp(-elapsedSeconds / (expectedSeconds / 2)));
}
const RANK = {queued:0, prepared:1, sent:2, confirmed:3, finalized:4};
const SVG = 'http://www.w3.org/2000/svg';
const SHIELD = 'M60 6 L108 24 V66 C108 98 88 120 60 130 C32 120 12 98 12 66 V24 Z';
const SHIELD_IN = 'M60 17 L98 31 V66 C98 92 82 110 60 119 C38 110 22 92 22 66 V31 Z';
const el = (tag, cls, html) => {const e = document.createElement(tag); if (cls) e.className = cls; if (html !== undefined) e.innerHTML = html; return e;};
const short = s => s.length > 14 ? `${s.slice(0,6)}…${s.slice(-6)}` : s;

export function explorerUrl(sig, cluster) {
  const host = (() => {try {return new URL(cluster.endpoint).hostname;} catch {return '';}})();
  const local = ['localhost','127.0.0.1','::1','[::1]'].includes(host);
  return local
    ? `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encodeURIComponent(cluster.endpoint)}`
    : `https://explorer.solana.com/tx/${sig}?cluster=${cluster.name || 'devnet'}`;
}

export function createProgress(root, opts = {}) {
  const reduce = () => matchMedia('(prefers-reduced-motion: reduce)').matches;
  const preview = !!opts.preview;
  let flowKey = '', cluster = {endpoint:'', name:'devnet'}, flow = null, rows = new Map(), ticker = 0, begun = 0, scene = null, groups = [];
  window.uiLog = [];
  root.innerHTML = `<div class="pg-head"><div><h2 class="pg-title"></h2><p class="pg-sub"></p></div><span class="pg-clock" aria-hidden="true"></span></div>
  <div class="scene" hidden></div><ol class="groups"></ol><ol class="stages"></ol><p class="pg-foot"></p>`;
  const $ = s => root.querySelector(s);

  // ---- the shield scene (upload blocks, verifier flash, shot into the pool) ----
  function buildScene(def) {
    const host = $('.scene'); host.hidden = false;
    host.dataset.kind = def.scene;
    host.innerHTML = `<div class="dest" ${def.dest ? '' : 'hidden'}><span class="dest-name">${def.dest || ''}</span><b class="dest-amt"></b></div><div class="tray" aria-hidden="true"></div>
    <div class="shield-wrap" data-phase="forge">
      <svg class="shield" viewBox="0 0 120 136" role="img" aria-label="Aspis shield">
        <defs><clipPath id="sh-clip"><path d="${SHIELD}"/></clipPath>
        <linearGradient id="sh-sweep" x1="0" x2="1"><stop offset="0" stop-color="var(--accent)" stop-opacity="0"/><stop offset=".5" stop-color="#fff" stop-opacity=".9"/><stop offset="1" stop-color="var(--accent)" stop-opacity="0"/></linearGradient></defs>
        <path class="sh-body" d="${SHIELD}"/>
        <g clip-path="url(#sh-clip)"><rect class="sh-fill" x="0" y="0" width="120" height="136"/><rect class="sh-sweep" x="-60" y="0" width="60" height="136" fill="url(#sh-sweep)"/></g>
        <path class="sh-rim" d="${SHIELD_IN}"/>
        <g class="sh-boss"><circle cx="60" cy="68" r="15"/><circle cx="60" cy="68" r="5"/><path d="M60 53V83M45 68H75M49.5 57.5L70.5 78.5M70.5 57.5L49.5 78.5"/></g>
        <path class="sh-edge" d="${SHIELD}"/>
      </svg>
    </div>
    <div class="sh-label"><b></b><span></span></div>
    <div class="pool">
      <svg viewBox="0 0 240 64" aria-hidden="true"><ellipse class="rip r1" cx="120" cy="30" rx="30" ry="7"/><ellipse class="rip r2" cx="120" cy="30" rx="30" ry="7"/><ellipse class="rip r3" cx="120" cy="30" rx="30" ry="7"/>
      <path class="basin" d="M14 22 C14 50 54 60 120 60 C186 60 226 50 226 22 Z"/><ellipse class="surface" cx="120" cy="22" rx="106" ry="14"/></svg>
      <span class="pool-name">${def.sink || 'Pool'}</span></div>`;
    scene = {host, tray:host.querySelector('.tray'), wrap:host.querySelector('.shield-wrap'), fill:def.scene === 'deposit' ? null : host.querySelector('.sh-fill'), blocks:[], arrived:0, n:0,
      big:host.querySelector('.sh-label b'), small:host.querySelector('.sh-label span'), pool:host.querySelector('.pool'), dest:host.querySelector('.dest')};
    if (def.scene === 'deposit') host.querySelector('.shield-wrap').hidden = true; else setFill(0);
    scenePhase('forge'); label('', '');
  }
  const scenePhase = p => {if (scene) {scene.wrap.dataset.phase = p; scene.host.dataset.phase = p;}};
  const label = (b, s) => {if (scene) {scene.big.textContent = b; scene.small.textContent = s;}};
  function setFill(f) {if (scene && scene.fill) scene.fill.style.transform = `translateY(${(1 - Math.max(0, Math.min(1, f))) * 136}px)`;}
  function sceneAddBlocks(add) {
    for (let i = 0; i < add; i++) {const b = el('span', 'blk'); scene.tray.append(b); scene.blocks.push({el:b, arrived:false, sig:null});}
    scene.n = scene.blocks.length;
    label(`0/${scene.n}`, '');
  }
  function blockArrive(sig) {
    if (!scene) return;
    const b = scene.blocks.find(x => x.sig === sig); if (!b || b.arrived) return;
    b.arrived = true; scene.arrived++;
    const from = b.el.getBoundingClientRect(), to = scene.wrap.querySelector('.sh-boss').getBoundingClientRect();
    b.el.classList.add('gone');
    if (!reduce() && from.width) {
      const ghost = el('span', 'blk flying'); ghost.style.cssText = `position:fixed;left:${from.left}px;top:${from.top}px;width:${from.width}px;height:${from.height}px;margin:0`;
      document.body.append(ghost);
      const dx = to.left + to.width / 2 - from.left - from.width / 2, dy = to.top + to.height / 2 - from.top - from.height / 2;
      ghost.animate([{transform:'translate(0,0) scale(1)', opacity:1}, {transform:`translate(${dx * .55}px,${dy * .35 - 14}px) scale(1.25)`, opacity:1, offset:.45},
        {transform:`translate(${dx}px,${dy}px) scale(.35)`, opacity:.2}], {duration:520, easing:'cubic-bezier(.5,0,.7,.4)'}).finished.then(() => {ghost.remove(); thump();}, () => ghost.remove());
    } else thump();
    function thump() {
      setFill(scene.arrived / scene.n); label(`${scene.arrived}/${scene.n}`, '');
      if (!reduce()) scene.wrap.animate([{transform:'scale(1)'}, {transform:'scale(1.04)'}, {transform:'scale(1)'}], {duration:200});
    }
  }
  // Orb travelling between page rectangles, one leg per point pair. Direction comes from the flow's motion field.
  const centre = e => {const r = e.getBoundingClientRect(); return [r.left + r.width / 2, r.top + r.height / 2];};
  function travel(points, ms) {
    if (reduce()) return Promise.resolve();
    const o = el('span', 'orb2'); document.body.append(o);
    const frames = points.map((p, i) => ({transform: `translate(${p[0] - 11}px,${p[1] - 11}px) scale(${i === 0 || i === points.length - 1 ? .7 : 1.25})`, opacity: i === points.length - 1 ? .2 : 1, offset: i / (points.length - 1)}));
    return o.animate(frames, {duration: ms, easing: 'cubic-bezier(.45,0,.55,1)', fill: 'forwards'}).finished.then(() => o.remove(), () => o.remove());
  }
  function ripple() {
    scene.pool.classList.remove('ripple'); void scene.pool.offsetWidth; scene.pool.classList.add('ripple');
    return new Promise(r => setTimeout(r, reduce() ? 0 : 700));
  }
  async function fireMotion(info) {
    if (!scene) return;
    const m = flow.motion, sh = centre(scene.wrap), pool = centre(scene.pool.querySelector('.surface')), dest = scene.dest.hidden ? null : centre(scene.dest);
    if (m === 'in' && dest) {                       // deposit: wallet to pool, one transfer, no proof
      scenePhase('landed'); await travel([dest, [dest[0], (dest[1] + pool[1]) / 2], pool], 800); await ripple();
    } else if (m === 'out' && dest) {               // withdrawal: leaves the pool, rises through the shield, reaches the wallet
      scenePhase('shoot'); label('', '');
      await travel([pool, sh, [sh[0] + (dest[0] - sh[0]) * .5, sh[1] - 30], dest], 1100);
      scenePhase('landed'); scene.dest.classList.add('arrived'); if (info.amount !== undefined) scene.dest.querySelector('.dest-amt').textContent = info.amountText !== undefined ? '+' + info.amountText : '+' + Number(info.amount).toLocaleString();
      await new Promise(r => setTimeout(r, reduce() ? 0 : 500));
    } else {                                        // private payment: shield to pool, stays inside the pool
      scenePhase('shoot'); label('', ''); await travel([sh, [sh[0], (sh[1] + pool[1]) / 2], pool], 700); scenePhase('landed'); await ripple();
    }
  }

  // ---- stage rows ----
  function build(key) {
    flow = FLOWS[key]; flowKey = key; rows = new Map(); scene = null; begun = performance.now(); window.uiLog = [];
    $('.pg-title').textContent = flow.title; $('.pg-sub').textContent = ''; $('.pg-foot').textContent = '';
    $('.scene').hidden = true; $('.scene').innerHTML = '';
    root.dataset.state = 'running'; root.dataset.flow = key; root.hidden = false;
    if (flow.scene) buildScene(flow);
    root.scrollIntoView({behavior: reduce() ? 'auto' : 'smooth', block: 'start'});
    const gl = $('.groups'); gl.replaceChildren(); groups = (GROUPS[flow.scene === 'deposit' ? 'deposit' : flow.scene === 'proof' ? 'proof' : ''] || []).map(g => {
      const li = el('li', 'st gr'); li.dataset.state = 'pending';
      li.innerHTML = `<span class="node"><svg viewBox="0 0 28 28" aria-hidden="true"><circle class="n-ring" cx="14" cy="14" r="10"/><circle class="n-arc" cx="14" cy="14" r="10"/><path class="n-tick" d="M9 14.5l3.6 3.6L19.5 10.5"/><path class="n-x" d="M10 10l8 8M18 10l-8 8"/></svg></span><div class="body"><div class="head"><span class="lbl">${g.label}</span><span class="meta"></span></div><p class="sub"></p>${g.stages.includes('prove') ? '<div class="pbar"><i></i></div>' : ''}</div>`;
      gl.append(li); return {...g, el: li};
    });
    root.dataset.grouped = groups.length ? '1' : '';
    let ol = $('.stages'); if (!ol) {ol = el('ol', 'stages'); $('.groups').after(ol);}   // the receipt takes the stage list; make a fresh one
    ol.replaceChildren();
    flow.stages.forEach(def => {
      const li = el('li', 'st'); li.dataset.state = 'pending'; li.dataset.id = def.id;
      li.innerHTML = `<span class="node"><svg viewBox="0 0 28 28" aria-hidden="true"><circle class="n-ring" cx="14" cy="14" r="10"/><circle class="n-arc" cx="14" cy="14" r="10"/><path class="n-tick" d="M9 14.5l3.6 3.6L19.5 10.5"/><path class="n-x" d="M10 10l8 8M18 10l-8 8"/></svg></span>
      <div class="body"><div class="head"><span class="lbl"></span><span class="meta"></span></div><p class="sub"></p>
      <div class="detail"><div class="indet"><i></i></div><div class="cells"></div>
      <a class="latest" hidden></a><details class="sigs" hidden><summary></summary><ol></ol></details></div></div>`;
      ol.append(li);
      const r = {id:def.id, def, el:li, state:'pending', t0:0, t1:0, total:0, cells:[], bySig:new Map(), fin:0, note:''};
      rows.set(def.id, r); paint(r);
    });
    clearInterval(ticker); ticker = setInterval(tick, 100); tick();
    updateHead();
  }
  function paint(r) {
    const e = r.el; e.dataset.state = r.state;
    e.querySelector('.lbl').textContent = r.state === 'done' ? r.def.done : r.def.label;
    e.querySelector('.sub').textContent = r.state === 'active' ? (r.note || r.def.hint || '') : r.state === 'error' ? (r.note || 'Stopped') : '';
    e.querySelector('.indet').hidden = !(r.state === 'active' && r.total === 0);
    e.querySelector('.cells').hidden = !(r.total > 0 && !flow.scene);
    tickRow(r);
  }
  function tickRow(r) {
    const m = r.el.querySelector('.meta'), count = r.total ? `${r.fin}/${r.total} · ` : '';
    if (r.state === 'active') m.textContent = count + ((performance.now() - r.t0) / 1000).toFixed(1) + ' s';
    else if (r.state === 'done' || r.state === 'error') m.textContent = r.seconds !== undefined ? r.seconds.toFixed(1) + ' s' : r.t0 ? ((r.t1 - r.t0) / 1000).toFixed(1) + ' s' : '';
    else m.textContent = '';
  }
  function tick() {
    for (const r of rows.values()) if (r.state === 'active') tickRow(r);
    renderGroups();
    $('.pg-clock').textContent = root.dataset.state === 'running' ? ((performance.now() - begun) / 1000).toFixed(0) + ' s' : $('.pg-clock').textContent;
    const p = rows.get('prove');
    if (scene && p && p.state === 'active') label(((performance.now() - p.t0) / 1000).toFixed(1), 'seconds');
  }
  function renderGroups() {
    for (const g of groups) {
      const rs = g.stages.map(id => rows.get(id)).filter(Boolean);
      if (!rs.length) {g.el.hidden = true; continue;}
      const st = rs.some(r => r.state === 'error') ? 'error' : rs.every(r => r.state === 'done') ? 'done' : rs.some(r => r.state !== 'pending') ? 'active' : 'pending';
      g.el.dataset.state = st;
      const act = rs.find(r => r.state === 'active'), up = rows.get('upload');
      const sub = st === 'active' && act ? (act.id === 'upload' && act.total ? `${act.fin}/${act.total}` : act.id === 'approve' || act.id === 'sign' ? (act.note || 'Approve in wallet') : '') : '';
      const pr = rs.find(r => r.id === 'prove');
      const bar = g.el.querySelector('.pbar i');
      const frac = pr && pr.state === 'active' && pr.t0 ? proveFraction((performance.now() - pr.t0) / 1000) : 0;
      if (bar) bar.style.width = (st === 'done' || (pr && pr.state === 'done') ? 100 : frac * 100) + '%';
      g.el.querySelector('.sub').textContent = sub;
      const t0 = Math.min(...rs.filter(r => r.t0).map(r => r.t0), Infinity), t1 = Math.max(...rs.map(r => r.t1 || 0));
      g.el.querySelector('.meta').textContent = st === 'active' && t0 < Infinity ? ((performance.now() - t0) / 1000).toFixed(0) + ' s' : st === 'done' && t0 < Infinity ? ((t1 - t0) / 1000).toFixed(0) + ' s' : '';
    }
  }
  function updateHead() {
    renderGroups();
    const total = rows.size, done = [...rows.values()].filter(r => r.state === 'done').length;
    root.style.setProperty('--done', total ? done / total : 0);
  }
  function setState(r, state, e = {}) {
    if (r.state === state) return;
    r.state = state;
    if (state === 'active') r.t0 = performance.now();
    if (state === 'done' || state === 'error') {r.t1 = performance.now(); if (!r.t0) r.t0 = r.t1; if (e.seconds !== undefined) r.seconds = e.seconds;}
    if (r.id === 'prove' && state === 'done' && !preview && e.seconds > 1 && e.seconds < 600) proveSeconds = e.seconds;
    if (e.note !== undefined) r.note = e.note;
    paint(r); updateHead(); sceneForStage(r);
  }
  function sceneForStage(r) {
    if (!scene) return;
    if (r.id === 'prove' && r.state === 'active') scenePhase('forge');
    if (r.id === 'prove' && r.state === 'done') {scenePhase('upload'); label('', '');}
    if (r.id === 'approve' && r.state === 'active') scenePhase('forge');
    if (r.id === 'upload' && r.state === 'active') scenePhase('upload');
    if (r.id === 'upload' && r.state === 'done') {setFill(1); label('', '');}
    if (r.id === 'verify' && r.state === 'active') {scenePhase('verify'); label('Verifying', '');}
  }
  function activate(id) {
    for (const r of rows.values()) {if (r.id === id) break; if (r.state !== 'done' && r.state !== 'error') setState(r, 'done');}
    const r = rows.get(id); if (r && r.state === 'pending') setState(r, 'active');
    return r;
  }
  function addCells(r, add) {
    r.total += add;
    for (let i = 0; i < add; i++) {const c = el('a', 'cell'); c.dataset.state = 'queued'; r.cells.push(c); r.el.querySelector('.cells').append(c);}
    if (r.id === 'upload' && scene) sceneAddBlocks(add);
    paint(r);
  }
  function txEvent(r, e) {
    let cell = r.bySig.get(e.sig);
    if (!cell) {
      cell = r.cells.find(c => !c.sig);
      if (!cell) {addCells(r, 1); cell = r.cells[r.cells.length - 1];}
      cell.sig = e.sig; r.bySig.set(e.sig, cell); cell.title = e.sig;
      if (!preview) {cell.href = explorerUrl(e.sig, cluster); cell.target = '_blank'; cell.rel = 'noopener';}
      cell.setAttribute('aria-label', `transaction ${r.cells.indexOf(cell) + 1} of ${r.total}`);
      const li = el('li'); const a = el(preview ? 'span' : 'a', 'sig', short(e.sig));
      if (!preview) {a.href = cell.href; a.target = '_blank'; a.rel = 'noopener';}
      const st = el('em'); li.append(a, st); cell.entry = st; r.el.querySelector('.sigs ol').append(li);
      const d = r.el.querySelector('.sigs'); d.hidden = r.total < 2; d.querySelector('summary').textContent = `Transactions (${r.total})`;
      if (flow.scene && r.id === 'upload') {const b = scene.blocks[r.cells.indexOf(cell)]; if (b) b.sig = e.sig;}
    }
    if (RANK[e.state] > RANK[cell.dataset.state]) {
      const was = cell.dataset.state; cell.dataset.state = e.state; cell.entry.textContent = e.state;
      if (e.state === 'finalized') r.fin++;
      const lt = r.el.querySelector('.latest'); lt.hidden = false; lt.textContent = `${short(e.sig)} · ${e.state}`; lt.dataset.state = e.state;
      if (!preview) {lt.href = cell.href; lt.target = '_blank'; lt.rel = 'noopener';}
      if (r.id === 'upload' && RANK[e.state] >= RANK.confirmed && RANK[was] < RANK.confirmed) blockArrive(e.sig);
      if (r.id === 'verify' && scene) {
        if (e.state === 'sent') scene.wrap.classList.add('pulse');
        if (e.state === 'confirmed' || e.state === 'finalized') {scene.wrap.classList.remove('pulse'); flashVerified();}
      }
      if (r.def.auto && r.fin === r.total && r.total > 0) setState(r, 'done');
    }
    r.el.querySelector('.sigs summary').textContent = `Transactions (${r.total})`;
    tickRow(r);
  }
  function flashVerified() {
    if (!scene || scene.wrap.dataset.flashed) return; scene.wrap.dataset.flashed = '1';
    scene.wrap.classList.remove('flash'); void scene.wrap.offsetWidth; scene.wrap.classList.add('flash');
    label('Verified', '');
  }

  function dispatch(e) {
    window.uiLog.push({at: Math.round(performance.now() - begun), e});
    if (!flow || root.dataset.state !== 'running' || (e.id && !rows.has(e.id))) return;
    if (e.t === 'stage') {
      const r = rows.get(e.id); if (!r) return;
      if (e.state === 'active') {activate(e.id); if (e.note !== undefined) {r.note = e.note; paint(r);}}
      else if (e.state === 'done') {if (r.state === 'pending') activate(e.id); setState(r, 'done', e);}
      else setState(r, e.state, e);
    } else if (e.t === 'note') {
      const r = rows.get(e.id); if (r) {r.note = e.text; paint(r);}
    } else if (e.t === 'plan') {
      const r = activate(e.id); if (r) {addCells(r, e.add); r.bytes = (r.bytes || 0) + (e.bytes || 0);}
    } else if (e.t === 'tx') {
      const r = activate(e.id); if (r) txEvent(r, e);
    }
  }

  async function finish(info = {}) {
    if (!flow) return;
    clearInterval(ticker);
    for (const r of rows.values()) if (r.state !== 'done') setState(r, r.state === 'error' ? 'error' : 'done');
    if (info.seconds !== undefined) $('.pg-clock').textContent = info.seconds.toFixed(0) + ' s';
    if (scene) {if (scene.fill) setFill(1); await fireMotion(info);}
    root.dataset.state = 'done';
    $('.pg-title').textContent = flow.doneTitle;
    const n = [...rows.values()].reduce((a, r) => a + r.total, 0);
    const vr = rows.get('verify'), vs = vr && vr.cells.find(c => c.sig), kb = (rows.get('upload')?.bytes || 0) / 1024;
    if (vs) {$('.pg-foot').replaceChildren(); const a = el(preview ? 'span' : 'a', 'proof-link', 'Verify transaction ' + short(vs.sig)); if (!preview) {a.href = vs.href; a.target = '_blank'; a.rel = 'noopener';} $('.pg-foot').append(a);}
    $('.pg-sub').textContent = [info.seconds !== undefined ? info.seconds.toFixed(1) + ' s' : '', n ? `${n} transaction${n === 1 ? '' : 's'}` : '', kb ? `${kb.toFixed(0)} KB uploaded` : '', ].filter(Boolean).join(' · ');
  }
  function fail(message) {
    clearInterval(ticker);
    const r = [...rows.values()].find(r => r.state === 'active') || [...rows.values()].find(r => r.state === 'pending');
    if (r) {r.note = message; setState(r, 'error');}
    root.dataset.state = 'error'; $('.pg-title').textContent = 'Stopped';
    scenePhase('error');
  }

  // Facts for the receipt, taken from the recorded events (nothing computed beyond sums).
  function summary() {
    const n = [...rows.values()].reduce((a, r) => a + r.total, 0), vr = rows.get('verify') || rows.get('send'), vs = vr && vr.cells.find(c => c.sig);
    return {transactions: n, kb: (rows.get('upload')?.bytes || 0) / 1024, verifySig: vs?.sig || '', verifyHref: vs?.href || '', records: [...rows.values()].map(r => ({id: r.id, label: r.def.label, sigs: r.cells.filter(c => c.sig).map(c => c.sig)})).filter(r => r.sigs.length), stages: $('.stages')};
  }
  return {begin: build, dispatch, finish, fail, summary, setCluster: c => {cluster = {...cluster, ...c};}, hide: () => {root.hidden = true; clearInterval(ticker);}, flows: FLOWS};
}

// ---- hidden balance view: reveal, count and delta chip ----
export function balanceView(container) {
  const reduce = () => matchMedia('(prefers-reduced-motion: reduce)').matches;
  let shown = false;
  const fmt = v => Math.round(v).toLocaleString();
  return {
    text(t) {shown = false; container.textContent = t;},
    // The number appears once (digits resolve from noise); later updates replace it without counting.
    set(value, unit, fmtFn) {
      const fmt = fmtFn || (v => Math.round(v).toLocaleString());
      container.replaceChildren(el('span', 'amt', fmt(value)), el('span', 'unit', ' ' + unit));
      if (shown || reduce()) {shown = true; return;}
      shown = true;
      const amt = container.querySelector('.amt'), start = performance.now(), dur = 700, s = fmt(value);
      container.classList.add('revealing');
      const step = now => {
        const p = Math.min(1, (now - start) / dur), fixed = Math.floor(p * s.length);
        amt.textContent = p >= 1 ? s : s.split('').map((c, i) => /\d/.test(c) && i >= fixed ? String(Math.floor(Math.random() * 10)) : c).join('');
        if (p < 1) requestAnimationFrame(step); else container.classList.remove('revealing');
      };
      requestAnimationFrame(step);
    }
  };
}
