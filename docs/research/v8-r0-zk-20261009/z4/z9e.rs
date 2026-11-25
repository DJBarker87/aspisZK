//! Z9e (LOG D38.3, D57.3): library entry of the prover-side P_R1 check, for
//! the R1 cost-probe prover's capped retry loop and for the simulator (G-sim).
//!
//! A child module of z9d.  The enforced predicate is D49.3's
//!     P_chk := (emit succeeds) ∧ (the extracted C3 checker accepts),
//! where the checker is `aspis_r1_cert_check::check` (D57, the Aeneas-extracted
//! copy) and its public input `pb` is built by z9d's `convert` with every
//! column family that has an extracted C3 builder substituted by that
//! builder's output: ChainT0K4 targets (`fill_tq`, D59), lift observation
//! matrices (`fill_lo`, D62), own columns of the QPrime and G families
//! (`fill_own`, D64), the relR1 limb functionals (`fill_rel`, D66), and the
//! pure-round and G batched columns of the QPrime and G families
//! (`fill_round`, `fill_gbat`, D72.2: hRent, hGent, hGBent).
//!
//! The public data are rebuilt from the attempt's actual challenges
//! (alpha, z0, z1, gamma, kappa, alpha0, alpha1, queries) exactly as z9c's
//! `build_pub` does from its synthetic trials.  Nothing here prints, stores
//! or returns a challenge, a certificate or the failing conjunct: the caller
//! learns one bit and four durations.  Any panic (out-of-range index or a
//! checked-arithmetic overflow in the extracted code, or an emitter shape
//! failure) is a rejection, as the extraction models it.
use super::*;

/// The challenges P_R1 reads (D38.1): public data only.
#[derive(Clone)]
pub struct R1PublicChallenges {
    pub alpha: [QM31; 10],
    /// (x, y) of z0 and z1.
    pub z: [[QM31; 2]; 2],
    pub gamma: W,
    pub kappa: W,
    pub alpha0: W,
    pub alpha1: W,
    pub queries: Vec<u32>,
}

/// Wall-clock split of one check (seconds).
#[derive(Clone, Copy, Debug, Default)]
pub struct R1CheckTimes {
    /// Public column data from the challenges (z9c `build_pub` body).
    pub public_data: f64,
    /// Certificate emission (z9c `emit`, the unproved producer).
    pub emit: f64,
    /// `convert` plus the extracted C3 builders.
    pub builders: f64,
    /// The extracted C3 checker.
    pub check: f64,
}

/// pv-rw-d SHELL step: the process-wide z5 transport gate that the original
/// `public_data` ran first.  A different selected transport is a rejection;
/// an unselected one is set to D18.  Kept out of the pure core (static state).
fn transport_gate(pi: [u16; N]) -> bool {
    if z5::is_selected() {
        if *z5::transport() != pi {
            return false;
        }
    } else {
        z5::set_transport(pi);
    }
    true
}

/// Shell form (gate, then the pure body), for the audit entry.
fn public_data(ch: &R1PublicChallenges) -> Option<Pub> {
    let pi = d18_transport();
    if !transport_gate(pi) {
        return None;
    }
    public_data_core(ch, &pi)
}

/// CORE step 1: the original `public_data` after its transport gate, with
/// every read of the selected transport replaced by `tr` (= the D18 table,
/// which is what the gate leaves selected).
fn public_data_core(ch: &R1PublicChallenges, tr: &[u16; N]) -> Option<Pub> {
    // pv-rw-d: iterator chains and closures as index loops; materialize without
    // the function-item argument (same predicate `inactive`).
    let pi = *tr;
    let a = ch.alpha;
    let z = [Point { x: ch.z[0][0], y: ch.z[0][1] }, Point { x: ch.z[1][0], y: ch.z[1][1] }];
    let mut qs: Vec<usize> = to_usizes(&ch.queries);
    qs.sort_unstable();
    qs.dedup();
    if qs.len() != ch.queries.len() || any_out_of_range(&qs) {
        return None;
    }
    let op = Opening { gamma: ch.gamma, kappa: ch.kappa, alpha0: ch.alpha0, alpha1: ch.alpha1 };
    let lay = Lay::new(&qs);
    let (br, gr) = raw_c_with_transport(&a, &z, &qs, tr);
    let zk = [[z[0].x, z[0].y], [z[1].x, z[1].y]];
    let wts = r1::Weights::new(&a, &zk);
    let w = wts.materialize_inactive(op.kappa);
    let geo = Geo::new();
    let phi = unit_functionals(&geo, &w, &op, &lay);
    let beta = beta_rows(&phi, &pi);
    let gpow = gamma_powers(op.gamma);
    let tail = tail_rows(&a, tr);
    let cx = Ctx { a, br, gr, tail, beta, gpow, lay: Lay::new(&qs) };
    let wd = weights_design(&a, &z, op.kappa);
    let dr = design_coeffs(&wd, &op, &qs, &lay);
    let rels = design_functionals(&dr, lay.bw);
    Some(Pub { a, qs, lay, cx, rels, z, op })
}
fn to_usizes(v: &[u32]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(v[i] as usize);
        i += 1;
    }
    out
}
/// beta[r] = phi[pi[r]].
fn beta_rows(phi: &[Vec<W>], pi: &[u16; N]) -> Vec<Vec<W>> {
    let mut out: Vec<Vec<W>> = Vec::with_capacity(N);
    let mut r = 0;
    while r < N {
        out.push(phi[usize::from(pi[r])].clone());
        r += 1;
    }
    out
}
/// gamma^l, l = 0..29.
fn gamma_powers(g: W) -> Vec<W> {
    let mut out: Vec<W> = Vec::with_capacity(29);
    let mut l = 0;
    while l < 29 {
        out.push(g.pow(l as u64));
        l += 1;
    }
    out
}
fn tail_rows(a: &[QM31; 10], tr: &[u16; N]) -> Vec<Vec<QM31>> {
    let mut out: Vec<Vec<QM31>> = Vec::with_capacity(N);
    let mut r = 0;
    while r < N {
        out.push(tail_row_co(a, usize::from(tr[r])));
        r += 1;
    }
    out
}
/// relR1 functionals of s2a, s2b, s1, every circ, every line[1] relation, in that order.
fn design_functionals(dr: &DesignCoeffs, bw: usize) -> Vec<Vec<u32>> {
    let mut rels: Vec<Vec<u32>> = Vec::new();
    push_rel_functionals(&mut rels, &dr.s2a, bw);
    push_rel_functionals(&mut rels, &dr.s2b, bw);
    push_rel_functionals(&mut rels, &dr.s1, bw);
    push_rel_list(&mut rels, &dr.circ, bw);
    push_rel_list(&mut rels, &dr.line[1], bw);
    rels
}
fn push_rel_list(out: &mut Vec<Vec<u32>>, rs: &[Vec<(usize, W)>], bw: usize) {
    let mut i = 0;
    while i < rs.len() {
        push_rel_functionals(out, &rs[i], bw);
        i += 1;
    }
}
/// pv-rw-d: `qs.iter().any(|&u| u >= 1 << 18)`.
fn any_out_of_range(qs: &[usize]) -> bool {
    let mut i = 0;
    while i < qs.len() {
        if qs[i] >= 1 << 18u32 {
            return true;
        }
        i += 1;
    }
    false
}
/// pv-rw-d: the former `flat_map(|r| r.limb_functionals(bw)).map(|f| u(&f[BAT0..]))` for one relation.
fn push_rel_functionals(out: &mut Vec<Vec<u32>>, r: &[(usize, W)], bw: usize) {
    let fs = limb_functionals_of(r, bw);
    let mut k = 0;
    while k < fs.len() {
        out.push(u(&fs[k][BAT0..]));
        k += 1;
    }
}

/// pv-rw-d: the former local closure `desc` (lane, row + 1, limb of each referenced source).
fn fam_desc(f: &Fam) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
    // pv-rw-d: one loop per output, each on the slice (loops through f.sid crashed 1991).
    (sid_lanes(&f.sid), sid_rows(&f.sid), sid_limbs(&f.sid))
}
fn sid_lanes(sid: &[(u32, u32)]) -> Vec<u32> {
    let mut k: Vec<u32> = Vec::with_capacity(sid.len());
    let mut i = 0;
    while i < sid.len() {
        k.push(sid[i].0);
        i += 1;
    }
    k
}
fn sid_row(li: u32, j: u32) -> u32 {
    j / fam_per_row(li) + 1
}
fn sid_limb(li: u32, j: u32) -> u32 {
    j % fam_per_row(li)
}
fn sid_rows(sid: &[(u32, u32)]) -> Vec<u32> {
    let mut r: Vec<u32> = Vec::with_capacity(sid.len());
    let mut i = 0;
    while i < sid.len() {
        r.push(sid_row(sid[i].0, sid[i].1));
        i += 1;
    }
    r
}
fn sid_limbs(sid: &[(u32, u32)]) -> Vec<u32> {
    let mut l: Vec<u32> = Vec::with_capacity(sid.len());
    let mut i = 0;
    while i < sid.len() {
        l.push(sid_limb(sid[i].0, sid[i].1));
        i += 1;
    }
    l
}
/// pv-rw-d: the stored points of the 4 slots of fibre u (the former inner
/// `for slot in 0..4` with `?`, unrolled: same order, same first error).
fn query_points(u: usize) -> Option<[(u32, u32); 4]> {
    Some([slot_point(u, 0)?, slot_point(u, 1)?, slot_point(u, 2)?, slot_point(u, 3)?])
}
fn slot_point(u: usize, slot: usize) -> Option<(u32, u32)> {
    let fi = match FibreIndex::new(u) {
        Ok(x) => x,
        Err(_) => return None,
    };
    let si = match SlotIndex::new(slot) {
        Ok(x) => x,
        Err(_) => return None,
    };
    let pt = stored_point::<M31>(child_index(fi, si));
    Some((pt.x.0, pt.y.0))
}
/// pv-rw-d: the first query whose parent is v (the former iter().find(..)).
fn first_with_parent(qs: &[usize], v: usize) -> Option<usize> {
    let mut i = 0;
    while i < qs.len() {
        if qs[i] / 4 == v {
            return Some(qs[i]);
        }
        i += 1;
    }
    None
}
/// pv-rw-d: the former local closure `pr`.
fn fam_per_row(li: u32) -> u32 {
    if li < 10 { 1 } else { 4 }
}
/// pv-rw-d: the former local closure `wl` (the 8 limbs of a WideExact value).
fn wl_limbs(x: W) -> Vec<u32> {
    // pv-rw-d: unrolled (a loop over the local limb array failed: Internal error).
    let l = wlimbs(x);
    let mut out: Vec<u32> = Vec::with_capacity(8);
    out.push(l[0].0);
    out.push(l[1].0);
    out.push(l[2].0);
    out.push(l[3].0);
    out.push(l[4].0);
    out.push(l[5].0);
    out.push(l[6].0);
    out.push(l[7].0);
    out
}
/// pv-rw-d: `ql` limbs of every value, concatenated.
fn ql_all(xs: &[QM31]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(4 * xs.len());
    let mut i = 0;
    while i < xs.len() {
        let l = ql(xs[i]);
        out.push(l[0]);
        out.push(l[1]);
        out.push(l[2]);
        out.push(l[3]);
        i += 1;
    }
    out
}
/// Replace every builder-produced field of `pb` by the extracted C3 builder's
/// output (the same calls as z9d `builder_diff`).  pv-rw-d: the transport is a
/// parameter; closures and iterator chains are loops; same builder calls in
/// the same order with the same arguments.
fn extracted_builders(p: &Pub, cert: &Cert, ln: &Lanes, pb: &mut ck::Pub, transport: &[u16; N]) -> Option<()> {
    // pv-rw-d: every loop over a borrowed field is a small helper on a slice
    // (lane C pattern A2); same builder calls, same arguments, same order.
    let al: Vec<u32> = ql_all(&p.a);
    pb.tq = aspis_r1_cert_build::fill_tq(&al, &cert.hinv);
    let nq = p.qs.len();
    let zz: Vec<u32> = ql_all(&[p.z[0].x, p.z[0].y, p.z[1].x, p.z[1].y]);
    let tr: Vec<u32> = transport_u32s(transport);
    let (sx, sy) = queries_xy(&p.qs)?;
    let inact: Vec<u32> = inactive_u32s();
    if cert.lifts.len() != 17 {
        return None;
    }
    let sel1 = c1_selections(&cert.lifts);
    let selh: Vec<u32> = cert.lifts[16].sel.clone();
    pb.lo = aspis_r1_cert_build::fill_lo(&al, &zz, &tr, &sx, &sy, &inact, &sel1, &selh, nq);
    let fq = family(&p.cx, ln, &cert.qp, false)?;
    let (kq, rq, lq) = fam_desc(&fq);
    pb.own = aspis_r1_cert_build::fill_own(&al, &zz, &tr, &sx, &sy, &inact, &kq, &rq, &lq, kq.len(), 376, nq);
    let fg = family_single(&p.cx, ln, &cert.bc_g, true)?;
    let (_, rg, lg) = fam_desc(&fg);
    let kg = vec![10u32; rg.len()];
    pb.gown = aspis_r1_cert_build::fill_own(&al, &zz, &tr, &sx, &sy, &inact, &kg, &rg, &lg, kg.len(), 376, nq);
    let opl = opening_limbs(&p.op);
    let ti = inverse_transport(&tr);
    let fpos = usizes_u32(&p.lay.fpos);
    let parents = query_parents(&p.qs);
    let (rk, ru, li, xs) = rel_layout(&p.qs, &parents)?;
    pb.rel = aspis_r1_cert_build::fill_rel(&al, &zz, &tr, &inact, &ti, &opl, &fpos, &rk, &ru, &li, &xs, p.lay.nf, 8 * rk.len());
    pb.round = aspis_r1_cert_build::fill_round(&al, &tr, &inact, &kq, &rq, &lq, kq.len());
    pb.ground = aspis_r1_cert_build::fill_round(&al, &tr, &inact, &kg, &rg, &lg, kg.len());
    let x18s = x18_values(&p.lay.fpos);
    pb.gbat = aspis_r1_cert_build::fill_gbat(&al, &zz, &tr, &inact, &ti, &opl, &x18s, &rg, &lg, rg.len(), p.lay.nf);
    Some(())
}
fn transport_u32s(transport: &[u16; N]) -> Vec<u32> {
    let mut tr: Vec<u32> = Vec::with_capacity(N);
    let mut r = 0;
    while r < N {
        tr.push(transport[r] as u32);
        r += 1;
    }
    tr
}
/// Stored x and y of the 4 slots of every query, in query order.
fn queries_xy(qs: &[usize]) -> Option<(Vec<u32>, Vec<u32>)> {
    let (mut sx, mut sy): (Vec<u32>, Vec<u32>) = (Vec::new(), Vec::new());
    let mut qi = 0;
    while qi < qs.len() {
        let pts = query_points(qs[qi])?;
        sx.push(pts[0].0);
        sy.push(pts[0].1);
        sx.push(pts[1].0);
        sy.push(pts[1].1);
        sx.push(pts[2].0);
        sy.push(pts[2].1);
        sx.push(pts[3].0);
        sy.push(pts[3].1);
        qi += 1;
    }
    Some((sx, sy))
}
fn inactive_u32s() -> Vec<u32> {
    let mut inact: Vec<u32> = Vec::with_capacity(N);
    let mut r = 0;
    while r < N {
        inact.push(inactive(r) as u32);
        r += 1;
    }
    inact
}
/// The selections of lifts 0..16 concatenated (lifts.len() == 17 checked by the caller).
fn c1_selections(lifts: &[Lift]) -> Vec<u32> {
    let mut sel1: Vec<u32> = Vec::new();
    let mut l = 0;
    while l < 16 {
        sel1 = append_u32s(sel1, &lifts[l].sel);
        l += 1;
    }
    sel1
}
fn append_u32s(mut a: Vec<u32>, b: &[u32]) -> Vec<u32> {
    a.extend_from_slice(b);
    a
}
fn lane_refs(qp: &[LaneKer]) -> Vec<&LaneKer> {
    let mut lks: Vec<&LaneKer> = Vec::with_capacity(qp.len());
    let mut i = 0;
    while i < qp.len() {
        lks.push(&qp[i]);
        i += 1;
    }
    lks
}
fn opening_limbs(op: &Opening) -> Vec<u32> {
    let mut opl: Vec<u32> = Vec::with_capacity(32);
    opl.extend_from_slice(&wl_limbs(op.gamma));
    opl.extend_from_slice(&wl_limbs(op.kappa));
    opl.extend_from_slice(&wl_limbs(op.alpha0));
    opl.extend_from_slice(&wl_limbs(op.alpha1));
    opl
}
/// ti[tr[r]] = r (the former enumerate loop).
fn inverse_transport(tr: &[u32]) -> Vec<u32> {
    let mut ti = vec![0u32; N];
    let mut r = 0;
    while r < tr.len() {
        ti[tr[r] as usize] = r as u32;
        r += 1;
    }
    ti
}
fn usizes_u32(v: &[usize]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        out.push(v[i] as u32);
        i += 1;
    }
    out
}
/// Sorted distinct parents u / 4 of the queries.
fn query_parents(qs: &[usize]) -> Vec<usize> {
    let mut parents: Vec<usize> = Vec::with_capacity(qs.len());
    let mut i = 0;
    while i < qs.len() {
        parents.push(qs[i] / 4);
        i += 1;
    }
    parents.sort();
    parents.dedup();
    parents
}
/// pv-rw-d: the relR1 row layout accumulators (rk, ru, li, xs).
struct RelAcc {
    rk: Vec<u32>,
    ru: Vec<u32>,
    li: Vec<u32>,
    xs: Vec<u32>,
}
fn rel_query_row(mut a: RelAcc, u: usize) -> RelAcc {
    a.rk.push(3);
    a.ru.push(u as u32);
    a.li.push(0);
    a.li.push(0);
    a.li.push(0);
    a.xs.push(0);
    a
}
fn rel_parent_row(qs: &[usize], v: usize, mut a: RelAcc) -> Option<RelAcc> {
    a.rk.push(4);
    let u = first_with_parent(qs, v)?;
    a.ru.push(u as u32);
    let inv = line_inverse(v, 1);
    a.li.push(wl_limbs(inv[0])[0]);
    a.li.push(wl_limbs(inv[1])[0]);
    a.li.push(wl_limbs(inv[2])[0]);
    a.xs.push(x16(v).0);
    Some(a)
}
/// The relR1 row layout (rk, ru, li, xs): three fixed rows, one row per query,
/// one row per parent (former rk literal vec![0, 1, 2] and loops; by-value steps).
fn rel_layout(qs: &[usize], parents: &[usize]) -> Option<(Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>)> {
    let mut rk: Vec<u32> = Vec::new();
    rk.push(0);
    rk.push(1);
    rk.push(2);
    let mut a = RelAcc { rk, ru: vec![0u32; 3], li: vec![0u32; 9], xs: vec![0u32; 3] };
    let mut qi = 0;
    while qi < qs.len() {
        a = rel_query_row(a, qs[qi]);
        qi += 1;
    }
    let mut cur: Option<RelAcc> = Some(a);
    let mut vi = 0;
    while vi < parents.len() {
        cur = match cur {
            Some(a) => rel_parent_row(qs, parents[vi], a),
            None => None,
        };
        vi += 1;
    }
    match cur {
        Some(a) => Some((a.rk, a.ru, a.li, a.xs)),
        None => None,
    }
}
fn x18_values(fpos: &[usize]) -> Vec<u32> {
    let mut x18s: Vec<u32> = Vec::with_capacity(fpos.len());
    let mut i = 0;
    while i < fpos.len() {
        x18s.push(x18(fpos[i]).0);
        i += 1;
    }
    x18s
}

/// Audit only (LOG D72.2), never called by the prover: on one attempt's
/// challenges, the extracted round/G-round/G-batched writers against the
/// columns `convert` takes from z9c's `Lanes` (the pre-D72.2 checker input).
/// Returns [entries, mismatches] for pb.round, pb.ground and pb.gbat.
pub fn p_r1_columns_audit(ch: &R1PublicChallenges) -> Option<[[usize; 2]; 3]> {
    let p = public_data(ch)?;
    let (cert, _) = emit(&p);
    let cert = cert?;
    let ln = Lanes::new(&p.cx);
    let (pz, _) = convert(&p, &cert, &ln)?;
    let (mut pb, _) = convert(&p, &cert, &ln)?;
    extracted_builders(&p, &cert, &ln, &mut pb, z5::transport())?;
    let cmp = |a: &[u32], b: &[u32]| [a.len(), a.iter().zip(b).filter(|(x, y)| x != y).count() + a.len().abs_diff(b.len())];
    Some([cmp(&pb.round, &pz.round), cmp(&pb.ground, &pz.ground), cmp(&pb.gbat, &pz.gbat)])
}

std::thread_local! {
    static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
static QUIET_HOOK: std::sync::Once = std::sync::Once::new();
/// A panic inside the check is a rejection; its message (an index or an
/// overflow site, which can depend on the challenges) must not reach a log.
/// The hook suppresses messages only on a thread that is inside the check.
fn install_quiet_hook() {
    QUIET_HOOK.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !QUIET.with(|q| q.get()) {
                previous(info)
            }
        }));
    });
}

// ---------------------------------------------------------------- pv-rw-d split
// The pure CORE is `p_r1_core` = `p_r1_stages::<NoClock>`.  The SHELL
// `p_r1_check` runs the transport gate and then the SAME generic
// `p_r1_stages`, instantiated with a wall clock, under the quiet panic hook
// and `catch_unwind` (a panic is a rejection, as before).  A `StageClock`
// method takes `&mut self`, returns `()` and touches only the clock, so the
// clock cannot change the verdict.

/// Stage boundaries of one check (telemetry only).
trait StageClock {
    fn start(&mut self);
    fn stop(&mut self, stage: usize);
}
/// The core's clock: does nothing.
struct NoClock;
impl StageClock for NoClock {
    fn start(&mut self) {}
    fn stop(&mut self, _stage: usize) {}
}
/// The shell's clock (std::time::Instant; never translated).
struct WallClock {
    t: Instant,
    tm: R1CheckTimes,
}
impl StageClock for WallClock {
    fn start(&mut self) {
        self.t = Instant::now();
    }
    fn stop(&mut self, stage: usize) {
        let e = self.t.elapsed().as_secs_f64();
        match stage {
            0 => self.tm.public_data = e,
            1 => self.tm.emit = e,
            2 => self.tm.builders = e,
            _ => self.tm.check = e,
        }
    }
}

/// CORE step 2: certificate emission (z9c `emit`'s producer without its
/// diagnostics record).
fn emit_core(p: &Pub, tr: &[u16; N]) -> Option<Cert> {
    emit_with(p, tr, &mut NoLaps).0
}

/// CORE step 3: `convert` plus the extracted C3 builders.
fn builders_core(p: &Pub, cert: &Cert, tr: &[u16; N]) -> Option<(ck::Pub, ck::Cert)> {
    let ln = Lanes::new_with(&p.cx, tr);
    let (mut pb, cc) = convert(p, cert, &ln)?;
    extracted_builders(p, cert, &ln, &mut pb, tr)?;
    Some((pb, cc))
}

/// The four stages of P_chk in the original order: public data, emission,
/// builders, extracted C3 checker.  Any refusal is a rejection.
fn p_r1_stages<C: StageClock>(ch: &R1PublicChallenges, clk: &mut C) -> bool {
    let tr = d18_transport();
    clk.start();
    let p = match public_data_core(ch, &tr) {
        Some(p) => p,
        None => return false,
    };
    clk.stop(0);
    clk.start();
    let cert = emit_core(&p, &tr);
    clk.stop(1);
    let cert = match cert {
        Some(c) => c,
        None => return false,
    };
    clk.start();
    let (pb, cc) = match builders_core(&p, &cert, &tr) {
        Some(x) => x,
        None => return false,
    };
    clk.stop(2);
    clk.start();
    let ok = ck::check(&pb, &cc);
    clk.stop(3);
    ok
}

/// pv-rw-d PURE CORE of P_chk: public data only, deterministic, no clock, no
/// threads, no process state.  A panic (Lean: `fail`) is a rejection.  Assumes
/// the D18 transport, which is what the shell's gate leaves selected.
pub fn p_r1_core(ch: &R1PublicChallenges) -> bool {
    p_r1_stages(ch, &mut NoClock)
}

/// P_chk on one attempt's challenges (SHELL).  Returns the verdict and the
/// timings.  verdict = transport gate passes AND `p_r1_stages` returns true
/// without panicking.
pub fn p_r1_check(ch: &R1PublicChallenges) -> (bool, R1CheckTimes) {
    install_quiet_hook();
    QUIET.with(|q| q.set(true));
    let mut clk = WallClock { t: Instant::now(), tm: R1CheckTimes::default() };
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| transport_gate(d18_transport()) && p_r1_stages(ch, &mut clk)));
    QUIET.with(|q| q.set(false));
    (matches!(verdict, Ok(true)), clk.tm)
}

/// pv-aspis-z4 (2026-11-12): the functions whose shift amounts were retyped
/// `u32` and `axpy_acc` (remainder bound before the store), each against its
/// body at d78cbfaa403 copied verbatim (`*_pinned`).  Fixed vectors, edge
/// values and generated inputs (xorshift64*, fixed seeds).  These are tests on
/// the listed inputs; they state nothing about other inputs.
#[cfg(test)]
mod pv_aspis_z4_unit {
    use super::*;

    struct G(u64);
    impl G {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0 = self.0.wrapping_mul(0x2545_f491_4f6c_dd1d);
            self.0
        }
        fn m(&mut self) -> M31 {
            M31(((self.next() >> 33) as u32) % P)
        }
        fn q(&mut self) -> QM31 {
            QM31 { c0: CM31::new(self.m(), self.m()), c1: CM31::new(self.m(), self.m()) }
        }
        fn qs(&mut self) -> [QM31; 10] {
            core::array::from_fn(|_| self.q())
        }
        fn ms(&mut self) -> [M31; 10] {
            core::array::from_fn(|_| self.m())
        }
    }

    fn inactive_pinned(r: usize) -> bool {
        ACTIVE[r / 16] & (1 << (r % 16)) == 0
    }
    fn eq_pinned(a: &[QM31; 10], r: usize) -> QM31 {
        let mut v = QM31::ONE;
        let mut i = 0;
        while i < 10 {
            let x = a[i];
            v = v.mul(if r >> (9 - i) & 1 == 1 { x } else { QM31::ONE.sub(x) });
            i += 1;
        }
        v
    }
    fn boolean_sum_pinned(w: &[M31; 10], r: usize) -> M31 {
        let mut boolean = M31::ZERO;
        let mut i = 0;
        while i < 10 {
            if r >> (9 - i) & 1 == 1 {
                boolean = boolean.add(w[i]);
            }
            i += 1;
        }
        boolean
    }
    fn round_b_pinned(a: &[QM31; 10], w: &[M31; 10], r: usize, j: usize) -> QM31 {
        let mut b = QM31::ZERO;
        let mut i = 0;
        while i < j {
            b = b.add(a[i].mul_m31(w[i]));
            i += 1;
        }
        let mut i = j + 1;
        while i < 10 {
            if r >> (9 - i) & 1 == 1 {
                b = b.add(QM31::from_m31(w[i]));
            }
            i += 1;
        }
        b
    }
    fn round_row_step_pinned(a: &[QM31; 10], w: &[M31; 10], r: usize, c: usize, e: usize, rot: QM31, j: usize, pref: QM31, out: Vec<QM31>) -> (Vec<QM31>, QM31) {
        let b = round_b_pinned(a, w, r, j);
        let p = bump_first(poly_power(b, w[j], e), c == 10);
        let bit = r >> (9 - j) & 1;
        let full = spread(&p, pref, rot, bit);
        let out = push_round(out, &full);
        (out, next_pref(pref, a[j], bit))
    }
    fn tail_row_co_pinned(a: &[QM31; 10], co: usize) -> Vec<QM31> {
        let mut out = vec![QM31::ZERO; 271];
        if co >= 56 {
            return out;
        }
        let m = if co < 28 { 8 } else { 9 };
        let d = co % 28;
        let endpoint_sum = q(if d == 0 { 2 } else { 1 });
        out[0] = endpoint_sum.mul_m31(M31(512));
        for j in 0..10 {
            if j < m {
                out[1 + 27 * j] = endpoint_sum.mul_m31(M31(1 << (8 - j)));
            } else if j == m {
                if d != 1 {
                    out[1 + 27 * j + if d == 0 { 0 } else { d - 1 }] = q(1 << (9 - j));
                }
            } else {
                out[1 + 27 * j] = a[m].pow(d as u64).mul_m31(M31(1 << (9 - j)));
            }
        }
        out
    }
    fn row_pinned(j: usize) -> usize {
        let mut out = 0;
        for d in 0..5 {
            out |= ((j >> (2 * d)) & 3) << (2 * r1::TAU[d]);
        }
        out
    }
    fn tensor_entry_pinned(f: &[[QM31; 4]; 5], j: usize) -> QM31 {
        let mut v = QM31::ONE;
        let mut d = 0;
        while d < 5 {
            v = v.mul(f[d][(j >> (2 * d)) & 3]);
            d += 1;
        }
        v
    }
    fn d18_entry_pinned(r: usize) -> u16 {
        ((r >> 6 & 3) + 4 * (r >> 8 & 3) + 16 * (r >> 4 & 3) + 64 * (r & 3) + 256 * (r >> 2 & 3)) as u16
    }
    fn unit_eval_step_pinned(levels: &[Vec<M31>], d: usize, i: usize, b: usize, v: M31) -> M31 {
        if d >> b & 1 == 1 {
            v.mul(levels[b][i >> b])
        } else {
            v
        }
    }
    fn rev_pinned(width: usize, x: usize) -> usize {
        let mut acc = 0;
        let mut b = 0;
        while b < width {
            acc |= ((x >> b) & 1) << (width - 1 - b);
            b += 1;
        }
        acc
    }
    fn nat_line_pinned(x: M31, j: usize) -> M31 {
        let mut out = M31::ONE;
        let mut t = x;
        let mut j = j;
        while j > 0 {
            if j & 1 == 1 {
                out = out.mul(t);
            }
            t = t2(t);
            j >>= 1;
        }
        out
    }
    fn red_pinned(x: u64) -> u32 {
        let x = (x & PM) + (x >> 31);
        let x = (x & PM) + (x >> 31);
        let x = x as u32;
        if x >= PU { x - PU } else { x }
    }
    fn any_out_of_range_pinned(qs: &[usize]) -> bool {
        let mut i = 0;
        while i < qs.len() {
            if qs[i] >= 1 << 18 {
                return true;
            }
            i += 1;
        }
        false
    }
    fn axpy_acc_pinned(mut acc: Vec<u64>, x: u32, b: &[u32], off: usize, nj: usize) -> Vec<u64> {
        assert!(off + nj <= b.len());
        let mut j = 0;
        while j < nj {
            acc[j] = (acc[j] + x as u64 * b[off + j] as u64) % PM;
            j += 1;
        }
        acc
    }

    #[test]
    fn pv_aspis_z4_integer_functions_match_pinned_bodies() {
        for r in 0..N {
            assert_eq!(inactive(r), inactive_pinned(r), "inactive r={r}");
            assert_eq!(d18_entry(r), d18_entry_pinned(r), "d18_entry r={r}");
        }
        for j in 0..(1usize << 16) {
            assert_eq!(d18_entry(j), d18_entry_pinned(j), "d18_entry r={j}");
            assert_eq!(r1::row(j), row_pinned(j), "row j={j}");
        }
        for width in 0..=24usize {
            let top = if width < 12 { 1usize << width } else { 4096 };
            for x in 0..top {
                assert_eq!(rev(width as u32, x), rev_pinned(width, x), "rev width={width} x={x}");
            }
        }
        let mut g = G(0x0123_4567_89ab_cdef);
        for _ in 0..4096 {
            let (width, x) = ((g.next() % 40) as usize, g.next() as usize);
            assert_eq!(rev(width as u32, x), rev_pinned(width, x), "rev width={width} x={x}");
        }
        let edges: [u64; 12] = [0, 1, PM - 1, PM, PM + 1, 2 * PM, (1 << 31) - 1, 1 << 31, (1 << 62) - 1, 1 << 62, u64::MAX - 1, u64::MAX];
        for x in edges {
            assert_eq!(red(x), red_pinned(x), "red x={x}");
        }
        for _ in 0..100_000 {
            let x = g.next();
            assert_eq!(red(x), red_pinned(x), "red x={x}");
        }
        let lists: [&[usize]; 7] = [&[], &[0], &[(1 << 18) - 1], &[1 << 18], &[5, 7, 1 << 18], &[usize::MAX, 0], &[1, 2, 3, (1 << 18) + 1, 4]];
        for qs in lists {
            assert_eq!(any_out_of_range(qs), any_out_of_range_pinned(qs), "any_out_of_range {qs:?}");
        }
        for _ in 0..2048 {
            let n = (g.next() % 30) as usize;
            let qs: Vec<usize> = (0..n).map(|_| (g.next() % ((1 << 18) + 3)) as usize).collect();
            assert_eq!(any_out_of_range(&qs), any_out_of_range_pinned(&qs), "any_out_of_range {qs:?}");
        }
    }

    #[test]
    fn pv_aspis_z4_axpy_acc_matches_pinned_body() {
        let mut g = G(0xfeed_face_cafe_beef);
        let mut cases: Vec<(Vec<u64>, u32, Vec<u32>, usize, usize)> = vec![
            (vec![], 0, vec![], 0, 0),
            (vec![0; 4], 0, vec![0; 4], 0, 4),
            (vec![PM - 1; 4], PU - 1, vec![PU - 1; 6], 2, 4),
            (vec![PM; 3], PU, vec![PU; 3], 0, 3),
            (vec![u32::MAX as u64; 3], u32::MAX, vec![u32::MAX; 5], 1, 3),
            (vec![1, 2, 3, 4, 5], 7, vec![9, 8, 7, 6], 1, 3),
        ];
        for _ in 0..2048 {
            let nj = (g.next() % 20) as usize;
            let off = (g.next() % 5) as usize;
            let extra = (g.next() % 4) as usize;
            let acc: Vec<u64> = (0..nj + extra).map(|_| g.next() % PM).collect();
            let b: Vec<u32> = (0..off + nj + extra).map(|_| g.m().0).collect();
            cases.push((acc, g.m().0, b, off, nj));
        }
        for (n, (acc, x, b, off, nj)) in cases.into_iter().enumerate() {
            assert_eq!(axpy_acc(acc.clone(), x, &b, off, nj), axpy_acc_pinned(acc, x, &b, off, nj), "case {n}");
        }
    }

    #[test]
    fn pv_aspis_z4_field_functions_match_pinned_bodies() {
        let mut g = G(0x9e37_79b9_7f4a_7c15);
        let mut alphas: Vec<[QM31; 10]> = vec![[QM31::ZERO; 10], [QM31::ONE; 10]];
        for _ in 0..6 {
            alphas.push(g.qs());
        }
        for (n, a) in alphas.iter().enumerate() {
            let w = if n == 0 { [M31::ZERO; 10] } else { g.ms() };
            for r in 0..N {
                assert!(eq(a, r) == eq_pinned(a, r), "eq case {n} r={r}");
                assert!(boolean_sum(&w, r) == boolean_sum_pinned(&w, r), "boolean_sum case {n} r={r}");
            }
            for r in [0usize, 1, 2, 341, 682, 1022, 1023] {
                for j in 0..10 {
                    assert!(round_b(a, &w, r, j) == round_b_pinned(a, &w, r, j), "round_b case {n} r={r} j={j}");
                    for (c, e) in [(0usize, 1usize), (3, 7), (10, 21)] {
                        let (rot, pref) = (g.q(), g.q());
                        let out = vec![g.q(); 3];
                        let got = round_row_step(a, &w, r, c, e, rot, j, pref, out.clone());
                        let want = round_row_step_pinned(a, &w, r, c, e, rot, j, pref, out);
                        assert!(got == want, "round_row_step case {n} r={r} j={j} c={c} e={e}");
                    }
                }
            }
            for co in 0..60 {
                assert!(tail_row_co(a, co) == tail_row_co_pinned(a, co), "tail_row_co case {n} co={co}");
            }
            let f: [[QM31; 4]; 5] = core::array::from_fn(|_| core::array::from_fn(|_| g.q()));
            for j in 0..N {
                assert!(r1::tensor_entry_for_test(&f, j) == tensor_entry_pinned(&f, j), "tensor_entry case {n} j={j}");
            }
        }
        for _ in 0..64 {
            let levels: Vec<Vec<M31>> = (0..9usize).map(|b| (0..(512usize >> b)).map(|_| g.m()).collect()).collect();
            let v = g.m();
            for b in 0..9usize {
                for (d, i) in [(0usize, 0usize), (1, 0), (511, 511), (341, 170), (256, 511), ((g.next() % 512) as usize, (g.next() % 512) as usize)] {
                    assert!(unit_eval_step(&levels, d, i, b as u32, v) == unit_eval_step_pinned(&levels, d, i, b, v), "unit_eval_step d={d} i={i} b={b}");
                }
            }
        }
        for _ in 0..256 {
            let x = g.m();
            for j in (0..64usize).chain([255, 256, 511, 1023, 1024, 4095, 65535]) {
                assert!(nat_line(x, j) == nat_line_pinned(x, j), "nat_line j={j}");
            }
        }
        for (x, j) in [(M31::ZERO, 0usize), (M31::ZERO, 5), (M31::ONE, 1023), (M31(P - 1), 1023), (M31(P - 1), usize::MAX)] {
            assert!(nat_line(x, j) == nat_line_pinned(x, j), "nat_line edge j={j}");
        }
    }

    // ------------------------------------------------------------------
    // pv-aspis-z4 (2026-11-14, after the reading review sc-z4review-20261114):
    // panics are compared, not only values.  `caught` maps a panic to None;
    // old and new must both panic or both return the same value.  Under the
    // z4 manifest (overflow checks on) a shift at or above the bit width and
    // an integer overflow panic; under the client manifest (checks off) they
    // wrap, and the same assertions then compare the wrapped values.

    fn caught<T>(f: impl FnOnce() -> T) -> Option<T> {
        install_quiet_hook();
        QUIET.with(|q| q.set(true));
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).ok();
        QUIET.with(|q| q.set(false));
        r
    }
    /// True when this build panics on a shift at the bit width.
    fn checks_on() -> bool {
        caught(|| 1u32 << std::hint::black_box(32u32)).is_none()
    }
    /// Amounts and indices around every width, around 2^31 and 2^32 and at the
    /// top of the type (those that fit `usize`).
    fn big_edges() -> Vec<usize> {
        let mut v: Vec<u64> = (0..=70).collect();
        for k in [31u32, 32, 33, 40, 63] {
            let p = 1u64 << k;
            v.extend([p - 2, p - 1, p, p + 1, p + 2, p + 5, p + 9, p + 15, p + 31, p + 32, p + 63, p + 64, p + 65]);
        }
        v.extend([1023, 1024, 1025, 65535, 65536, u64::MAX - 64, u64::MAX - 1, u64::MAX]);
        v.into_iter().filter_map(|x| usize::try_from(x).ok()).collect()
    }

    /// `sh`: a shift by `sh(n)` against the shift by the `usize` amount `n`
    /// (the text before 89b4480741a), both directions, on u32, u64 and usize.
    #[test]
    fn pv_aspis_z4_sh_matches_usize_shift_amount() {
        for n in big_edges() {
            if n <= 0xffff_ffff {
                assert_eq!(sh(n) as usize, n, "sh n={n}");
            } else {
                assert!(sh(n) >= 0x8000_0000 && sh(n) & 63 == (n & 63) as u32, "sh n={n}");
            }
            for x in [0u32, 1, 2, 0x8000_0001, 0x1234_5678, u32::MAX] {
                assert_eq!(caught(|| x >> sh(n)), caught(|| x >> n), "u32 >> x={x} n={n}");
                assert_eq!(caught(|| x << sh(n)), caught(|| x << n), "u32 << x={x} n={n}");
            }
            for x in [0u64, 1, 2, 0x8000_0000_0000_0001, 0x0123_4567_89ab_cdef, u64::MAX] {
                assert_eq!(caught(|| x >> sh(n)), caught(|| x >> n), "u64 >> x={x} n={n}");
                assert_eq!(caught(|| x << sh(n)), caught(|| x << n), "u64 << x={x} n={n}");
                let y = x as usize;
                assert_eq!(caught(|| y >> sh(n)), caught(|| y >> n), "usize >> x={y} n={n}");
                assert_eq!(caught(|| y << sh(n)), caught(|| y << n), "usize << x={y} n={n}");
            }
        }
    }

    /// Every function with a changed shift, on inputs that reach amounts at
    /// and above the bit width and indices outside the tables.
    #[test]
    fn pv_aspis_z4_shift_functions_match_pinned_bodies_with_panics() {
        let mut g = G(0x5bd1_e995_0f0f_3c3c);
        let big = big_edges();
        for &r in &big {
            assert_eq!(caught(|| inactive(r)), caught(|| inactive_pinned(r)), "inactive r={r}");
            assert_eq!(caught(|| d18_entry(r)), caught(|| d18_entry_pinned(r)), "d18_entry r={r}");
            assert_eq!(caught(|| r1::row(r)), caught(|| row_pinned(r)), "row j={r}");
        }
        let (a, w) = (g.qs(), g.ms());
        let f: [[QM31; 4]; 5] = core::array::from_fn(|_| core::array::from_fn(|_| g.q()));
        let (rot, pref) = (g.q(), g.q());
        for &r in &big {
            assert!(caught(|| eq(&a, r)) == caught(|| eq_pinned(&a, r)), "eq r={r}");
            assert!(caught(|| boolean_sum(&w, r)) == caught(|| boolean_sum_pinned(&w, r)), "boolean_sum r={r}");
            assert!(caught(|| r1::tensor_entry_for_test(&f, r)) == caught(|| tensor_entry_pinned(&f, r)), "tensor_entry j={r}");
            assert!(caught(|| tail_row_co(&a, r)) == caught(|| tail_row_co_pinned(&a, r)), "tail_row_co co={r}");
            assert!(caught(|| nat_line(M31(P - 2), r)) == caught(|| nat_line_pinned(M31(P - 2), r)), "nat_line j={r}");
        }
        for co in 0..80usize {
            assert!(caught(|| tail_row_co(&a, co)) == caught(|| tail_row_co_pinned(&a, co)), "tail_row_co co={co}");
        }
        let js: Vec<usize> = (0..14).chain([63, 64, 65, usize::MAX - 1, usize::MAX]).chain(big.iter().copied().filter(|&x| x > 0xffff_0000)).collect();
        for &j in &js {
            for r in [0usize, 1, 682, 1023, 1024, usize::MAX] {
                assert!(caught(|| round_b(&a, &w, r, j)) == caught(|| round_b_pinned(&a, &w, r, j)), "round_b r={r} j={j}");
                for (c, e) in [(0usize, 0usize), (0, 1), (3, 7), (10, 21), (10, 27)] {
                    let out = vec![rot; 2];
                    let got = caught(|| round_row_step(&a, &w, r, c, e, rot, j, pref, out.clone()));
                    let want = caught(|| round_row_step_pinned(&a, &w, r, c, e, rot, j, pref, out.clone()));
                    assert!(got == want, "round_row_step r={r} j={j} c={c} e={e}");
                }
            }
        }
        // unit_eval_step: the bit index is now a u32; every u32 edge against
        // the pinned body at the same value.  levels has 9 entries, so b >= 9
        // panics at the index or at the shift in both.
        let levels: Vec<Vec<M31>> = (0..9usize).map(|b| (0..(512usize >> b)).map(|_| g.m()).collect()).collect();
        let v = g.m();
        let bs: Vec<u32> = (0..=80).chain([0x7fff_ffff, 0x8000_0000, 0x8000_0005, u32::MAX - 1, u32::MAX]).collect();
        for &b in &bs {
            for d in [0usize, 1, 2, 255, 256, 511, usize::MAX] {
                for i in [0usize, 1, 511, 512, usize::MAX] {
                    let got = caught(|| unit_eval_step(&levels, d, i, b, v));
                    let want = caught(|| unit_eval_step_pinned(&levels, d, i, b as usize, v));
                    assert!(got == want, "unit_eval_step d={d} i={i} b={b}");
                }
            }
        }
        // rev: width is now a u32.  Widths through and above the bit width;
        // the largest widths only where the first shift panics (checks on),
        // since without checks the loop would run width times.
        let mut widths: Vec<u32> = (0..=70).chain([100, 127, 128, 129, 200]).collect();
        if checks_on() {
            widths.extend([0x7fff_ffff, 0x8000_0000, 0xffff_fffe, u32::MAX]);
        }
        for &width in &widths {
            for x in [0usize, 1, 2, 3, 0x5555, 0xffff, 0x2_aaaa, 0x3_ffff, 1 << 31, usize::MAX >> 1, usize::MAX - 1, usize::MAX] {
                assert_eq!(caught(|| rev(width, x)), caught(|| rev_pinned(width as usize, x)), "rev width={width} x={x}");
            }
        }
    }

    /// axpy_acc on inputs where the old text panics or wraps: the sum over
    /// u64, a short `acc`, a short `b`, and `off + nj` over usize.
    #[test]
    fn pv_aspis_z4_axpy_acc_matches_pinned_body_with_panics() {
        let m = u32::MAX;
        let cases: Vec<(Vec<u64>, u32, Vec<u32>, usize, usize)> = vec![
            (vec![u64::MAX], m, vec![m], 0, 1),
            (vec![u64::MAX], 1, vec![1], 0, 1),
            (vec![u64::MAX], 0, vec![0], 0, 1),
            (vec![u64::MAX - 5], 1, vec![5], 0, 1),
            (vec![u64::MAX - 5], 1, vec![6], 0, 1),
            (vec![(1 << 33) - 1], m, vec![m], 0, 1),
            (vec![1 << 33], m, vec![m], 0, 1),
            (vec![7, u64::MAX, 9], m, vec![3, m, 4], 0, 3),
            (vec![7, 8, u64::MAX - 1], PU - 1, vec![1, 2, PU - 1, 5], 1, 3),
            (vec![1, 2], 3, vec![4, 5, 6], 0, 3),
            (vec![], 3, vec![4, 5, 6], 0, 1),
            (vec![1, 2, 3], 3, vec![4, 5], 0, 3),
            (vec![1, 2, 3], 3, vec![4, 5, 6], 1, 3),
            (vec![1, 2, 3], 3, vec![4, 5, 6], 3, 1),
            (vec![1, 2, 3], 3, vec![4, 5, 6], 4, 0),
            (vec![1, 2, 3], 3, vec![4, 5, 6], usize::MAX, 0),
            (vec![1, 2, 3], 3, vec![4, 5, 6], usize::MAX, 1),
            (vec![1, 2, 3], 3, vec![4, 5, 6], usize::MAX, 2),
            (vec![1, 2, 3], 3, vec![4, 5, 6], 0, usize::MAX),
            (vec![1, 2, 3], 3, vec![4, 5, 6], 1, usize::MAX),
            (vec![], 0, vec![], usize::MAX, usize::MAX),
        ];
        for (n, (acc, x, b, off, nj)) in cases.into_iter().enumerate() {
            let got = caught(|| axpy_acc(acc.clone(), x, &b, off, nj));
            let want = caught(|| axpy_acc_pinned(acc.clone(), x, &b, off, nj));
            assert_eq!(got, want, "case {n}");
        }
        let mut g = G(0x1357_9bdf_2468_ace0);
        for n in 0..4096 {
            let nj = (g.next() % 6) as usize;
            let off = (g.next() % 4) as usize;
            let acc: Vec<u64> = (0..(g.next() % 7) as usize).map(|_| if g.next() % 3 == 0 { u64::MAX - g.next() % (1 << 34) } else { g.next() % PM }).collect();
            let b: Vec<u32> = (0..(g.next() % 9) as usize).map(|_| if g.next() % 2 == 0 { m - (g.next() % 4) as u32 } else { g.m().0 }).collect();
            let x = if g.next() % 2 == 0 { m } else { g.m().0 };
            let got = caught(|| axpy_acc(acc.clone(), x, &b, off, nj));
            let want = caught(|| axpy_acc_pinned(acc.clone(), x, &b, off, nj));
            assert_eq!(got, want, "generated case {n}");
        }
    }

    /// `Lanes` at d78cbfaa403, verbatim except the type name: the context is
    /// a stored borrow.
    struct LanesPinned<'a> {
        cx: &'a Ctx,
        rr: Vec<Vec<Vec<QM31>>>,
        zero: Vec<Vec<Src>>,
    }
    impl<'a> LanesPinned<'a> {
        fn new_with(cx: &'a Ctx, tr: &[u16; N]) -> Self {
            let rr = all_lane_rows(&cx.a, tr);
            let mut l = LanesPinned { cx, rr, zero: Vec::new() };
            l.zero = l.zero_sources();
            l
        }
        /// zero[li][k] = raw(li, 0, k).
        fn zero_sources(&self) -> Vec<Vec<Src>> {
            let mut zero: Vec<Vec<Src>> = Vec::with_capacity(LANES);
            let mut li = 0;
            while li < LANES {
                zero.push(self.zero_lane(li));
                li += 1;
            }
            zero
        }
        fn zero_lane(&self, li: usize) -> Vec<Src> {
            let mut zk: Vec<Src> = Vec::new();
            let mut k = 0;
            while k < per_row(li) {
                zk.push(self.raw(li, 0, k));
                k += 1;
            }
            zk
        }
        fn raw(&self, li: usize, r: usize, k: usize) -> Src {
            let cx = self.cx;
            if li < 10 {
                (cx.br[r][1..].to_vec(), cx.batched(phys(li), W::ONE, r), self.rr[li][r].clone())
            } else {
                let x = tower(k);
                (d_own(cx, r, x), cx.batched(phys(li), wq(x), r), scale(&self.rr[li][r], x))
            }
        }
        fn row_of(&self, li: usize, i: usize) -> (usize, usize) {
            (i / per_row(li) + 1, i % per_row(li))
        }
        fn bal(&self, li: usize, i: usize) -> Src {
            let (r, k) = self.row_of(li, i);
            let s = self.raw(li, r, k);
            if !inactive(r) {
                return s;
            }
            let z = &self.zero[li][k];
            (sub_m31s(&s.0, &z.0), sub_ws(&s.1, &z.1), sub_qm31s(&s.2, &z.2))
        }
    }

    /// Challenges for a context (xorshift inputs; the two points on the circle).
    fn lanes_case(seed: u64) -> R1PublicChallenges {
        #[allow(unused_imports)]
        use aspis_core::r0::CodeField as _;
        let mut g = G(seed);
        let alpha = g.qs();
        let mut z = [[QM31::ZERO; 2]; 2];
        let mut n = 0;
        while n < 2 {
            let t = g.q();
            if let Some(den) = QM31::ONE.add(t.mul(t)).try_inv() {
                z[n] = [QM31::ONE.sub(t.mul(t)).mul(den), t.add(t).mul(den)];
                n += 1;
            }
        }
        let (gamma, kappa, alpha0, alpha1) = (W::new(g.q(), g.q()), W::new(g.q(), g.q()), W::new(g.q(), g.q()), W::new(g.q(), g.q()));
        let mut queries: Vec<u32> = vec![];
        while queries.len() < 22 {
            let u = (g.next() % (1 << 18)) as u32;
            if !queries.contains(&u) {
                queries.push(u);
            }
        }
        R1PublicChallenges { alpha, z, gamma, kappa, alpha0, alpha1, queries }
    }

    /// A `Lanes` built from a context and used with that context against the
    /// d78cbfaa403 `Lanes` built from the same context: `rr`, `zero`, and
    /// `raw` / `bal` on listed (lane, row, k) for every lane, on two
    /// different contexts.  Also shows what the type system no longer
    /// prevents: lanes of one context used with the other context differ from
    /// the old result.
    #[test]
    fn pv_aspis_z4_lanes_match_pinned_on_two_contexts() {
        let tr = d18_transport();
        let ps: Vec<Pub> = [0x00c0_ffee_1234_5678u64, 0x0bad_5eed_8765_4321].iter().map(|&s| public_data_core(&lanes_case(s), &tr).expect("public data")).collect();
        let lns: Vec<Lanes> = ps.iter().map(|p| Lanes::new_with(&p.cx, &tr)).collect();
        let rows: Vec<usize> = [0usize, 1, 2, 3, 15, 16, 400, 401, 847, 848, 1000, 1022, 1023].into_iter().chain((0..N).filter(|&r| inactive(r)).take(6)).collect();
        assert!(rows.iter().any(|&r| inactive(r)) && rows.iter().any(|&r| !inactive(r)));
        for (n, p) in ps.iter().enumerate() {
            let (new, old) = (&lns[n], LanesPinned::new_with(&p.cx, &tr));
            assert!(new.rr == old.rr, "context {n}: rr");
            assert!(new.zero == old.zero, "context {n}: zero");
            for li in 0..LANES {
                for &r in &rows {
                    for k in 0..per_row(li) {
                        assert!(new.raw(&p.cx, li, r, k) == old.raw(li, r, k), "context {n}: raw li={li} r={r} k={k}");
                        if r >= 1 {
                            let i = (r - 1) * per_row(li) + k;
                            assert!(new.row_of(li, i) == old.row_of(li, i), "context {n}: row_of li={li} i={i}");
                            assert!(new.bal(&p.cx, li, i) == old.bal(li, i), "context {n}: bal li={li} i={i}");
                        }
                    }
                }
                let last = new.count(li) - 1;
                assert!(new.bal(&p.cx, li, last) == old.bal(li, last), "context {n}: bal li={li} last");
            }
        }
        // The two contexts are different, and a mismatched pair is not the old value.
        let old0 = LanesPinned::new_with(&ps[0].cx, &tr);
        assert!(lns[0].raw(&ps[0].cx, 0, 1, 0) != lns[1].raw(&ps[1].cx, 0, 1, 0), "the two contexts give the same source");
        assert!(lns[0].raw(&ps[1].cx, 0, 1, 0) != old0.raw(0, 1, 0), "a mismatched context was not visible");
    }
}
