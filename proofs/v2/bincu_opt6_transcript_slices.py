#!/usr/bin/env python3
r"""Opt 6: Protocol-preserving 1-slice/2-slice packing and `digest_into` in `f5w24_verify.rs`.

Because Solana's `sol_sha256` syscall charges `85 + sum_s max(10, s.len() / 2)` CU,
passing separate 1-, 2-, 3-, or 4-byte domain-tag slices alongside a 32-byte state slice
pays the 10-CU `mem_op_base_cost` floor on every tiny slice plus extra `VmSlice` setup
and 32-byte return copies.

This overlay packs the exact same preimage bytes into a contiguous stack buffer before
each syscall and uses `digest_into` everywhere across `TranscriptF5`, `sample_ood_f_simul`,
and `read_state_f5_with_slices`:
  - `absorb`: 38-byte `[state32 || 0 || 0xa0+row || len4]` -> 1 slice (empty payload) or 2 slices.
  - `block` / `scalar_g`: 33- or 34-byte buffer -> 1 slice per squeeze/advance.
  - `sample_affine_g`: 35-byte buffer initialized once before the 58-block loop -> 1 slice/call.
  - `sample_ood_f_simul`: 34-byte absorb header + 35/36-byte 1-slice squeeze/advance.
  - `read_state_f5_with_slices`: 39-byte 1-slice absorb on all 15 empty-payload rows,
    34-byte 2-slice absorb on non-empty rows, 33-byte 1-slice squeeze/advance on all 27 rows.

Protocol-preserving: zero change to proof bytes, transcript preimages, or challenges.
Usage: python3 bincu_opt6_transcript_slices.py [workspace_root]
"""
from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    src = path.read_text()
    assert old in src, f"Target not found for {label} in {path}"
    assert src.count(old) == 1, f"Target matched multiple times for {label} in {path}"
    path.write_text(src.replace(old, new, 1))


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    verify_p = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"

    replace_once(
        verify_p,
        r'''    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        self.state = self.hash.digest(&[
            &self.state,
            &[0, 0xa0 + row],
            &(payload.len() as u32).to_le_bytes(),
            payload,
        ]);
    }

    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let block = self.hash.digest(&[&self.state, &[1]]);
        self.state = self.hash.digest(&[&self.state, &[2]]);
        block
    }

    pub fn scalar_f(&mut self, row: u8, payload: &[u8], nonzero: bool) -> F {
        let block = self.block(row, payload);
        if nonzero {
            gamma_sample_f(&block)
        } else {
            ordinary_sample_f(&block)
        }
    }

    #[inline(never)]
    pub fn scalar_g(&mut self, row: u8, payload: &[u8], nonzero: bool) -> G {
        self.absorb(row, payload);
        let b0 = self.hash.digest(&[&self.state, &[1, 0]]);
        let b1 = self.hash.digest(&[&self.state, &[1, 1]]);
        self.state = self.hash.digest(&[&self.state, &[2]]);
        if nonzero {
            gamma_sample_g(&b0, &b1)
        } else {
            ordinary_sample_g(&b0, &b1)
        }
    }

    /// Independent affine column-batching coefficients g[0] = 1, g[1..30] in G
    /// drawn from 58 domain-separated SHA-256 blocks off one absorbed row-30 state.
    #[inline(never)]
    pub fn sample_affine_g(&mut self, row: u8, payload: &[u8]) -> [G; COLS] {
        self.absorb(row, payload);
        let mut out = [G::ZERO; COLS];
        out[0] = G::ONE;
        let mut j = 1usize;
        while j < COLS {
            let idx = j as u8;
            let b0 = self.hash.digest(&[&self.state, &[1, idx, 0]]);
            let b1 = self.hash.digest(&[&self.state, &[1, idx, 1]]);
            out[j] = ordinary_sample_g(&b0, &b1);
            j += 1;
        }
        self.state = self.hash.digest(&[&self.state, &[2]]);
        out
    }

    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {
        let mut inner = crate::transcript::Transcript::resume(self.hash, self.state);
        let q = inner.queries(row, payload)?;
        self.state = inner.state;
        Ok(q)
    }''',
        r'''    #[inline(always)]
    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        let mut hdr = [0u8; 38];
        hdr[..32].copy_from_slice(&self.state);
        hdr[32] = 0;
        hdr[33] = 0xa0 + row;
        hdr[34..38].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        let mut next = [0u8; 32];
        if payload.is_empty() {
            self.hash.digest_into(&[&hdr], &mut next);
        } else {
            self.hash.digest_into(&[&hdr, payload], &mut next);
        }
        self.state = next;
    }

    #[inline(always)]
    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let mut buf = [0u8; 33];
        buf[..32].copy_from_slice(&self.state);
        let mut block = [0u8; 32];
        buf[32] = 1;
        self.hash.digest_into(&[&buf], &mut block);
        buf[32] = 2;
        self.hash.digest_into(&[&buf], &mut self.state);
        block
    }

    pub fn scalar_f(&mut self, row: u8, payload: &[u8], nonzero: bool) -> F {
        let block = self.block(row, payload);
        if nonzero {
            gamma_sample_f(&block)
        } else {
            ordinary_sample_f(&block)
        }
    }

    #[inline(never)]
    pub fn scalar_g(&mut self, row: u8, payload: &[u8], nonzero: bool) -> G {
        self.absorb(row, payload);
        let mut buf = [0u8; 34];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        buf[33] = 0;
        self.hash.digest_into(&[&buf], &mut b0);
        buf[33] = 1;
        self.hash.digest_into(&[&buf], &mut b1);
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        if nonzero {
            gamma_sample_g(&b0, &b1)
        } else {
            ordinary_sample_g(&b0, &b1)
        }
    }

    /// Independent affine column-batching coefficients g[0] = 1, g[1..30] in G
    /// drawn from 58 domain-separated SHA-256 blocks off one absorbed row-30 state.
    #[inline(never)]
    pub fn sample_affine_g(&mut self, row: u8, payload: &[u8]) -> [G; COLS] {
        self.absorb(row, payload);
        let mut buf = [0u8; 35];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        let mut out = [G::ZERO; COLS];
        out[0] = G::ONE;
        let mut j = 1usize;
        while j < COLS {
            buf[33] = j as u8;
            buf[34] = 0;
            self.hash.digest_into(&[&buf], &mut b0);
            buf[34] = 1;
            self.hash.digest_into(&[&buf], &mut b1);
            out[j] = ordinary_sample_g(&b0, &b1);
            j += 1;
        }
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        out
    }

    #[inline(never)]
    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {
        self.absorb(row, payload);
        let mut accepted = [0u32; 17];
        let mut accepted_len = 0usize;
        let mut draws = 0usize;
        let mut buf = [0u8; 33];
        let mut block = [0u8; 32];
        let mut state = self.state;
        let mut iter = 0usize;
        while iter < 8 {
            buf[..32].copy_from_slice(&state);
            buf[32] = 1;
            self.hash.digest_into(&[&buf], &mut block);
            buf[32] = 2;
            self.hash.digest_into(&[&buf], &mut state);
            let mut done = false;
            let mut i = 0usize;
            while i < 8 {
                if accepted_len == 17 || draws == 64 {
                    done = true;
                    break;
                }
                let j = 4 * i;
                let cand = u32::from_le_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]])
                    & ((1u32 << 24) - 1);
                draws += 1;
                let mut seen = false;
                let mut k = 0usize;
                while k < accepted_len {
                    if accepted[k] == cand {
                        seen = true;
                        break;
                    }
                    k += 1;
                }
                if !seen {
                    accepted[accepted_len] = cand;
                    accepted_len += 1;
                }
                i += 1;
            }
            if done {
                break;
            }
            iter += 1;
        }
        self.state = state;
        if accepted_len == 17 {
            Ok(accepted)
        } else {
            Err(Error::Transcript)
        }
    }''',
        "TranscriptF5 methods",
    )

    replace_once(
        verify_p,
        r'''    let absorbed = hash.digest(&[&state, &[0, 0xa0 + 27], r27]);
    let mut pts = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let mut counters = [0u8; 3];
    let mut draw = 0u8;
    while draw < 3 {
        let mut c = 0u8;
        let mut found = false;
        while c < OOD_MAX_ATTEMPTS {
            let block = hash.digest(&[&absorbed, &[1, draw, c]]);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                pts[draw as usize] = pt;
                counters[draw as usize] = c;
                found = true;
                break;
            }
            c += 1;
        }
        if !found {
            return None;
        }
        draw += 1;
    }
    if pts[0] == pts[1] || pts[0] == pts[2] || pts[1] == pts[2] {
        return None;
    }
    let next = hash.digest(&[&absorbed, &[2, counters[0], counters[1], counters[2]]]);
    Some((pts, next))''',
        r'''    let mut hdr = [0u8; 34];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + 27;
    let mut buf = [0u8; 36];
    let absorbed_out: &mut [u8; 32] = (&mut buf[..32]).try_into().unwrap();
    hash.digest_into(&[&hdr, r27], absorbed_out);
    buf[32] = 1;
    let mut block = [0u8; 32];
    let mut pts = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let mut counters = [0u8; 3];
    let mut draw = 0u8;
    while draw < 3 {
        buf[33] = draw;
        let mut c = 0u8;
        let mut found = false;
        while c < OOD_MAX_ATTEMPTS {
            buf[34] = c;
            hash.digest_into(&[&buf[..35]], &mut block);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                pts[draw as usize] = pt;
                counters[draw as usize] = c;
                found = true;
                break;
            }
            c += 1;
        }
        if !found {
            return None;
        }
        draw += 1;
    }
    if pts[0] == pts[1] || pts[0] == pts[2] || pts[1] == pts[2] {
        return None;
    }
    buf[32] = 2;
    buf[33] = counters[0];
    buf[34] = counters[1];
    buf[35] = counters[2];
    let mut next = [0u8; 32];
    hash.digest_into(&[&buf], &mut next);
    Some((pts, next))''',
        "sample_ood_f_simul",
    )

    replace_once(
        verify_p,
        r'''    let mut at = 32usize;
    for row in 0..17u8 {
        let size = row_shape_f5(row).ok_or(Error::Semantic)?.1;
        let end = at + 5 + size;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let sample = ordinary_sample_f(&block);
        state = hash.digest(&[&absorbed, &[2]]);
        at = end;
        match row {
            0..=3 => wide[13 + row as usize] = sample,
            4 => wide[12] = sample,
            _ => {
                wide[(row - 5) as usize] = sample;
                if row == 16 {
                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;
                }
            }
        }
    }
    for row in 17..27u8 {
        let end = at + 5 + 27 * F_BYTES;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let x = ordinary_sample_f(&block);
        state = hash.digest(&[&absorbed, &[2]]);
        at = end;
        let i = (row - 17) as usize;
        alpha[i] = x;
        running = wide_round_f5(payload, running, x)?;
    }''',
        r'''    let mut hdr = [0u8; 39];
    let mut sbuf = [0u8; 33];
    let mut block = [0u8; 32];
    let mut at = 32usize;
    for row in 0..17u8 {
        let size = row_shape_f5(row).ok_or(Error::Semantic)?.1;
        let end = at + 5 + size;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        hdr[..32].copy_from_slice(&state);
        hdr[32] = 0;
        hdr[33] = 0xa0 + row;
        let absorbed_out: &mut [u8; 32] = (&mut sbuf[..32]).try_into().unwrap();
        if size == 0 {
            hdr[34..39].copy_from_slice(record);
            hash.digest_into(&[&hdr], absorbed_out);
        } else {
            hash.digest_into(&[&hdr[..34], record], absorbed_out);
        }
        sbuf[32] = 1;
        hash.digest_into(&[&sbuf], &mut block);
        let sample = ordinary_sample_f(&block);
        sbuf[32] = 2;
        hash.digest_into(&[&sbuf], &mut state);
        at = end;
        match row {
            0..=3 => wide[13 + row as usize] = sample,
            4 => wide[12] = sample,
            _ => {
                wide[(row - 5) as usize] = sample;
                if row == 16 {
                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;
                }
            }
        }
    }
    for row in 17..27u8 {
        let end = at + 5 + 27 * F_BYTES;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        hdr[..32].copy_from_slice(&state);
        hdr[32] = 0;
        hdr[33] = 0xa0 + row;
        let absorbed_out: &mut [u8; 32] = (&mut sbuf[..32]).try_into().unwrap();
        hash.digest_into(&[&hdr[..34], record], absorbed_out);
        sbuf[32] = 1;
        hash.digest_into(&[&sbuf], &mut block);
        let x = ordinary_sample_f(&block);
        sbuf[32] = 2;
        hash.digest_into(&[&sbuf], &mut state);
        at = end;
        let i = (row - 17) as usize;
        alpha[i] = x;
        running = wide_round_f5(payload, running, x)?;
    }''',
        "read_state_f5_with_slices loops",
    )
    print("Applied bincu_opt6_transcript_slices.py cleanly.")


if __name__ == "__main__":
    main()
