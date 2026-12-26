#!/usr/bin/env python3
"""V2-PIN-6 source overlay.

Applied to a V2-PIN-5 tree (output of pin5/prepare_v2_pin5.sh, or of
pin5/prepare_v2_pin5_prover.sh, or a harness tree derived from either).

Two changes, both text edits that assert the exact V2-PIN-5 text they replace:

1. Width-8 (V1) instruction surface retired from the Pool and the verifier by a
   Cargo feature `legacy-width8` that is OFF in every release build.
2. Payment expiry: the four zero bytes at [312..316] of the 316-byte payment
   statement carry `expiry_slot` (u32, little endian). The Pool rejects a
   settlement whose clock slot is greater than `expiry_slot` with the distinct
   error `PaymentExpired` (0x4153203B) before any layout, custody, CPI or write.

Usage: v2_pin6.py TREE --mode {verifier-pool,prover,sbf-n}
  sbf-n           ELFSIZE variant N manifest edit, applied to a copy used only for the release SBF build
  prover          statement crate and struct-literal sites only
  verifier-pool   everything (Pool, verifier, statement crate, struct-literal sites)
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

LEGACY_POOL_MAGICS = ["AS8I", "AS8C", "AS8D", "ASQ8"]


def rep(s: str, old: str, new: str, label: str, count: int = 1) -> str:
    n = s.count(old)
    if n != count:
        raise SystemExit(f"{label}: expected {count} occurrence(s), found {n}: {old[:100]!r}")
    return s.replace(old, new)


def edit(root: Path, rel: str, fn) -> None:
    p = root / rel
    s = p.read_text()
    t = fn(s)
    if t == s:
        raise SystemExit(f"{rel}: no change")
    p.write_text(t)


# ---------------------------------------------------------------- statement

def statement_types(s: str) -> str:
    s = rep(s, "///   [312..316] zero pad (4 B)\n", "///   [312..316] expiry_slot (u32, little endian)\n", "doc pad", 2)
    s = rep(
        s,
        "pub const PAYMENT_STATEMENT_24_BYTES: usize = 316;\n",
        "pub const PAYMENT_STATEMENT_24_BYTES: usize = 316;\n"
        "/// Default expiry window (V2-PIN-6): a wallet sets `expiry_slot = current slot + window`.\n"
        "pub const DEFAULT_EXPIRY_WINDOW_SLOTS_24: u32 = 150;\n"
        "/// `expiry_slot` for a payment that never expires (tests and fixtures only).\n"
        "pub const EXPIRY_SLOT_NEVER_24: u32 = u32::MAX;\n"
        "\n"
        "/// `current_slot + window`, saturating at `u32::MAX`.\n"
        "pub fn expiry_slot_after_24(current_slot: u64, window_slots: u32) -> u32 {\n"
        "    let end = current_slot.saturating_add(window_slots as u64);\n"
        "    if end > u32::MAX as u64 { u32::MAX } else { end as u32 }\n"
        "}\n",
        "consts",
    )
    s = rep(s, "    pub delivery_digest: [u8; 32],\n}\n", "    pub delivery_digest: [u8; 32],\n    pub expiry_slot: u32,\n}\n", "struct fields", 2)
    s = rep(
        s,
        "                out[280..312].copy_from_slice(&p.delivery_digest);\n",
        "                out[280..312].copy_from_slice(&p.delivery_digest);\n"
        "                out[312..316].copy_from_slice(&p.expiry_slot.to_le_bytes());\n",
        "encode",
        2,
    )
    s = rep(
        s,
        "if bytes.len() != PAYMENT_STATEMENT_24_BYTES || bytes[312..316] != [0u8; 4] {",
        "if bytes.len() != PAYMENT_STATEMENT_24_BYTES {",
        "decode pad",
    )
    s = rep(
        s,
        "        let delivery_digest: [u8; 32] = bytes[280..312].try_into().map_err(|_| ())?;\n",
        "        let delivery_digest: [u8; 32] = bytes[280..312].try_into().map_err(|_| ())?;\n"
        "        let expiry_slot = u32::from_le_bytes(bytes[312..316].try_into().map_err(|_| ())?);\n",
        "decode field",
    )
    s = rep(
        s,
        "                delivery_digest,\n            })",
        "                delivery_digest,\n                expiry_slot,\n            })",
        "decode literals",
        2,
    )
    s = rep(
        s,
        "    pub fn delivery_digest(&self) -> [u8; 32] {\n"
        "        match *self { Self::PrivateTransfer(p) => p.delivery_digest, Self::Withdrawal(p) => p.delivery_digest }\n"
        "    }\n",
        "    pub fn delivery_digest(&self) -> [u8; 32] {\n"
        "        match *self { Self::PrivateTransfer(p) => p.delivery_digest, Self::Withdrawal(p) => p.delivery_digest }\n"
        "    }\n"
        "    pub fn expiry_slot(&self) -> u32 {\n"
        "        match *self { Self::PrivateTransfer(p) => p.expiry_slot, Self::Withdrawal(p) => p.expiry_slot }\n"
        "    }\n",
        "accessor",
    )
    return s


LITERAL = re.compile(r"\b(PrivateTransferPublic24|WithdrawalPublic24) \{")


def literal_sites(s: str) -> str:
    out, last = [], 0
    for m in LITERAL.finditer(s):
        before = s[max(0, m.start() - 8):m.start()]
        if before.endswith("-> ") or before.endswith("struct ") or before.endswith("impl ") or before.endswith("for "):
            continue
        out.append(s[last:m.end()])
        out.append(" expiry_slot: u32::MAX,")
        last = m.end()
    out.append(s[last:])
    return "".join(out)


def patch_literals(root: Path, skip: set[str]) -> list[str]:
    changed = []
    for sub in ("crates", "programs"):
        base = root / sub
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.rs")):
            rel = str(p.relative_to(root))
            if rel in skip or "/target/" in rel:
                continue
            s = p.read_text()
            if "Public24" not in s:
                continue
            t = literal_sites(s)
            if t != s:
                p.write_text(t)
                changed.append(rel)
    return changed


# --------------------------------------------------------------------- pool

def pool_error(s: str) -> str:
    s = rep(
        s,
        "    StaleDepositLeafIndex = 0x4153_203A,\n",
        "    StaleDepositLeafIndex = 0x4153_203A,\n    PaymentExpired = 0x4153_203B,\n",
        "error variant",
    )
    return s


def pool_cargo(s: str) -> str:
    return rep(
        s,
        "# TEST-ONLY control variants",
        "# Width-8 (V1) instruction surface: AS8I, AS8C, AS8D and ASQ8. OFF in every release build (V2-PIN-6).\n"
        "legacy-width8 = [\"pair-forest-account-evidence\"]\n\n"
        "# TEST-ONLY control variants",
        "pool cargo",
    )


def pool_lib(s: str) -> str:
    return rep(
        s,
        '#![cfg_attr(not(feature = "pair-forest-account-evidence"), allow(dead_code))]\n',
        '#![cfg_attr(not(feature = "pair-forest-account-evidence"), allow(dead_code))]\n'
        '#![cfg_attr(not(feature = "legacy-width8"), allow(dead_code))]\n',
        "pool lib",
    )


def pool_processor(s: str) -> str:
    for magic in LEGACY_POOL_MAGICS:
        head = f'cfg!(feature = "pair-forest-account-evidence") && magic == &b"{magic}"[..] {{'
        i = s.find(head)
        if i < 0:
            raise SystemExit(f"processor: arm {magic} not found")
        j = s.find("    } else ", i)
        if j < 0:
            raise SystemExit(f"processor: arm {magic} end not found")
        block = s[i:j]
        block = block.replace("pair-forest-account-evidence", "legacy-width8")
        s = s[:i] + block + s[j:]
    s = rep(
        s,
        'for magic in [b"ASIN", b"ASDI", b"ASPT", b"ASWD", b"ASPP", b"ASPF", b"ASPX"] {',
        'for magic in [b"ASIN", b"ASDI", b"ASPT", b"ASWD", b"ASPP", b"ASPF", b"ASPX", b"AS8I", b"AS8C", b"AS8D", b"ASQ8"] {',
        "processor test",
    )
    return s


def pool_w24(s: str) -> str:
    return rep(
        s,
        "    // Stage 1: decode & authenticate master, checkpoint, lane, and identity bindings\n"
        "    let (master, lane) = decode_and_validate_inputs_w24(program_id, accounts, &req)?;\n",
        "    // Stage 1: decode & authenticate master, checkpoint, lane, and identity bindings\n"
        "    let (master, lane) = decode_and_validate_inputs_w24(program_id, accounts, &req)?;\n"
        "\n"
        "    // V2-PIN-6 expiry: the clock slot must not exceed the payment's `expiry_slot` (equality is accepted).\n"
        "    // Checked before the layout, custody plan, marker preparation, verifier CPI and every write.\n"
        "    if current_slot > req.payment.expiry_slot() as u64 {\n"
        "        return Err(PoolV1ProgramError::PaymentExpired.into());\n"
        "    }\n",
        "pool expiry check",
    )


# ----------------------------------------------------------------- verifier

def verifier_cargo(s: str) -> str:
    return rep(
        s,
        "no-entrypoint = []\npool-adapter = []\n",
        "no-entrypoint = []\npool-adapter = []\n"
        "# Width-8 (V1) instruction surface of the verifier: the stage-1 tags [3,10] and [3,11] and the ASQ8 settlement.\n"
        "# OFF in every release build (V2-PIN-6).\n"
        "legacy-width8 = []\n",
        "verifier cargo",
    )


def verifier_route(s: str) -> str:
    s = rep(
        s,
        "    data == &[3u8, 10][..]\n"
        "        || data == &[3u8, 11][..]\n"
        "        || (data.len() >= 4 && data[0] == b'A' && data[1] == b'S' && data[2] == b'Q' && (data[3] == b'8' || data[3] == b'2'))\n"
        "        || is_close_checkpoint(data)\n",
        "    (cfg!(feature = \"legacy-width8\") && (data == &[3u8, 10][..] || data == &[3u8, 11][..]))\n"
        "        || (data.len() >= 4 && data[0] == b'A' && data[1] == b'S' && data[2] == b'Q'\n"
        "            && ((cfg!(feature = \"legacy-width8\") && data[3] == b'8') || data[3] == b'2'))\n"
        "        || is_close_checkpoint(data)\n",
        "route admitted",
    )
    # unit tests: the legacy surface is rejected when the feature is off
    i = s.index("#[cfg(test)]\nmod tests {")
    s = s[:i] + TEST_ROUTE
    return s


TEST_ROUTE = r'''#[cfg(test)]
mod tests {
    use super::admitted;

    #[test]
    fn only_asq2_and_close_checkpoint_are_admitted() {
        assert!(admitted(b"ASQ2"));
        assert!(admitted(b"ASQ2\x00\xff"));
        assert!(!admitted(&[]));
        for a in 0..=u8::MAX {
            assert!(!admitted(&[a]));
            for b in 0..=u8::MAX {
                assert_eq!(admitted(&[a, b]), cfg!(feature = "legacy-width8") && a == 3 && (b == 10 || b == 11));
            }
        }
        for data in [&[3, 10, 0][..], &[3, 11, 0], b"ASQ", b"ASQ9", b"XASQ2"] {
            assert!(!admitted(data));
        }
    }

    #[test]
    fn retired_width8_tags_are_rejected() {
        if !cfg!(feature = "legacy-width8") {
            assert!(!admitted(&[3, 10]));
            assert!(!admitted(&[3, 11]));
            assert!(!admitted(b"ASQ8"));
            assert!(!admitted(b"ASQ8\x00\xff"));
        }
    }

    #[test]
    fn lifecycle_and_legacy_prefixes_are_rejected() {
        for tag in [1, 2, 4, 5, 6, 7] {
            for tail in [&[][..], &[0], &[10, 11], b"ASQ2", &[255; 256]] {
                let mut data = vec![tag];
                data.extend_from_slice(tail);
                assert!(!admitted(&data));
            }
        }
    }

    #[test]
    fn close_checkpoint_admits_exactly_well_formed_seed_lengths() {
        // Every tag, every declared length 0..=255 and every actual seed
        // length 0..=40: admitted iff tag 7, declared == actual, 1..=32.
        for tag in 0..=u8::MAX {
            for declared in 0..=u8::MAX {
                for actual in 0..=40usize {
                    let mut data = vec![tag, declared];
                    data.extend(core::iter::repeat(b'a').take(actual));
                    let expected = tag == 7 && declared as usize == actual && (1..=32).contains(&actual);
                    let other = cfg!(feature = "legacy-width8") && (data == [3, 10] || data == [3, 11]);
                    assert_eq!(admitted(&data), expected || other, "{tag} {declared} {actual}");
                }
            }
        }
        assert!(admitted(&[7, 1, b'x']));
        assert!(admitted(&[&[7u8, 32][..], &[b'z'; 32]].concat()));
        assert!(!admitted(&[&[7u8, 33][..], &[b'z'; 33]].concat()));
        assert!(!admitted(&[7, 0]));
        assert!(!admitted(&[7, 2, b'x']));
        assert!(!admitted(&[7, 1, b'x', b'y']));
        assert!(!admitted(&[6, 1, b'x']));
    }
}
'''


def verifier_adapter(s: str) -> str:
    return rep(
        s,
        "    if data.len() > 0 && data[0] == crate::pool_route::CLOSE_CHECKPOINT_TAG {\n"
        "        close_checkpoint(program_id, accounts, data)?;\n"
        "        Ok(None)\n"
        "    } else if data == &[3u8, 10][..] || data == &[3u8, 11][..] {\n"
        "        stage1(program_id, accounts, data)?;\n"
        "        Ok(None)\n"
        "    } else {\n"
        "        Ok(Some(stage2(program_id, accounts, data)?))\n"
        "    }\n",
        "    if data.len() > 0 && data[0] == crate::pool_route::CLOSE_CHECKPOINT_TAG {\n"
        "        close_checkpoint(program_id, accounts, data)?;\n"
        "        Ok(None)\n"
        "    } else if cfg!(feature = \"legacy-width8\") && (data == &[3u8, 10][..] || data == &[3u8, 11][..]) {\n"
        "        stage1(program_id, accounts, data)?;\n"
        "        Ok(None)\n"
        "    } else if cfg!(feature = \"legacy-width8\") {\n"
        "        Ok(Some(stage2(program_id, accounts, data)?))\n"
        "    } else {\n"
        "        Err(ProgramError::InvalidInstructionData)\n"
        "    }\n",
        "verifier process",
    )


def verifier_lib_tests(s: str) -> str:
    return s  # the existing unit test only asserts rejections


def sbf_n(root: Path) -> None:
    """ELFSIZE variant N, manifest part: the verifier, registry and upload manifests build only a cdylib, so that
    LTO takes effect. The profile part is set by the build script through CARGO_PROFILE_RELEASE_* (lto=fat,
    codegen-units=1, opt-level=2). The Pool manifest is left as it is. Never applied to a tree used for host tests."""
    for rel in ("programs/r1-cost-probe/Cargo.toml", "programs/aspis-registry/Cargo.toml", "programs/aspis-upload/Cargo.toml"):
        edit(root, rel, lambda s: rep(s, 'crate-type = ["cdylib", "lib"]', 'crate-type = ["cdylib"]', rel))


def client_core(s: str) -> str:
    """Wallet core (client R11): the expiry slot is a PrepareInput24 field read from the payment JSON."""
    s = literal_sites(s)  # test literals; the two assemble_* bodies are repaired below
    s = rep(s, "    delivery_digest: [u8; 32],\n) -> WithdrawalPublic24 {\n    WithdrawalPublic24 { expiry_slot: u32::MAX,",
            "    delivery_digest: [u8; 32],\n    expiry_slot: u32,\n) -> WithdrawalPublic24 {\n    WithdrawalPublic24 { expiry_slot,", "assemble_w")
    s = rep(s, "    delivery_digest: [u8; 32],\n) -> PrivateTransferPublic24 {\n    PrivateTransferPublic24 { expiry_slot: u32::MAX,",
            "    delivery_digest: [u8; 32],\n    expiry_slot: u32,\n) -> PrivateTransferPublic24 {\n    PrivateTransferPublic24 { expiry_slot,", "assemble_t")
    s = rep(s, "    fee_payout: [u8; 32],\n    dest: [u8; 32],\n    vault: [u8; 32],\n    derived_change_salt",
            "    fee_payout: [u8; 32],\n    expiry_slot: u32,\n    dest: [u8; 32],\n    vault: [u8; 32],\n    derived_change_salt", "fin_w sig")
    s = rep(s, "    fee: u32,\n    fee_payout: [u8; 32],\n    derived_change_salt: &Digest24,\n    derived_recipient_salt",
            "    fee: u32,\n    fee_payout: [u8; 32],\n    expiry_slot: u32,\n    derived_change_salt: &Digest24,\n    derived_recipient_salt", "fin_t sig")
    s = rep(s, "        fee,\n        fee_payout,\n        delivery_digest,\n    );\n    let (trace, statement) = match builder.build_withdrawal(",
            "        fee,\n        fee_payout,\n        delivery_digest,\n        expiry_slot,\n    );\n    let (trace, statement) = match builder.build_withdrawal(", "call_w")
    s = rep(s, "        fee,\n        fee_payout,\n        delivery_digest,\n    );\n    let (trace, statement) = match builder.build_transfer(",
            "        fee,\n        fee_payout,\n        delivery_digest,\n        expiry_slot,\n    );\n    let (trace, statement) = match builder.build_transfer(", "call_t")
    s = rep(s, "                amount,\n                input.fee,\n                input.fee_payout,\n                dest,",
            "                amount,\n                input.fee,\n                input.fee_payout,\n                input.expiry_slot,\n                dest,", "caller_w")
    s = rep(s, "                input.fee,\n                input.fee_payout,\n                &derived_change_salt,\n                &derived_recipient_salt,",
            "                input.fee,\n                input.fee_payout,\n                input.expiry_slot,\n                &derived_change_salt,\n                &derived_recipient_salt,", "caller_t")
    s = rep(s, "    pub fee_payout: [u8; 32],\n    pub change_owner: Digest24,", "    pub fee_payout: [u8; 32],\n    /// Last slot in which the pool accepts the payment (clock slot <= expiry_slot).\n    pub expiry_slot: u32,\n    pub change_owner: Digest24,", "input struct")
    s = rep(s, "        fee_payout,\n        change_owner: change_w.owner_key,",
            "        fee_payout,\n        expiry_slot,\n        change_owner: change_w.owner_key,", "input lit")
    s = rep(s, "    let ckpt_seq = v[\"checkpoint\"].as_u64().ok_or(\"checkpoint\")?;",
            "    let ckpt_seq = v[\"checkpoint\"].as_u64().ok_or(\"checkpoint\")?;\n"
            "    let expiry_slot: u32 = v[\"expiry_slot\"]\n        .as_u64()\n        .and_then(|e| u32::try_from(e).ok())\n        .ok_or(\"expiry_slot\")?;", "parse expiry")
    return s


def client_cli(s: str) -> str:
    s = rep(s, "    let mut cfg = deployment_from_store(&store)?;\n    cfg[\"checkpoint\"] = json!(checkpoint_seq);",
            "    // Expiry: the pool accepts the payment while its clock slot is <= expiry_slot. Default window 150 slots.\n"
            "    let expiry_window: u64 = arg_val(args, \"--expiry-window\")\n        .map(|w| w.parse().map_err(|_| \"bad expiry-window\"))\n        .transpose()?\n        .unwrap_or(150);\n"
            "    let now_slot = rpc.call(\"getSlot\", json!([{\"commitment\": \"confirmed\"}]))?.as_u64().ok_or(\"getSlot\")?;\n"
            "    let expiry_slot = now_slot.saturating_add(expiry_window).min(u64::from(u32::MAX));\n"
            "    let mut cfg = deployment_from_store(&store)?;\n    cfg[\"expiry_slot\"] = json!(expiry_slot);\n    cfg[\"checkpoint\"] = json!(checkpoint_seq);", "cli expiry")
    return s


def client_cli2(s: str) -> str:
    s = rep(s, "    let mut cfg = deployment_from_store(&store_doc)?;\n    cfg[\"checkpoint\"] = json!(checkpoint_seq);",
            "    // Expiry: the pool accepts the payment while its clock slot is <= expiry_slot. Default window 150 slots.\n"
            "    let expiry_window: u64 = arg_val(args, \"--expiry-window\")\n        .map(|w| w.parse().map_err(|_| \"bad expiry-window\"))\n        .transpose()?\n        .unwrap_or(150);\n"
            "    let now_slot = rpc.call(\"getSlot\", json!([{\"commitment\": \"confirmed\"}]))?.as_u64().ok_or(\"getSlot\")?;\n"
            "    let expiry_slot = now_slot.saturating_add(expiry_window).min(u64::from(u32::MAX));\n"
            "    let mut cfg = deployment_from_store(&store_doc)?;\n    cfg[\"expiry_slot\"] = json!(expiry_slot);\n    cfg[\"checkpoint\"] = json!(checkpoint_seq);", "cli2 expiry")
    return s


EXPIRY_JS = r"""// Expiry slot of a browser payment (V2-PIN-6, client R12).
// The Pool accepts a payment while its clock slot is at most the statement's `expiry_slot`, a u32 field.
// The slot is the confirmed slot read when the payment is built plus a window (default 150 slots, about
// one minute). The slot of the last balance scan is not used: a scan reads finalized state, which is at
// least about 32 slots behind the confirmed slot, and a payment step often runs in a worker call that
// made no scan at all (or a long time after the last one).
export const DEFAULT_EXPIRY_WINDOW_SLOTS=150;
export const EXPIRY_SLOT_MAX=4294967295;

export function expiryWindow(value){
 if(value===undefined||value===null)return DEFAULT_EXPIRY_WINDOW_SLOTS;
 const w=typeof value==='number'?value:NaN;
 if(!Number.isSafeInteger(w)||w<1||w>EXPIRY_SLOT_MAX)throw Error('expiry window must be a whole number of slots from 1 to 4294967295');
 return w;
}

// currentSlot() returns the confirmed slot; it is called exactly once. Saturates at u32::MAX.
export function expirySlot({currentSlot,windowSlots}){
 const w=expiryWindow(windowSlots);
 const raw=currentSlot();
 const now=(typeof raw==='number'||(typeof raw==='string'&&raw!==''))?Number(raw):NaN;
 if(!Number.isSafeInteger(now)||now<0)throw Error('current slot unavailable; no payment was built');
 return {expiry_slot:Math.min(EXPIRY_SLOT_MAX,now+w),read_slot:now,window:w};
}
"""

EXPIRY_TEST = r"""// node --test test/expiry-v2.test.mjs : payment expiry slot of the browser wallet (V2-PIN-6, client R12).
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const read=name=>fs.readFileSync(new URL(name,import.meta.url));
const {expirySlot,expiryWindow,DEFAULT_EXPIRY_WINDOW_SLOTS,EXPIRY_SLOT_MAX}=await import('data:text/javascript;base64,'+read('../web/expiry.js').toString('base64'));
const flow=read('../web/flow-worker.js').toString('utf8');
const bridgeSrc=read('../web/rpc_bridge.js').toString('utf8');

test('the expiry is the freshly read slot plus the window, default 150',()=>{
 let calls=0;
 const r=expirySlot({currentSlot:()=>{calls++;return 1000;}});
 assert.equal(calls,1);
 assert.deepEqual(r,{expiry_slot:1150,read_slot:1000,window:150});
 assert.equal(DEFAULT_EXPIRY_WINDOW_SLOTS,150);
 assert.equal(expirySlot({currentSlot:()=>'2000',windowSlots:40}).expiry_slot,2040);
});

test('a stale scan does not matter: the expiry follows the slot read now, so it is never already expired',()=>{
 const scanSlot=1000,slotNow=1000+5000; // the last scan is 5,000 slots (about 33 minutes) old
 const r=expirySlot({currentSlot:()=>slotNow,scanSlot});
 assert.equal(r.expiry_slot,slotNow+150);
 assert.ok(r.expiry_slot>slotNow);
 assert.ok(scanSlot+150<slotNow,'the scan-based value would have been expired when built');
});

test('the expiry saturates at u32 max and refuses unusable inputs',()=>{
 assert.equal(expirySlot({currentSlot:()=>EXPIRY_SLOT_MAX-10}).expiry_slot,EXPIRY_SLOT_MAX);
 assert.equal(expirySlot({currentSlot:()=>0,windowSlots:1}).expiry_slot,1);
 for(const bad of [0,-1,1.5,NaN,Infinity,'150',EXPIRY_SLOT_MAX+1,false])assert.throws(()=>expiryWindow(bad),/expiry window/,String(bad));
 assert.equal(expiryWindow(undefined),150);
 for(const bad of [undefined,null,NaN,-1,1.5,'abc',Infinity])assert.throws(()=>expirySlot({currentSlot:()=>bad}),/current slot unavailable/,String(bad));
 assert.throws(()=>expirySlot({currentSlot:()=>{throw Error('rpc down');}}),/rpc down/);
});

test('flow-worker builds the expiry from a fresh read in the step that proves, with no dependence on a scan result',()=>{
 assert.match(flow,/import \{expirySlot\} from '\.\/expiry\.js';/);
 assert.match(flow,/v\.expiry_slot=expirySlot\(\{currentSlot:\(\)=>bridge\.currentSlot\(\),windowSlots:data\.expiry_window\}\)\.expiry_slot;/);
 const proving=flow.slice(flow.indexOf("postMessage({phase:'proving'})"),flow.indexOf('const cfgJson=JSON.stringify(v);'));
 assert.ok(!proving.includes('through_slot')&&!proving.includes('balance.'),'the proving step must not read the scan result');
 const before=flow.indexOf('v.expiry_slot=');
 assert.ok(before>0&&before<flow.indexOf('const cfgJson=JSON.stringify(v);'),'expiry is set before the configuration is serialised');
 assert.ok(flow.indexOf("postMessage({phase:'proving'})")<before,'expiry is read when proving starts, not when the page was opened');
});

test('the bridge reads the confirmed slot',()=>{
 assert.match(bridgeSrc,/bridge\.currentSlot=\(\)=>Number\(rpc\('getSlot',\[\{commitment:'confirmed'\}\]\)\);/);
});
"""


def create(root: Path, rel: str, text: str) -> None:
    p = root / rel
    if p.exists():
        raise SystemExit(f"{rel}: already exists")
    p.write_text(text)


def client_js(s: str, integrity: str | None = None) -> str:
    s = rep(s, "import {scanBalance} from './balance.js';\n",
            "import {scanBalance} from './balance.js';\nimport {expirySlot} from './expiry.js';\n", "js import")
    s = rep(s, "      const cfgJson=JSON.stringify(v);",
            "      // Expiry slot (client R12): the confirmed slot read now plus the window; see expiry.js.\n"
            "      v.expiry_slot=expirySlot({currentSlot:()=>bridge.currentSlot(),windowSlots:data.expiry_window}).expiry_slot;\n"
            "      const cfgJson=JSON.stringify(v);", "js expiry")
    if integrity:
        s = re.sub(r"export const WASM_INTEGRITY='sha256-[A-Za-z0-9+/]{43}=';", f"export const WASM_INTEGRITY='{integrity}';", s, count=1)
    return s


def client_bridge(s: str) -> str:
    return rep(s, "  // Destination account facts (RELAYDEST.md): the relayer answers",
               "  // Confirmed slot, read when a payment's expiry slot is chosen (client R12, expiry.js).\n"
               "  bridge.currentSlot=()=>Number(rpc('getSlot',[{commitment:'confirmed'}]));\n"
               "  // Destination account facts (RELAYDEST.md): the relayer answers", "bridge slot")


def client_litesvm(s: str) -> str:
    return rep(s, '            "getSlot" | "getBlockHeight" => Ok(json!(st.slot)),\n',
               '            "getSlot" | "getBlockHeight" => Ok(json!(st.slot)),\n'
               '            // Test control (V2-PIN-6 expiry tests): move the clock forward by params[0] slots without a transaction.\n'
               '            "aspisWarpSlot" => {\n'
               '                let n = params.first().and_then(Value::as_u64).ok_or((-32602, "slots must be a number".to_string(), None))?;\n'
               '                st.slot += n;\n'
               '                let slot = st.slot;\n'
               '                st.svm.warp_to_slot(slot);\n'
               '                Ok(json!(slot))\n'
               '            }\n', "litesvm warp")


PIN5_HASHES = {
    "48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765": "74863c578f1540bac3dc79c7c8a798a07fda93dcb5c1b74b90993026d5892486",
    "722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19": "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed",
    "c032727193ee26424699825bb58fed11d8effa20329a7e8d4ceda112c5f9d9a3": "0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328",
    "aea11f3ed74f50e4047b650ae880266ccd316df31057a4edcbb67a9e8b23f08c": "cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f",
}


def client_pins(s: str) -> str:
    """The e2e and CLI test drivers pin the four ELF hashes; move them to the V2-PIN-6 ELFs."""
    for old, new in PIN5_HASHES.items():
        s = s.replace(old, new)
    return s.replace("V2-PIN-5 Option B3 Pool ELF", "V2-PIN-6 Pool ELF").replace("(48502802...)", "(74863c57...)").replace("(72256713...)", "(e164995b...)")


E2E_EXPIRY_AUDIT = r"""            elif is_verify:
                relayer_verify_txs += 1
                assert user_pk not in akeys, f"user pubkey leaked in verify tx {sig}"
                # V2-PIN-6 expiry: the Pool instruction carries expiry_slot at data[113+312..113+316].
                for ix in ixs:
                    if akeys[ix["programIdIndex"]] == POOL_ID and len(ix["data"]) > 400:
                        raw = b58dec(ix["data"])
                        assert raw[:4] == b"ASQ2", f"settlement magic {raw[:4]!r} in {sig}"
                        exp = struct.unpack("<I", raw[113 + 312:113 + 316])[0]
                        gap = exp - tx["slot"]
                        assert 0 <= gap <= 150, f"expiry {exp} vs settlement slot {tx['slot']} in {sig}"
                        expiry_gaps.append(gap)
"""

E2E_B58 = r"""
B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58dec(s):
    n = 0
    for ch in s:
        n = n * 58 + B58_ALPHABET.index(ch)
    body = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return b"\x00" * (len(s) - len(s.lstrip("1"))) + body

def pool_settlements():
    # (settlement slot, expiry_slot) of every ASQ2 settlement on the Pool, oldest first
    out = []
    rows = rpc("getSignaturesForAddress", [POOL_ID, {"commitment": "finalized", "limit": 1000}])
    for row in reversed(rows):
        tx = rpc("getTransaction", [row["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}])
        if not tx or tx["meta"]["err"] is not None:
            continue
        akeys = list(tx["transaction"]["message"]["accountKeys"])
        for ix in tx["transaction"]["message"]["instructions"]:
            if akeys[ix["programIdIndex"]] == POOL_ID and len(ix["data"]) > 400:
                raw = b58dec(ix["data"])
                if raw[:4] == b"ASQ2":
                    out.append((tx["slot"], struct.unpack("<I", raw[113 + 312:113 + 316])[0]))
    return out

"""

E2E_SCENARIO = r"""    if os.environ.get("V2_SCENARIO") == "expiry":
        # Client R12: the expiry of a browser payment comes from a slot read when the payment is built, also when
        # the last balance scan is far behind. The step that proves runs without a scan of its own, so a value
        # taken from the last scan (finalized state, older than the confirmed slot) can already be expired.
        assert KEYMODE == "signature"
        fresh_a = str(keys["fresh1"].pubkey())
        slot0 = rpc("getSlot")
        do_private_send(tab1, "0.4", pq_addr=w2_addr)
        s1 = pool_settlements()
        assert len(s1) == 1, s1
        settle1, exp1 = s1[-1]
        assert exp1 >= slot0 + 150 and 0 <= exp1 - settle1 <= 150, (slot0, settle1, exp1)
        # The wallet sits idle while the chain moves 1,000 slots, far beyond the 150-slot window.
        warped = rpc("aspisWarpSlot", [1000])
        assert warped >= slot0 + 1000
        do_withdraw(tab1, "0.2", fresh_a)
        s2 = pool_settlements()
        assert len(s2) == 2, s2
        settle2, exp2 = s2[-1]
        assert settle2 >= warped and exp2 >= warped + 150 and 0 <= exp2 - settle2 <= 150, (warped, settle2, exp2)
        assert exp2 > exp1 + 900, "the second payment's expiry did not follow the clock"
        assert rpc("getBalance", [fresh_a, {"commitment": "finalized"}])["value"] == 200_000_000
        report["audits"]["expiry_scenario"] = {
            "scan_to_payment_slots_idle": 1000,
            "payment_1": {"settlement_slot": settle1, "expiry_slot": exp1},
            "payment_2_after_idle": {"settlement_slot": settle2, "expiry_slot": exp2},
            "both_settled": True,
        }
        report["status"] = "PASS"
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
        print(f"EXPIRY SCENARIO PASSED: payment 1 settled at slot {settle1} with expiry {exp1}; after a 1,000-slot idle period payment 2 settled at slot {settle2} with expiry {exp2}", flush=True)
        return

"""


def client_e2e(s: str) -> str:
    s = client_pins(s)
    s = rep(s, "def wait_finalized(sig):", E2E_B58.lstrip("\n") + "def wait_finalized(sig):", "e2e b58")
    s = rep(s, '    if os.environ.get("V2_SCENARIO") == "migrate":\n', E2E_SCENARIO + '    if os.environ.get("V2_SCENARIO") == "migrate":\n', "e2e scenario")
    s = rep(s, "    relayer_verify_txs = 0\n", "    relayer_verify_txs = 0\n    expiry_gaps = []\n", "e2e gaps init")
    s = rep(s, '            elif is_verify:\n                relayer_verify_txs += 1\n                assert user_pk not in akeys, f"user pubkey leaked in verify tx {sig}"\n',
            E2E_EXPIRY_AUDIT, "e2e audit")
    s = rep(s, '    assert relayer_verify_txs == 8, f"expected 8 verify txs, got {relayer_verify_txs}"\n',
            '    assert relayer_verify_txs == 8, f"expected 8 verify txs, got {relayer_verify_txs}"\n'
            '    assert len(expiry_gaps) == 8, expiry_gaps\n'
            '    report["audits"]["expiry"] = {"settlements": 8, "min_slots_before_expiry": min(expiry_gaps), "max_slots_before_expiry": max(expiry_gaps)}\n', "e2e gaps report")
    return s


CLI_B58 = E2E_B58.replace('def wait_finalized(sig):', '').rstrip() + "\n\n\n"

CLI_TR0_OLD = ('            "--to", pb["address"], "--amount", "400", "--expect-fee", "0", "--keeper", keeper_spec,\n'
               '        ] + pa_auth, secrets).stdout)\n        tr0_wall')
CLI_TR0_NEW = ('            "--to", pb["address"], "--amount", "400", "--expect-fee", "0", "--keeper", keeper_spec,\n'
               '            "--expiry-window", "400",\n'
               '        ] + pa_auth, secrets).stdout)\n'
               '        settled_now = pool_settlements()\n'
               '        assert len(settled_now) == n_settled_before_tr0 + 1, settled_now\n'
               '        tr0_slot, tr0_exp = settled_now[-1]\n'
               '        assert 150 < tr0_exp - tr0_slot <= 400, (tr0_slot, tr0_exp)  # --expiry-window 400 is honoured\n'
               '        tr0_wall')

CLI_EXPIRED = r"""        # V2-PIN-6 expiry: a window of 0 slots (expiry = the slot read at start) is exhausted by the time the relayer
        # reaches the Pool, which rejects the payment with PaymentExpired. Nothing settles and the balance is unchanged.
        n_before_expired = len(pool_settlements())
        expired = run_cli(CLI_BIN, [
            "withdraw", "--store", str(wb), "--rpc", trace_arg, "--relayer", rurl37,
            "--to", dest37, "--amount", "100", "--expect-fee", "37", "--keeper", keeper_spec, "--expiry-window", "0",
        ] + (pb_auth if is_spl else ["--passphrase-file", str(pw_new)]), secrets, expect_ok=False)  # the SOL run rekeyed Wallet B above
        expired_text = expired.stdout + expired.stderr
        assert len(pool_settlements()) == n_before_expired, "an expired payment settled"
        assert "authentication failed" not in expired_text and expired.returncode != 0, expired_text
        expired_evidence = {"exit_code": expired.returncode, "stderr_tail": expired_text.strip()[-400:], "names_payment_expired": any(m in expired_text for m in ("PaymentExpired", "1095966779", "0x4153203b", "0x4153203B", "expired"))}
        report.setdefault("expiry_negative", {})[tag] = expired_evidence
        print(f"CLI {tag.upper()} expired payment (--expiry-window 0): rejected, nothing settled; {expired_evidence}", flush=True)
"""


def client_cli_matrix(s: str) -> str:
    s = client_pins(s)
    s = rep(s, "def main():\n", CLI_B58 + "def main():\n", "matrix b58", 1)
    s = rep(s, "        tr0 = json.loads(run_cli(CLI_BIN, [\n", "        n_settled_before_tr0 = len(pool_settlements())\n        tr0 = json.loads(run_cli(CLI_BIN, [\n", "matrix tr0 pre")
    s = rep(s, CLI_TR0_OLD, CLI_TR0_NEW, "matrix tr0")
    s = rep(s, "        rproc0.terminate(); rproc0.wait(timeout=5)\n", CLI_EXPIRED + "        rproc0.terminate(); rproc0.wait(timeout=5)\n", "matrix expired")
    s = rep(s, '    report["status"] = "PASS"\n',
            '    all_settlements = pool_settlements()\n'
            '    report["expiry"] = {"settlements": len(all_settlements), "min_slots_before_expiry": min(e - sl for sl, e in all_settlements),\n'
            '                        "max_slots_before_expiry": max(e - sl for sl, e in all_settlements),\n'
            '                        "settlements_with_window_over_150": sum(1 for sl, e in all_settlements if e - sl > 150)}\n'
            '    assert report["expiry"]["min_slots_before_expiry"] >= 0 and report["expiry"]["settlements_with_window_over_150"] == 2, report["expiry"]\n'
            '    report["status"] = "PASS"\n', "matrix audit")
    return s


def client(root: Path, integrity: str | None = None) -> None:
    for sub in ("v2-browser-wallet", "v2-wallet-service"):
        for p in sorted((root / sub).rglob("*.rs")):
            if "/target/" in str(p) or p.name == "local_payment_v2.rs":
                continue
            t = p.read_text()
            if "Public24" in t:
                u = literal_sites(t)
                if u != t:
                    p.write_text(u)
                    print("   literals:", p.relative_to(root))
    edit(root, "v2-browser-wallet/src/local_payment_v2.rs", client_core)
    edit(root, "v2-browser-wallet/src/bin/wallet_v2.rs", client_cli)
    edit(root, "v2-browser-wallet/web/flow-worker.js", lambda t: client_js(t, integrity))
    edit(root, "v2-browser-wallet/web/rpc_bridge.js", client_bridge)
    create(root, "v2-browser-wallet/web/expiry.js", EXPIRY_JS)
    create(root, "v2-browser-wallet/test/expiry-v2.test.mjs", EXPIRY_TEST)
    edit(root, "docs/v2-128/cli-wallet/src/main.rs", client_cli2)
    edit(root, "docs/v2-128/wallet/litesvm-rpc/src/main.rs", client_litesvm)
    edit(root, "v2-browser-wallet/v2_wallet_e2e.py", client_e2e)
    edit(root, "docs/v2-128/cli-wallet/test_cli_wallet_matrix.py", client_cli_matrix)
    for rel in ("v2-browser-wallet/test_cli_wallet_v2.py", "docs/v2-128/cli-wallet/test_cli_keys.py"):
        edit(root, rel, client_pins)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tree")
    ap.add_argument("--mode", required=True, choices=["verifier-pool", "prover", "sbf-n", "client"])
    ap.add_argument("--wasm-integrity", help="client mode: SRI value (sha256-...) of the rebuilt wasm, written to WASM_INTEGRITY")
    a = ap.parse_args()
    root = Path(a.tree).resolve()
    if a.mode == "sbf-n":
        sbf_n(root)
        print("ELFSIZE variant N manifests applied")
        return
    stmt = "crates/aspis-statement/src/pool_v1/f5w24_types.rs"
    edit(root, stmt, statement_types)
    changed = patch_literals(root, {stmt})
    print(f"statement: {stmt}; struct literals patched in {len(changed)} files")
    for c in changed:
        print("  ", c)
    if a.mode in ("verifier-pool", "client"):
        edit(root, "programs/aspis-pool/src/error.rs", pool_error)
        edit(root, "programs/aspis-pool/Cargo.toml", pool_cargo)
        edit(root, "programs/aspis-pool/src/lib.rs", pool_lib)
        edit(root, "programs/aspis-pool/src/processor.rs", pool_processor)
        edit(root, "programs/aspis-pool/src/pair_forest_w24.rs", pool_w24)
        edit(root, "programs/r1-cost-probe/Cargo.toml", verifier_cargo)
        edit(root, "programs/r1-cost-probe/src/pool_route.rs", verifier_route)
        edit(root, "programs/r1-cost-probe/src/r1_pool_adapter.rs", verifier_adapter)
    if a.mode == "client":
        client(root, a.wasm_integrity)
    print("V2-PIN-6 overlay applied:", a.mode)


if __name__ == "__main__":
    main()
