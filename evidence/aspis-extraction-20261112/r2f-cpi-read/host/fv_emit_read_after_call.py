#!/usr/bin/env python3
"""Lane R2F, gate (viii') READ AFTER CALL: X2d's read-after-write check (fv_emit_read_after_write.py, imported
UNCHANGED) widened in two directions. A tool record, not a proof.

1. Every cross-program call counts as a write. On Solana the runtime writes a callee's changes (owner, lamports, data,
   data length) back into the caller's AccountInfo memory; the emission passes AccountInfo by value and its call
   externals return no account state, so any account read after a call sees the pre-call account (lane F2). The call
   externals (--call, e.g. solana_program.program.invoke and invoke_signed) and the CPI read boundaries (--boundary)
   are write events, exactly as the account write boundaries (--write) are. A boundary is an atomic event: its body,
   if the emission has one, is not entered (an opaque boundary has none).
2. Every read of an account field counts as a read: the read externals given (--read: try_borrow_data, data_len,
   data_is_empty, lamports, try_lamports) AND every projection of an account field in the emitted text, `v.owner`,
   `v.is_signer`, `v.is_writable`, `v.executable`, `v.lamports`, `v.data` (also `v.1.owner` etc.), where `v` is a
   local name (not an emitted definition, a namespace or a trait parameter). These six names are the fields of
   solana_account_info.AccountInfo other than key and rent_epoch; the key cannot change, rent_epoch is never read. A
   projection with these names on another structure (AccountMeta's is_signer/is_writable, Instruction's data) is
   counted too: the check over-approximates, which can only make it stricter. The LLBC cross-check
   (fv_emit_account_fields_llbc.py) lists, by type, every Aspis body that projects an AccountInfo field, so that a
   field read the text scan does not see would show up as a difference.

The verdict of a root is X2d's: FAIL iff some path from the root's entry reads (directly or through a called
definition) in a state where a write or call may have happened before. In addition every flagged event is listed
(definition, emitted line, the event and why), not only the first per definition, so that each read site can be
named; a flag at a call of a definition D means "D may read and runs after a possible write or call".

Information lines (not failing): every clone of an AccountInfo value (solana_account_info.AccountInfo.Insts.
CoreCloneClone.clone) after a possible write or call; such a value carries the pre-call fields, and only its key is
used by the call externals.

usage: fv_emit_read_after_call.py --funs FILE [--funs FILE ...] --write N[,N...] --call N[,N...] [--boundary N[,N...]]
       --read N[,N...] --root N[,N...] [--list-reached] [--no-fields]
Exit 0 iff every root passes (no read after a write or call, no unresolved trait-method call)."""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fv_emit_read_after_write as RAW   # X2d's check, unchanged

FIELDS = ('owner', 'is_signer', 'is_writable', 'executable', 'lamports', 'data')
FIELD = re.compile(r"(?<![A-Za-z0-9_'.»])([A-Za-z_][A-Za-z0-9_']*)((?:\.[0-9]+)*)\.(" + '|'.join(FIELDS) +
                   r")(?![A-Za-z0-9_'])(?!\s*:=)")
CLONE = 'solana_account_info.AccountInfo.Insts.CoreCloneClone.clone'


class Acc(RAW.Acc):
    """X2d's accumulator, also keeping every flag (line, why)."""

    def __init__(self):
        super().__init__()
        self.all = []

    def flag(self, why, line):
        super().flag(why, line)
        self.all.append((line, why))


class Analysis(RAW.Analysis):
    def __init__(self, items, writes, reads, fields=True):
        super().__init__(items, writes, reads)
        self.fields = fields
        self.info = {}

    def is_local(self, owner, head):
        it = self.items[owner]
        if head in self.items or head in self.writes or head in self.reads or head in it.trait_params:
            return False
        if any(n.startswith(head + '.') for n in (self.writes | self.reads)):
            return False
        return head[0].islower() or head[0] == '_'

    def events(self, owner, stmt_lines):
        evs, nested = super().events(owner, stmt_lines)
        if not self.fields:
            return evs, nested
        # X2d's events in text order (names), then the field reads at their text positions. X2d's list has no
        # positions, so the merge recomputes the positions of X2d's events from the same NAME scan.
        text = " ".join(l.text for l in stmt_lines)
        fr = []
        for m in FIELD.finditer(text):
            head = m.group(1)
            if '.' in head or not self.is_local(owner, head):
                continue
            fr.append((m.start(), ("read", "%s%s.%s (account field)" % (head, m.group(2), m.group(3)), True, False, False)))
        if not fr:
            return evs, nested
        # positions of X2d's events: X2d emits zero or more events per NAME match, in order; rebuild that mapping
        pos, k = [], 0
        it = self.items[owner]
        found = list(RAW.NAME.finditer(text))
        calls_emitted = any(nm.group(0) in self.items and not self.items[nm.group(0)].instance_of for nm in found)
        for nm in found:
            n = nm.group(0)
            cnt = 0
            if n in self.writes or n in self.reads:
                cnt = 1
            elif n in self.items:
                target = self.items[n]
                if target.instance_of:
                    if not calls_emitted:
                        cnt = sum(len(self.method_targets(target.instance_of, meth)) for meth in target.fields)
                else:
                    cnt = 1
            else:
                parts = n.split(".")
                if len(parts) >= 2 and parts[0] in it.trait_params:
                    cnt = len(self.method_targets(it.trait_params[parts[0]], parts[1]))
            pos.extend([nm.start()] * cnt)
        assert len(pos) == len(evs), (owner, text[:120], len(pos), len(evs))
        merged = sorted([(p, 0, i, e) for i, (p, e) in enumerate(zip(pos, evs))] +
                        [(p, 1, i, e) for i, (p, e) in enumerate(fr)])
        return [e for _, _, _, e in merged], nested

    def apply_atom(self, owner, stmt_lines, state, acc):
        text = " ".join(l.text for l in stmt_lines)
        if True in state and CLONE in text:
            self.info.setdefault(owner, set()).add((stmt_lines[0].no, "AccountInfo clone after a possible write or call"))
        return super().apply_atom(owner, stmt_lines, state, acc)

    def run(self):
        changed, rounds = True, 0
        while changed:
            changed = False
            rounds += 1
            for n, tree in self.trees.items():
                acc = Acc()
                self.walk(n, tree, {False}, acc)
                s = self.summ[n]
                new = (s.may_read or acc.may_read, s.may_write or acc.may_write, s.raw or acc.raw)
                if new != s.key():
                    changed = True
                s.may_read, s.may_write, s.raw = new
                if acc.raw and not s.witness:
                    s.witness = acc.witness
        # one more walk per definition at the fixed point, keeping every flag
        self.flags = {}
        for n, tree in self.trees.items():
            acc = Acc()
            self.walk(n, tree, {False}, acc)
            if acc.all:
                self.flags[n] = sorted(set(acc.all))
        return rounds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--funs", action="append", required=True)
    ap.add_argument("--write", required=True)
    ap.add_argument("--call", required=True)
    ap.add_argument("--boundary", default="")
    ap.add_argument("--read", required=True)
    ap.add_argument("--root", required=True)
    ap.add_argument("--list-reached", action="store_true")
    ap.add_argument("--no-fields", action="store_true")
    a = ap.parse_args()
    items = RAW.parse_items(a.funs)
    writes = [x for x in (a.write.split(",") + a.call.split(",") + a.boundary.split(",")) if x]
    an = Analysis(items, writes, [x for x in a.read.split(",") if x], fields=not a.no_fields)
    # a boundary with a body in the emission is still an atomic event: its own items entry is dropped from the walk
    for b in a.boundary.split(","):
        an.trees.pop(b, None)
    rounds = an.run()
    print("files: %s" % ", ".join(a.funs))
    print("definitions parsed: %d (instances %d); fixed point after %d rounds" %
          (len(items), sum(1 for i in items.values() if i.instance_of), rounds))
    print("write boundaries: %s" % (a.write or "none"))
    print("cross-program call externals (counted as writes): %s" % (a.call or "none"))
    print("CPI read boundaries (counted as writes): %s" % (a.boundary or "none"))
    print("read externals: %s" % ", ".join(sorted(an.reads)))
    print("account field projections counted as reads: %s" % ("no" if a.no_fields else ", ".join(FIELDS)))
    occ = {}
    for n in writes:
        k = sum(1 for it in items.values() for l in it.body_lines if re.search(r"(?<![A-Za-z0-9_.'])" + re.escape(n) + r"(?![A-Za-z0-9_'])", l))
        occ[n] = k
    print("occurrences of each write/call/boundary name in emitted bodies: %s" %
          ", ".join("%s %d" % (n, occ[n]) for n in writes))
    ok = True
    for root in a.root.split(","):
        if root not in items:
            print("ROOT NOT FOUND: %s" % root)
            ok = False
            continue
        reach = an.reached(root)
        s = an.summ[root]
        bad = sorted(n for n in reach if an.summ[n].raw)
        unres = sorted(u for n in reach for u in an.unresolved.get(n, ()))
        verdict = "PASS" if not s.raw and not [u for u in unres if "no emitted instance" not in u] else "FAIL"
        ok &= verdict == "PASS"
        print("== root %s: %s" % (root, verdict))
        print("   reached definitions %d; that may read %d; that may write or call %d; that may read after a write or call %d" %
              (len(reach), sum(1 for n in reach if an.summ[n].may_read),
               sum(1 for n in reach if an.summ[n].may_write), len(bad)))
        print("   root summary: may read %s, may write or call %s, may read after %s%s" %
              (s.may_read, s.may_write, s.raw, (" (" + s.witness + ")") if s.raw else ""))
        for n in sorted(reach):
            for line, why in an.flags.get(n, ()):
                print("   SITE %s line %d: %s" % (n, line, why))
        for n in sorted(reach):
            for line, why in sorted(an.info.get(n, ())):
                print("   info %s line %d: %s" % (n, line, why))
        for u in unres:
            print("   unresolved trait-method call: %s" % u)
        if a.list_reached:
            for n in sorted(x for x in reach if an.summ[x].may_read or an.summ[x].may_write):
                t = an.summ[n]
                print("     %-110s read=%d write=%d raw=%d" % (n, t.may_read, t.may_write, t.raw))
    print("overall", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
