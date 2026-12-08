#!/usr/bin/env python3
"""Compare hypothesis names and conclusion text for all 40 rows of HEADLINES.tsv
between base commit (20995d1cb69) and current working tree.

Outputs docs/privacy/PINSTEP-HEADLINE-DIFF.tsv and reports summary + any non-empty
conclusion diffs.
"""
import argparse
import csv
import pathlib
import re
import subprocess
import sys


def strip_comments(src: str) -> str:
    # Remove block comments /- ... -/ (handling nesting) and line comments -- ...
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i:i+2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def find_decl_header(src: str, short_name: str):
    """Find theorem/def declaration header up to `:=` (or `where`)."""
    clean = strip_comments(src)
    pat = re.compile(
        rf"^(?:@\S+\s+)*(?:private\s+|protected\s+)?(theorem|lemma|def)\s+{re.escape(short_name)}\b",
        re.M,
    )
    m = pat.search(clean)
    if not m:
        raise ValueError(f"Declaration {short_name} not found")
    start = m.start()
    kind = m.group(1)
    # Scan from m.end() tracking nesting of () [] {} and pending `let` bindings until theorem's `:=` or `where`
    i = m.end()
    n = len(clean)
    depth = 0
    colon_pos = None
    end_pos = None
    let_pending = 0
    while i < n:
        ch = clean[i]
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if colon_pos is not None and re.match(r"\blet\b", clean[i:]) and (i == 0 or not (clean[i-1].isalnum() or clean[i-1] in "_'")):
                let_pending += 1
                i += 3
                continue
            if clean[i:i+2] == ":=":
                if let_pending > 0:
                    let_pending -= 1
                    i += 2
                    continue
                end_pos = i
                break
            if re.match(r"\bwhere\b", clean[i:]) and (i == 0 or not (clean[i-1].isalnum() or clean[i-1] in "_'")):
                end_pos = i
                break
            if ch == ":" and clean[i:i+2] != ":=" and colon_pos is None:
                colon_pos = i
        i += 1
    if end_pos is None:
        raise ValueError(f"Could not find := / where for {short_name}")
    binders_str = clean[m.end():colon_pos] if colon_pos is not None else clean[m.end():end_pos]
    concl_str = clean[colon_pos+1:end_pos] if colon_pos is not None else ""
    return kind, binders_str, concl_str


def parse_binders(binders_str: str):
    """Return list of (name, type_str) for top-level binder groups."""
    res = []
    i, n = 0, len(binders_str)
    while i < n:
        while i < n and binders_str[i].isspace():
            i += 1
        if i >= n:
            break
        open_ch = binders_str[i]
        if open_ch not in "([{":
            i += 1
            continue
        close_ch = {"(": ")", "[": "]", "{": "}"}[open_ch]
        depth = 1
        j = i + 1
        while j < n and depth > 0:
            if binders_str[j] == open_ch:
                depth += 1
            elif binders_str[j] == close_ch:
                depth -= 1
            j += 1
        group = binders_str[i+1:j-1].strip()
        # Split top-level `:` inside group
        d = 0
        cpos = None
        for k, ch in enumerate(group):
            if ch in "([{":
                d += 1
            elif ch in ")]}":
                d -= 1
            elif ch == ":" and d == 0:
                cpos = k
                break
        if cpos is not None:
            names_part = group[:cpos].strip()
            ty_part = " ".join(group[cpos+1:].split())
            for nm in names_part.split():
                res.append((nm, ty_part, open_ch))
        else:
            res.append(("_inst", " ".join(group.split()), open_ch))
        i = j
    return res


def strip_let_prefix(s: str) -> str:
    """Return the final conclusion expression after leading `let ... := ...` bindings."""
    # Find the last `let` block's body by splitting lines and taking from the first non-let line
    # after the last `let ` line, or better: track `let` lines.
    lines = [ln.rstrip() for ln in s.splitlines() if ln.strip()]
    # In our theorem statements, every leading `let <name> ... := ...` is at 4-space indent (or top indent),
    # followed by the actual Prop conclusion (`distributionDistance ...`, `AttemptOutcomeTarget ...`, etc.).
    # Find the last line starting with `let ` (after stripping), then advance past its continuation lines
    # (lines that are more indented than the `let ` line or start with `(` / `PTOP.` / etc.).
    # Actually: check if there's a `distributionDistance` or `AttemptOutcomeTarget` or `WalletStoreContractLive`
    # or `=` conclusion; generically, find the minimum indentation of lines starting with `let ` and
    # take from the first line after the last `let ` whose indent <= that min indent!
    let_indices = [idx for idx, ln in enumerate(lines) if ln.lstrip().startswith("let ")]
    if not let_indices:
        return " ".join(s.split())
    let_indent = len(lines[let_indices[-1]]) - len(lines[let_indices[-1]].lstrip())
    for idx in range(let_indices[-1] + 1, len(lines)):
        ind = len(lines[idx]) - len(lines[idx].lstrip())
        if ind <= let_indent:
            return " ".join(" ".join(lines[idx:]).split())
    return " ".join(s.split())


def normalize_conclusion(s: str) -> str:
    return strip_let_prefix(s)


def split_lets(c):
    """Return (ordered list of (name, normalized_body), final_text) for a statement with leading let bindings."""
    lines = [ln.rstrip() for ln in c.splitlines() if ln.strip()]
    idx = [k for k, ln in enumerate(lines) if ln.lstrip().startswith("let ")]
    if not idx:
        return [], " ".join(c.split())
    ind = min(len(lines[k]) - len(lines[k].lstrip()) for k in idx)
    starts = [k for k in idx if len(lines[k]) - len(lines[k].lstrip()) == ind]
    binds = []
    for n, k in enumerate(starts):
        end = starts[n + 1] if n + 1 < len(starts) else None
        body = lines[k:end] if end else lines[k:]
        # the last binding runs on into the final proposition; cut at the first later line with indent <= ind
        cut = len(body)
        for t in range(1, len(body)):
            if len(body[t]) - len(body[t].lstrip()) <= ind:
                cut = t
                break
        txt = " ".join(" ".join(body[:cut]).split())
        m = re.match(r"let\s+(\S+)", txt)
        binds.append((m.group(1) if m else "?", txt))
    return binds, strip_let_prefix(c)


def reachable_changed(bb, ba, fin_a):
    tokre = re.compile(r"[A-Za-z_][\w'.]*")
    da, db = dict(ba), dict(bb)
    changed = {n for n in da if n not in db or da[n] != db[n]} | {n for n in db if n not in da}
    seen, todo = set(), [t for t in tokre.findall(fin_a)]
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        if t in da:
            todo.extend(tokre.findall(da[t]))
    return sorted(n for n in changed if n in seen)


def parse_probe(path):
    res = {}
    for ln in pathlib.Path(path).read_text().splitlines():
        m = re.search(r"PROBE (\S+) explicit=(\d+) prop=(\d+) props=(\S*) data=(\S*)", ln)
        if m:
            res[m.group(1)] = (int(m.group(2)), int(m.group(3)), [x for x in m.group(4).split(",") if x], [x for x in m.group(5).split(",") if x])
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="20995d1cb69")
    ap.add_argument("--headlines", default="build/proofs/selection/HEADLINES.tsv")
    ap.add_argument("--out", default="docs/privacy/PINSTEP-HEADLINE-DIFF.tsv")
    ap.add_argument("--probe", nargs="*", default=[], help="Lean probe outputs (PROBE lines) for the AFTER state")
    args = ap.parse_args()
    probe = {}
    for pf in args.probe:
        probe.update(parse_probe(pf))

    rows = list(csv.DictReader(open(args.headlines, encoding="utf-8"), delimiter="\t"))
    out_rows, final_diffs, raw_diffs, problems = [], 0, 0, []
    for r in rows:
        thm, tip_path = r["theorem"], r["tip_path"]
        short = thm.split(".")[-1]
        before_src = subprocess.check_output(["git", "show", f"{args.base}:{tip_path}"], text=True)
        after_src = pathlib.Path(tip_path).read_text(encoding="utf-8")
        _, b_bind, b_concl = find_decl_header(before_src, short)
        _, a_bind, a_concl = find_decl_header(after_src, short)
        b_list = [x for x in parse_binders(b_bind) if x[2] == "("]
        a_list = [x for x in parse_binders(a_bind) if x[2] == "("]
        b_map = {nm: ty for nm, ty, _ in b_list}
        a_map = {nm: ty for nm, ty, _ in a_list}
        b_names = [nm for nm, _, _ in b_list]
        a_names = [nm for nm, _, _ in a_list]
        dropped = [n for n in b_names if n not in a_map]
        new = [n for n in a_names if n not in b_map]
        retyped = [n for n in a_names if n in b_map and b_map[n] != a_map[n]]
        # Prop classification: AFTER from the Lean probe; BEFORE = AFTER's Prop names + dropped names
        # (every dropped binder is a row proposition `def X ... : Prop`, checked by source grep in the report)
        pr = probe.get(thm)
        if pr:
            if pr[0] != len(a_names):
                problems.append(f"{thm}: probe explicit {pr[0]} != script explicit {len(a_names)}")
            a_prop = pr[2]
            b_prop = [n for n in b_names if n in a_prop or n in dropped]
        else:
            a_prop, b_prop = [], []
        rp = [n for n in retyped if n in a_prop or not pr]
        rd = [n for n in retyped if n not in rp]
        removed = dropped + [f"{n}:{b_map[n]}" for n in rp]
        added = new + [f"{n}:{a_map[n]}" for n in rp]
        retyped_data = [f"{n}: {b_map[n][:60]} -> {a_map[n][:60]}" for n in rd]
        # conclusions
        bb, fb = split_lets(b_concl)
        ba, fa = split_lets(a_concl)
        final_diff = "EMPTY" if fb == fa else "CHANGED"
        raw_diff = "EMPTY" if " ".join(b_concl.split()) == " ".join(a_concl.split()) else "DIFFERS"
        chg = reachable_changed(bb, ba, fa) if raw_diff != "EMPTY" else []
        final_diffs += final_diff != "EMPTY"
        raw_diffs += raw_diff != "EMPTY"
        out_rows.append({
            "module": r["module"], "theorem": thm, "environment": r["environment"],
            "explicit_binders_before": str(len(b_names)), "explicit_binders_after": str(len(a_names)),
            "prop_hyps_before": str(len(b_prop)) if pr else "-", "prop_hyps_after": str(len(a_prop)) if pr else "-",
            "removed": ",".join(removed) or "-", "added": ",".join(added) or "-", "retyped_data_binders": "; ".join(retyped_data) or "-",
            "prop_hyp_names_before": ",".join(b_prop) or "-", "prop_hyp_names_after": ",".join(a_prop) or "-",
            "non_prop_explicit_binders_after": ",".join(pr[3]) if pr else "-",
            "conclusion_after_lets": final_diff, "conclusion_raw_with_lets": raw_diff,
            "let_bindings_changed_and_used_by_conclusion": ",".join(chg) or "-",
        })
    out_path = pathlib.Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(out_rows[0].keys()), delimiter="\t")
        w.writeheader()
        w.writerows(out_rows)
    print(f"Wrote {len(out_rows)} rows to {args.out}; conclusion_after_lets != EMPTY: {final_diffs}; raw (with let-bound helper terms) differs: {raw_diffs}")
    for p in problems:
        print("PROBLEM", p)
    for row in out_rows:
        short = row["theorem"].split(".")[-1]
        if short in ("privacy_browser_page_release", "privacy_rust_page_release"):
            print(f"  {row['theorem']}: explicit {row['explicit_binders_before']}->{row['explicit_binders_after']} prop {row['prop_hyps_before']}->{row['prop_hyps_after']} removed=[{row['removed']}] added=[{row['added']}]")


if __name__ == "__main__":
    main()
