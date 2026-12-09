#!/usr/bin/env python3
"""Extract exact explicit binders of every quoted completeness-link theorem from Lean source
and classify every Prop hypothesis by class:
  1. adopted library row
  2. allocation
  3. environment
  4. two implementations of one function
  5. model premise
  6. Aspis fact still assumed (and payment input / execution premise)

Usage:
  python3 tools/cpport/extract_quoted_hyps.py [--markdown]
"""
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
RPL = REPO / "proofs/completeness/real-prover-link"

QUOTED = [
    ("First-call bound (core)", "CpLinkComposedG36.lean", "CpLink.emitted_retrying_freshWallet_complete_g36_of_rows"),
    ("First-call bound + G37b/G32 (transfer)", "CpLinkG37bBridge.lean", "CpLink.emitted_retrying_freshWallet_complete_g36_g37b_transfer"),
    ("First-call bound + G37b/G32 (withdrawal)", "CpLinkG37bBridge.lean", "CpLink.emitted_retrying_freshWallet_complete_g36_g37b_withdrawal"),
    ("Safety (adopted rows)", "CpRowsMain.lean", "CpRows.prove_for_publication_ok_implies_x1_verified_adopted"),
    ("Liveness half — client self-verify (adopted rows)", "CpRowsMain.lean", "CpRows.model_accepted_implies_client_self_verify_ok_adopted"),
    ("Liveness half — general provider (adopted rows)", "CpRowsMain.lean", "CpRows.model_accepted_implies_pa_verify_unobserved_ok_adopted"),
    ("Verifier equivalence (adopted rows)", "CpRowsMain.lean", "CpRows.verify_unobserved_pa_iff_x1_adopted"),
    ("Trace equality 16x1024 (transfer)", "CpTraceBlocks.lean", "CpTrace.compiled_c1_eq_honestTrace_transfer"),
    ("Trace equality 16x1024 (withdrawal)", "CpTraceBlocks.lean", "CpTrace.compiled_c1_eq_honestTrace_withdrawal"),
    ("Composed with PublishedPackWitness (transfer)", "CpTraceComposed.lean", "CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer"),
    ("Composed with PublishedPackWitness (withdrawal)", "CpTraceComposed.lean", "CpTrace.emitted_freshWallet_complete_and_g32_accepts_withdrawal"),
    ("Composed aligned (transfer)", "CpAlignComposed.lean", "CpAlign.emitted_freshWallet_complete_and_g32_accepts_transfer_aligned"),
    ("Composed aligned (withdrawal)", "CpAlignComposed.lean", "CpAlign.emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned"),
    ("Unconditional outcome classification", "CpAlignComposed.lean", "CpAlign.honestCall21_outcome_unconditional"),
]

# Classification of every Prop-sorted binder name
CLASS_MAP = {
    # Adopted library rows (prover owner list, verifier trust map, and 3 owner-adopted on 7 Dec 2026)
    "platform": "adopted library row",
    "mapRow": "adopted library row",
    "contents_exact": "adopted library row",
    "reserve": "adopted library row",
    "hco": "adopted library row",
    "htz": "adopted library row",
    "hrange": "adopted library row",
    "hpair": "adopted library row",
    "sortTotal": "adopted library row",
    "sortAdopted": "adopted library row",
    "dedupTotal": "adopted library row",
    "dedupAdopted": "adopted library row",
    "intoIter": "adopted library row",
    "mt1": "adopted library row",
    "mt2": "adopted library row",
    "mt3": "adopted library row",
    "zRow": "adopted library row",
    "hrev": "adopted library row",
    "htry_arr": "adopted library row",
    "hmap": "adopted library row",
    "hclone": "adopted library row",
    "hopt64": "adopted library row",
    "hunwrap": "adopted library row",
    "guard2": "adopted library row",
    "hmapQ": "adopted library row",
    "hRevSpec": "adopted library row",
    "row32": "adopted library row",
    "row64": "adopted library row",
    "hasref32": "adopted library row",
    "ContractMap": "adopted library row",
    "ContractClone": "adopted library row",
    "ContractOpt": "adopted library row",
    "ContractNe": "adopted library row",
    "ContractAny": "adopted library row",
    "ContractUnwrap": "adopted library row",
    "ContractReserve": "adopted library row",
    "hNePA": "adopted library row",
    "hNeX1": "adopted library row",
    "hAnyPA": "adopted library row",
    "hAnyX1": "adopted library row",
    "hResPA": "adopted library row",
    "hResX1": "adopted library row",
    "hUnwrapPA": "adopted library row",
    "hUnwrapX1": "adopted library row",
    "hMapPA": "adopted library row",
    "hMapX1": "adopted library row",
    "hClonePA": "adopted library row",
    "hCloneX1": "adopted library row",
    "hOptEqPA": "adopted library row",
    "hOptEqX1": "adopted library row",
    "hPairNe": "adopted library row",
    "hSort": "adopted library row",
    "hDedup": "adopted library row",
    "hDigTotal": "adopted library row",

    # Allocation
    "reserve72": "allocation",
    "hAlloc57": "allocation",
    "halloc": "allocation",
    "havail8": "allocation",
    "haw": "allocation",
    "hae": "allocation",
    "hSmallX1": "allocation",
    "hSmallPA": "allocation",
    "hBufX1": "allocation",
    "hBufPA": "allocation",
    "hBoxX1": "allocation",
    "hBoxPA": "allocation",
    "hAlloc": "allocation",
    "hBox": "allocation",

    # Environment
    "hres_agree": "environment",
    "hEnv": "environment",

    # Two implementations of one function
    "hd": "two implementations of one function",

    # Model premise / payment input / execution premise
    "hpre": "model premise",
    "hcons": "model premise",
    "himg": "model premise",
    "hnbad": "model premise",
    "hncoinc": "model premise",
    "hmodel": "model premise",
    "hwh": "model premise",
    "hok": "model premise",
    "hpay": "model premise",
    "hcompile": "model premise",
    "h": "model premise",
    "returned": "model premise",
    "htg": "model premise",

    # Aspis fact still assumed (unemitted wallet check, or hPrecheck/hNoTerm on unaligned theorems)
    "hwallet": "Aspis fact still assumed",
    "hPrecheck": "Aspis fact still assumed",
    "hNoTerm": "Aspis fact still assumed",
}

DATA_BINDERS = {
    "c", "st", "wrap32", "wrap64", "failure", "fallback", "pc", "p", "w_rust", "ctx", "s",
    "D", "slicer", "ms", "decodeAttempt", "H_dig", "d", "d1", "d2", "h1", "h2", "H", "H2",
    "pub", "proof", "compiled", "result", "published", "st'", "store", "store'", "ep", "ep'",
    "ent", "provider", "input", "X", "c_bad", "b", "out", "Store", "E", "P", "S", "t",
    "M_prior", "a₀", "pG4d", "H_d", "d_pa", "d_x1", "h_pa", "h_x1", "ev",
    "entered", "entropy", "entropy'", "keys", "stStore",
}

CONCLUSION_ASSUMED = {
    "CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer":
        "Pack/accepts clause in the conclusion quantifies over `pw : PublishedPackWitness` (carries `hnotRef`, `hpub`, `hvecs`, `hq_eq`, canonical bounds, and `CoreAndStageDAlign` — ASSUMED, not proved).",
    "CpTrace.emitted_freshWallet_complete_and_g32_accepts_withdrawal":
        "Pack/accepts clause in the conclusion quantifies over `pw : PublishedPackWitness` (carries `hnotRef`, `hpub`, `hvecs`, `hq_eq`, canonical bounds, and `CoreAndStageDAlign` — ASSUMED, not proved).",
    "CpAlign.emitted_freshWallet_complete_and_g32_accepts_transfer_aligned":
        "Pack/accepts clause in the conclusion is conditional on `ModelCoreAlign` (Checks 3-11 + `front_openings_eq` + `merged_slots_eq`, 10 open PVSim-vs-G32 arithmetic/encoding stages — ASSUMED, not proved) and `VerifBridgeInputs` (`hvecs`, `hq_eq`, canonical bounds, `cert_eq` — ASSUMED, not proved).",
    "CpAlign.emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned":
        "Pack/accepts clause in the conclusion is conditional on `ModelCoreAlign` (Checks 3-11 + `front_openings_eq` + `merged_slots_eq`, 10 open PVSim-vs-G32 arithmetic/encoding stages — ASSUMED, not proved) and `VerifBridgeInputs` (`hvecs`, `hq_eq`, canonical bounds, `cert_eq` — ASSUMED, not proved).",
}

def extract_binders(path: pathlib.Path, short_name: str):
    text = path.read_text(encoding="utf-8")
    m = re.search(rf'^theorem\s+{re.escape(short_name)}\b', text, re.M)
    if not m:
        raise SystemExit(f"theorem {short_name} not found in {path}")
    pos = m.end()
    # Scan top-level binders until top-level ':' (at paren/brace/bracket depth 0)
    binders = []
    n = len(text)
    i = pos
    while i < n:
        # skip whitespace and comments
        while i < n:
            if text[i].isspace():
                i += 1
            elif text[i:i+2] == "--":
                nl = text.find("\n", i)
                i = n if nl == -1 else nl + 1
            elif text[i:i+2] == "/-":
                end = text.find("-/", i + 2)
                i = n if end == -1 else end + 2
            else:
                break
        if i >= n or text[i] == ":":
            break
        if text[i] in "({[":
            open_ch = text[i]
            close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if text[j:j+2] == "--":
                    nl = text.find("\n", j)
                    j = n if nl == -1 else nl + 1
                    continue
                if text[j] == open_ch:
                    depth += 1
                elif text[j] == close_ch:
                    depth -= 1
                j += 1
            chunk = text[i+1:j-1].strip()
            # split at top-level ':'
            d = 0
            colon = -1
            for k, ch in enumerate(chunk):
                if ch in "({[": d += 1
                elif ch in ")}]": d -= 1
                elif ch == ":" and d == 0:
                    colon = k
                    break
            if colon != -1:
                names = chunk[:colon].strip().split()
                ty = re.sub(r"\s+", " ", chunk[colon+1:].strip())
                for nm in names:
                    binders.append((open_ch, nm, ty))
            i = j
        else:
            # bare binder name? shouldn't happen in our theorems
            j = i
            while j < n and not text[j].isspace() and text[j] not in ":({[":
                j += 1
            i = j
    return binders

def main():
    md_mode = "--markdown" in sys.argv
    unknown = set()
    for label, fname, full_name in QUOTED:
        short = full_name.split(".")[-1]
        fp = RPL / fname
        if not fp.is_file():
            continue
        binders = extract_binders(fp, short)
        by_cls = {
            "adopted library row": [],
            "allocation": [],
            "environment": [],
            "two implementations of one function": [],
            "model premise": [],
            "Aspis fact still assumed": [],
        }
        data_list = []
        for kind, nm, ty in binders:
            if nm in CLASS_MAP:
                by_cls[CLASS_MAP[nm]].append((nm, ty))
            elif nm in DATA_BINDERS or kind in "{[":
                data_list.append((nm, ty))
            else:
                unknown.add((full_name, nm, ty))
        if md_mode:
            total_h = sum(len(v) for v in by_cls.values())
            print(f"### `{full_name}` (`{fname}`)")
            print(f"*{label}* — **{total_h} explicit hypotheses** ({len(data_list)} data/type binders omitted):")
            for cls, items in by_cls.items():
                if items:
                    names = ", ".join(f"`{nm}`" for nm, _ in items)
                    print(f"- **{cls}** ({len(items)}): {names}")
            if full_name in CONCLUSION_ASSUMED:
                print(f"- **Aspis fact still assumed (inside conclusion)**: {CONCLUSION_ASSUMED[full_name]}")
            print()
        else:
            counts = {k: len(v) for k, v in by_cls.items() if v}
            print(f"{full_name}: total_hyps={sum(counts.values())} {counts}")
    if unknown:
        print("UNCLASSIFIED BINDERS:", file=sys.stderr)
        for u in sorted(unknown):
            print(" ", u, file=sys.stderr)
        sys.exit(1)

if __name__ == "__main__":
    main()
