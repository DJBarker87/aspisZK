#!/usr/bin/env python3
"""Extract full #check output from the two captured audit outputs."""
import pathlib, re, sys

if len(sys.argv) != 4:
    raise SystemExit('usage: extract_statements.py FINAL_OUTPUT WALLET_OUTPUT DESTINATION')
names = ['privacy_native_final69_distinct', 'privacy_native_wallet69_charged']
parts = []
for name, filename in zip(names, sys.argv[1:3]):
    text = pathlib.Path(filename).read_text()
    start = re.search(r'(?m)^PTOP\.AspisPrivacyCertificate62\.' + name + r'(?=\s)', text)
    if not start:
        raise ValueError('missing #check output for ' + name)
    end = re.search(r'(?m)^\s*\'[^\n]*\' (?:depends on axioms:|does not depend on any axioms)', text[start.start():])
    if not end:
        raise ValueError('missing axiom delimiter for ' + name)
    statement = text[start.start():start.start() + end.start()].strip()
    if re.search(r'/(?:[^\s:]+/)+[^\s:]+', statement):
        raise ValueError('unexpected path in statement')
    parts.append(statement)
pathlib.Path(sys.argv[3]).write_text('\n\n'.join(parts) + '\n')
