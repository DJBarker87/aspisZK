#!/usr/bin/env python3
"""Read selected focused receipts with grep only; add no build scope.
Redact host paths locally before displaying; never persist raw output.
"""
import os,re,subprocess,sys
labels=sys.argv[1:]
assert labels and all(re.fullmatch(r"j[0-9]+",x) for x in labels)
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
cmd='W="$HOME/project-offloads/codex-pv-v1close/receipts"; '
for label in labels:
 cmd+=f'if test -f "$W/{label}/DONE"; then printf "{label} DONE\\n"; else printf "{label} PENDING\\n"; fi; '
 for name in ('ledger.tsv','failure','output'):
  cmd+=f'if test -f "$W/{label}/{name}"; then grep -h "^" "$W/{label}/{name}"; fi; '
p=subprocess.run(ssh+[cmd],capture_output=True,text=True)
s=re.sub(r'/home/[^/\s]+','BUILD_HOME',p.stdout)
for part in os.environ['BUILD_SSH'].split('@'): s=s.replace(part,'BUILD_ID')
print(s[-60000:])
raise SystemExit(p.returncode)
