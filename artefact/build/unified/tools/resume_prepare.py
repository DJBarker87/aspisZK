#!/usr/bin/env python3
# Bring a stopped unified build to a new plan: a module keeps its object only if its source sha256 is unchanged
# and every module it depends on keeps its object. Everything else is dropped and compiled again on resume.
import json, pathlib, os, shutil, collections
D = pathlib.Path(os.environ['OFFLOADS']) / 'unified-20261126'
old = json.loads((D / 'plan.json').read_text())['modules']; newp = json.loads((D / 'plan.new.json').read_text()); new = newp['modules']
st = json.loads((D / 'walk.json').read_text()); done = set(st['done'])
bad = {n for n in new if n not in old or old[n]['sha256'] != new[n]['sha256'] or sorted(old[n]['deps']) != sorted(new[n]['deps'])}
rev = collections.defaultdict(list)
for n, v in new.items():
    for d in v['deps']: rev[d].append(n)
q = list(bad)
while q:
    x = q.pop()
    for y in rev.get(x, ()):
        if y not in bad: bad.add(y); q.append(y)
keep = [n for n in st['done'] if n in new and n not in bad]
removed = 0
for n in set(old) | set(new):
    if n in keep: continue
    stem = D / 'objects' / n.replace('.', '/')
    for f in stem.parent.glob(stem.name + '.*') if stem.parent.exists() else []:
        if f.is_file() and f.name.split('.')[0] == stem.name and not (D / 'objects' / (n.replace('.', '/') + '.' + f.name.split('.', 1)[1])).is_dir(): f.unlink(); removed += 1
st['previous_plans'] = st.get('previous_plans', []) + [{'source_revision': st['source_revision'], 'done': len(done), 'failed': st['failed']}]
st.update(source_revision=newp['source_revision'], done=keep, failed=[], status='ready', counter=st['counter'] + 100); st.pop('blocked', None)
(D / ('plan.old-%d.json' % len(st['previous_plans']))).write_text((D / 'plan.json').read_text())
(D / 'plan.json').write_text((D / 'plan.new.json').read_text()); (D / 'plan.new.json').unlink()
(D / 'walk.json').write_text(json.dumps(st, indent=1))
print('modules in the new plan', len(new), '| changed or new sources and their dependants', len(bad), '| objects kept', len(keep), '| object files removed', removed, '| left the plan', len(set(old) - set(new)))
