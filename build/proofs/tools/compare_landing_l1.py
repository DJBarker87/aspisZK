#!/usr/bin/env python3
"""Compare L1 host audit outputs with exact lane and previous landing records.
Usage: compare_landing_l1.py <landing-ledger-directory>
No theorem is inferred from a name/axiom match; statement comparisons are separate.
"""
import csv, hashlib, json, pathlib, re, sys, collections
D=pathlib.Path(sys.argv[1]); A=D/'l1-audits'; R=D/'lane-reference'
norm=lambda s:' '.join(s.split())
canon=lambda a: sorted(re.sub(r'\.\{[^}]*\}', '', x.strip()).removeprefix('AspisX1.').removeprefix('ProverAspis.') for x in a if x.strip())
def parse(text):
    axs=list(re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text))
    names=set(x[1] for x in axs); checks=[]
    pattern=r'(?m)^@?('+ '|'.join(re.escape(x) for x in sorted(names,key=len,reverse=True)) +r')(?:\.\{[^}]*\})?(?=\s|:)'
    starts=list(re.finditer(pattern,text)) if names else []
    # Other #check/#print outputs delimit the statement even when not in the axiom inventory.
    boundaries=list(re.finditer(r"(?m)^(?:@?[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?\s*:|(?:def|theorem|opaque|abbrev|axiom|structure|inductive)\s+\S+)",text))
    occupied={x.start() for x in starts+axs}
    events=sorted([(x.start(),'check',x) for x in starts]+[(x.start(),'axiom',x) for x in axs]+[(x.start(),'boundary',x) for x in boundaries if x.start() not in occupied])
    for i,(pos,kind,m) in enumerate(events):
        if kind!='check':continue
        end=events[i+1][0] if i+1<len(events) else len(text)
        checks.append((m[1],norm(text[pos:end])))
    return checks,[(m[1],[x.strip() for x in re.sub(r'\.\{[^}]*\}', '', (m[2] or '')).split(',') if x.strip()]) for m in axs]
def read(n):return (A/(n+'.out')).read_text()
rows=[]
def add(area,name,statement,axioms,detail=''):
    rows.append((area,name,statement,axioms,detail))
def maps(n):
    checks,axs=parse(read(n));return dict(checks),dict(axs)
for n in sorted(A.glob('*.out')):
    checks,axs=parse(n.read_text());add('inventory',n.stem,'printed checks '+str(len(checks)),'printed axiom lists '+str(len(axs)), 'sorryAx present' if any('sorryAx' in a for _,a in axs) else 'no sorryAx')
expected=('CampaignAudit','CleanAudit','EpschkAudit','ExtractorCheck','FundAxioms','FundAxiomsV10','FundV3Audit','GuardAudit','P4Audit','PrivacyV2Audit','QpcAudit','QpcClearAudit','SatAudit','SatEpsFinalAudit','SatS7Audit','SatStoreAudit','SoundnessV2Audit','SoundnessV2AuditB','UnifyCertificateAudit','UnifyHeadlineAudit','V1Audit')
for n in expected:
    if not (A/(n+'.out')).exists():add('inventory',n,'MISSING','MISSING','not inferred from another binding or an older failed output')

# QPC + guard: compare exact normalised statement SHA256 to lane clean table (including duplicates).
for n in ('QpcAudit','GuardAudit'):
    if not (A/(n+'.out')).exists():continue
    checks,axs=parse(read(n));refs=[r for r in csv.DictReader(open(R/'Qpc-comparison.tsv'),delimiter='\t') if r['audit']==n]
    for i,r in enumerate(refs):
        c=checks[i] if i<len(checks) else ('','');a=axs[i] if i<len(axs) else ('',[])
        add(n,r['declaration'],c[0]==r['declaration'] and hashlib.sha256(c[1].encode()).hexdigest()==r['carried_statement_sha256'], canon(a[1])==canon(r['carried_axioms'].split(',')), 'occurrence '+str(i+1))
# V1 exact lane clean output; emitted namespace spelling may differ, so also compare canonical axiom sets.
if (A/'V1Audit.out').exists():
    cs,ax=maps('V1Audit');rc,ra=parse((R/'V1Audit.out').read_text());ra=dict(ra)
    for name,statement in rc:add('V1Audit',name,cs.get(name)==statement,canon(ax.get(name,[]))==canon(ra[name]))
# SAT table uses full check text and explicit opaque-library constants. This is the Sat binding.
for target,ref in (('SatAudit','SatAudit.tsv'),('SatEpsFinalAudit','SatAudit.tsv'),('SatS7Audit','SatV1.tsv')):
    if not (A/(target+'.out')).exists():continue
    cs,ax=maps(target)
    for r in csv.DictReader(open(R/ref),delimiter='\t'):
        name=r['declaration']
        if name not in ax:continue
        expected=(r.get('logical_axioms','')+';'+r.get('opaque_library_constants','')).split(';') if 'logical_axioms' in r else r['axioms'].split(';')
        add(target,name,cs.get(name)==norm(r['statement']),canon(ax[name])==canon(expected))
# Hypothesis-form main privacy headlines: type-only lane table.
if (A/'PrivacyV2Audit.out').exists():
    cs,ax=maps('PrivacyV2Audit')
    for r in csv.DictReader(open(R/'PrivacyV2Audit.tsv'),delimiter='\t'):
        name=r['declaration'];check=cs.get(name,'');typ=check.split(' : ',1)[-1]
        add('PrivacyV2Audit (hypothesis form)',name,typ==norm(r['elaborated_type']),canon(ax.get(name,[]))==canon(re.split('[;,]',r['axioms'])))
# Optional clear and store modules: compare their own lane axiom records as well.
if (A/'QpcClearAudit.out').exists():
    cs,ax=maps('QpcClearAudit')
    for r in csv.DictReader(open(D.parents[3]/'proofs/privacy/one-payment-relayer/QPCClearAxioms.tsv'),delimiter='\t'):
        add('QpcClearAudit',r['declaration'],'exact source SHA256 matches lane audited file; binder table retained',canon(ax.get(r['declaration'],[]))==canon(r['qualified_axioms'].split(';')))
store_base=D.parents[3]/'proofs/privacy/wallet-store'
if (store_base/'AXIOMS.tsv').exists():
    for r in csv.DictReader(open(store_base/'AXIOMS.tsv'),delimiter='\t'):
        p=D/'l1-outputs'/(r['module']+'.out')
        if not p.exists():continue
        _,a=parse(p.read_text());a=dict(a)
        add('store module',r['declaration'],'source SHA256 pinned; axioms-only output',canon(a.get(r['declaration'],[]))==canon(r['axioms'].split(';')))
if (A/'SatStoreAudit.out').exists():
    cs,ax=maps('SatStoreAudit')
    for r in csv.DictReader(open(store_base/'HEADLINE-AUDIT.tsv'),delimiter='\t'):
        raw=cs.get(r['declaration'],'').split(' : ',1)[-1]
        short=raw
        aliases={
          'PTOP.PrivacyGame.':'PrivacyGame.',
          'PTOP.AspisPrivacyCertificate57cP.':'AspisPrivacyCertificate57cP.',
          'PTOP.AspisPrivacyCertificate51P.':'AspisPrivacyCertificate51P.',
          **{'PTOP.AspisPrivacyCertificate62.'+x:x for x in ('Obs62','nativeG063','baselineInput62','detFinite62','encodeObs62')},
          'PTOP.Satisfier.Payment.':'','PTOP.Satisfier.Native.':'Native.','PTOP.Satisfier.':'', 'Bool.true':'true'}
        for full,alias in aliases.items():short=short.replace(full,alias)
        add('SatStoreAudit',r['declaration'],short==norm(r['printed_type']),'see store module axiom row','raw full-name text differs; comparison shortens only the explicit recorded namespace/Bool.true aliases')

# Fund reference contains rounds: last printed axiom set for each declaration is authoritative.
_,fr=parse((R/'FundV10.txt').read_text());fr=dict(fr)
if (A/'FundAxiomsV10.out').exists():
    _,axs=parse(read('FundAxiomsV10'))
    for name,a in axs:add('FundV10',name,'source SHA256 pinned; axioms-only audit',canon(a)==canon(fr[name]) if name in fr else 'NO LANE ROW')
# Soundness lane JSON: exact axiom set; printer-option differences are not treated as statement equality.
def walk(x):
    if isinstance(x,dict):
        if 'axioms_v2' in x:yield x
        for v in x.values():yield from walk(v)
    elif isinstance(x,list):
        for v in x:yield from walk(v)
refs=list(walk(json.loads((R/'Soundness.json').read_text())))
for n in ('SoundnessV2Audit','SoundnessV2AuditB'):
    if not (A/(n+'.out')).exists():continue
    _,axs=parse(read(n))
    for name,a in axs:
        if name.startswith('AspisRR.RoundKSC5.'):
            add('soundness campaign cross-check',name,'separate CampaignAudit statement comparison',canon(a)==canon(['propext','Classical.choice','Quot.sound']))
            continue
        match=[r for r in refs if r.get('declaration') == name]
        expected=match[0]['axioms_v2'] if len(match)==1 else None
        if isinstance(expected,str):expected=[x.strip() for x in expected.strip('[]').split(',')]
        add('soundness',name,'pinned source; pp options differ',canon(a)==canon(expected) if expected is not None else 'NO LANE ROW')
# Previous landing comparisons: keep statements and axioms separate, record every changed declaration.
for n in ('CampaignAudit','UnifyHeadlineAudit','UnifyCertificateAudit','FundAxioms','P4Audit','CleanAudit','EpschkAudit','ExtractorCheck','GuardAudit'):
    p=D/(n+'.out');p=p if p.exists() else D/'previous-headlines'/(n+'.out')
    if not p.exists() or not (A/(n+'.out')).exists():continue
    cs,ax=maps(n);pc,pa=parse(p.read_text());pa=dict(pa)
    if n == 'V1Audit' and (A/'SatS7Audit.out').exists():
        vc,va=maps('SatS7Audit');cs.update({k:v for k,v in vc.items() if k.startswith('V1Close.PinnedPayment.')});ax.update({k:v for k,v in va.items() if k.startswith('V1Close.PinnedPayment.')})
    for name,a in pa.items():add('previous landing '+n,name,cs.get(name)==dict(pc).get(name) if name in dict(pc) else 'not printed (axioms-only)',canon(ax.get(name,[]))==canon(a))
# Published unified outputs are a second comparison, distinct from the 1 December landing.
for p in sorted((D.parent/'audit').glob('*.out')):
    n=p.stem
    if not (A/(n+'.out')).exists():continue
    cs,ax=maps(n);pc,pa=parse(p.read_text());pc=dict(pc)
    if n == 'V1Audit' and (A/'SatS7Audit.out').exists():
        vc,va=maps('SatS7Audit');cs.update({k:v for k,v in vc.items() if k.startswith('V1Close.PinnedPayment.')});ax.update({k:v for k,v in va.items() if k.startswith('V1Close.PinnedPayment.')})
    for name,a in dict(pa).items():add('published '+n,name,cs.get(name)==pc.get(name) if name in pc else 'not printed (axioms-only)',canon(ax.get(name,[]))==canon(a))
with (D/'AUDIT-COMPARISON-L1.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('area','declaration','statement_matches','axioms_match','detail'));w.writerows(rows)
print(collections.Counter((x[0],str(x[2]),str(x[3])) for x in rows))
