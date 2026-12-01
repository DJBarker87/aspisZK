#!/usr/bin/env python3
"""Retain selected definitions verbatim with source locations, excluding proof bodies."""
import csv,re,subprocess
from pathlib import Path
E=Path(__file__).resolve().parents[1];root=E.parents[1]
selection={r['module']:r['source_path'] for r in csv.DictReader((root/'artefact/selection/SELECTION.tsv').open(),delimiter='\t')}
spec={
'PrivacyGame':'mass uniform SameLaw programmed',
'PrivacyGame5':'Tree real TwoPhase Tape Space G0 G4 T1 idealW Hidden B1',
'AspisPrivacyCertificate50P':'CoinField50 CoinCoord50 PC50 coinsOf50 withCoins50',
'AspisPrivacyCertificate51P':'weightK51',
'AspisPrivacyCertificate55fP':'KeysProduct55',
'AspisPrivacyCertificate63i1':'nonceKey63',
'AspisPrivacyCertificate57cP':'ADrest57 AD57 anchor57 S57 enc57',
'AspisPrivacyCertificate62t0':'treeSupport62 modelSupport62 observationSupport62 Obs62 encodeObs62',
'AspisPrivacyCertificate62t1':'detFinite62',
'AspisPrivacyCertificate63g21':'nativeG063',
'AspisPrivacyCertificate62w20':'baselineInput62',
'ComposeInstance42P':'TCs42 env42 issued42 W42 joint42 gates42',
'ComposeStaged32P':'Environment32 Gates32 lateControl32 render32 ArithmeticCut32 ArithmeticSite32 afterSample32 attemptLaw32 sourceGates32',
'ComposeTerminal31P':'Outcome31 retry31 environment31 call31 callLaw31 Observation31 modelOutput31',
'CallLawPivot':'Publication K',
'CausalPublication8':'PublishedRecord8 OpenedLeaf8 TreeOpening8 QueryOpening8 Publication Serializer8',
'ComposeReplayXd':'publishX',
'ComposeReplayXc':'parentReadsX pathReadsX queryPathsX forestReadsX headReadsX replayLogX',
'ComposeReadback50cP':'pubOf50 publish50',
'AspisPrivacyCertificate62u3':'nativeEmitX62',
'SpecAttempt':'Public',
'SpecAttemptPivot':'geo boundaryValid terminalDegree',
'TypedSpecPivot':'typedColumns geoBase UT sMT VPT rhsT specPassT supportT publishT',
'TypedAssemblyPivot':'publicLawT',
'EndRecord':'endGuard',
'EarlyRows':'Columns cube Degree27',
'ComposeFinalWa':'validCov',
'ComposeStopV':'CovPrefix37',
'ComposeStop45P':'fibre45 poleTC45',
'ComposeArithmetic23P':'helperClear23 helper23 padding23',
'ComposeFinal52bP':'GeoPoint52 ChartPoint52',
'ComposeFinal53':'FamilyInactiveFacts',
'TraceModelP':'PublicShape',
'TraceReadsP':'SelectedShape TerminalShape',
'ComposeArithmetic18P':'CanonicalWords18',
'LinkModel':'TowerBasis',
'SatWallet':'walletNu walletMu',
'SatCall':'earlyResult earlyGuard traceResult traceGuard guard4Result guard4 data call',
'SatClosePayment':'BankCells PaymentBank',
'SatPayment':'publicBytes publicInput rowIndex pre',
'SatFields':'F E base words tower ext',
'SatBoundHundred':'real_payment_privacy_100',
'SatBoundReal':'real_payment_privacy',
'SatEpsFinal':'privacy_one_spend_final_eps',
'SatCloseFinal':'privacy_one_spend_inhabited',
}
start=re.compile(r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:private\s+)?(?:protected\s+)?(def|abbrev|structure|inductive|theorem|lemma)\s+(\S+)')
out=['# Exact declaration dossier\n','Published source 1d87fcb3d6b; source selection is authoritative. The report supplies the ordinary mathematical expansion. These excerpts retain the intervening model, observation, law, hypothesis and call definitions; namespaced context is given by module and source location. Theorem proof bodies are excluded, not their premises.\n']
missing=[];count=0
for mod,names in spec.items():
    p=selection[mod]
    s=subprocess.check_output(['git','show','1d87fcb3d6b:'+p],cwd=root,text=True).splitlines()
    for name in names.split():
        found=[i for i,l in enumerate(s) if (m:=start.match(l)) and m[2].split('.{')[0]==name]
        if not found:missing.append((mod,name));continue
        i=found[0]; j=i+1
        while j<len(s) and not start.match(s[j]) and not s[j].startswith(('#','end ','namespace ','section ','variable ')):
            j+=1
        block='\n'.join(s[i:j]).rstrip()
        # Trim trailing documentation for the next declaration.
        if '\n/--' in block: block=block.split('\n/--')[0].rstrip()
        if start.match(s[i])[1] in ('theorem','lemma'):
            block=re.split(r':=\s*by\b|:=\s*\n',block,maxsplit=1)[0].rstrip()
        out.append(f'## {mod}.{name}\n\nSource: `{p}:{i+1}`\n\n```lean\n{block}\n```\n')
        count+=1
(E/'DECLARATIONS.md').write_text('\n'.join(out))
print('Definitions retained:',count,'unresolved names:',missing)
