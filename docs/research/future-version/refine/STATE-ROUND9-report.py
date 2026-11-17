from pathlib import Path
import re,json,hashlib,subprocess
root=Path('docs/research/future-version'); rec=root/'refine'; lean=root/'lean/refine'
files=list(lean.glob('AspisState*9.lean'))
contracts=sorted(set(re.findall(r'AspisContracts\.[\w.]+','\n'.join(p.read_text() for p in files))))
contractFiles={p:p.read_text() for p in (lean/'contracts').glob('*.lean')}
parts=['# STATE round 9 — premise definitions\n\nStatus: target not yet established.\n\nAll contracts below are reused adopted SDK/runtime/WRITE contracts, with their original definitions unchanged. They are hypotheses about the same primitive interpretations as in P1-ACC round 33. They are not axioms installed by this round. The formulas in the typed #check outputs identify each instantiation. RuntimeFaithfulPool6 is adopted but not used by these source/log results; RuntimeAtomic6 and EntryOwner8 are named **unadopted** hypotheses, unused here. RUNTIME-CUSTODY21 is adopted in prose (OWNER-DECISIONS item 6), but no signer-origin projection or seeded-address signing exclusion is added.\n']
seen=set()
for name in contracts:
 p=next(p for p,s in contractFiles.items() if 'def _root_.'+name in s)
 parts+=['\n## '+name+' — reused adopted\n\nSource: `'+str(p)+'`.\n']
 if p not in seen:parts+=['\n```lean\n'+p.read_text()+'```\n'];seen.add(p)
 else:parts+=['\nFull defining file is printed above.\n']
parts+=['''
## Local source observations and typed values

`h`, `computed`, `accepted`, `read`, `deref`, `parsed`, `lengthRead`, `fit` and `success` are the literal source-function equalities printed in CHECKS. They select actual successful source evaluations; they are not new runtime rows. Typed arbitrary parameters are instructions, AccountInfos, slices, plans, source runtime states and physical states; they do not assert footprint preservation.

For the root-page helper only, `length : len.val = (before page.key).copied_data.deref.val.length` is an explicit local predecessor-length observation, and `fit` is the successful emitted guard. The complete terminal theorem discharges these observations internally: it takes only the original root-entry borrow row and source success plus the reused P1-ACC primitive contracts, reconstructs the created-marker copy length, proves stability across verifier and settlement, and transports lengths through each WRITE. It takes no created-length shortcut or intermediate-state borrow premise.

`CheckedWrites9` and `AllWriteBounds9` are conclusions of the full terminal theorem. Their use as inputs to generic helper lemmas is ordinary proof composition, not a premise added to the terminal theorem. `ReadToken9` is a witness of the actual borrow/dereference/parse triple, derived from each accepted transfer planner. None assumes that tokens or WRITE targets are disjoint from markers.

`nonsigner_cannot_pay9` takes a local non-signing observation. That observation is NOT derived for an arbitrary existing marker and this helper is NOT the System payer-exclusion theorem. `marker_address_is_seeded9` takes only actual address-constructor success.

The unchanged `ExistingMarker8` selects Pool ownership, nonzero data, physical length 208 and successful marker decode. It contains no canonical-address equation or off-curve fact. `EntryOwner8` remains the named round-8 indexed owner equation; P1-ACC round 34 proposes its symmetric orientation and does not adopt it. No theorem here needs either orientation.
''']
(rec/'STATE-ROUND9-PREMISES.md').write_text(''.join(parts))
pin='ea976ef67b6'
rust=subprocess.check_output(['git','-C','/Users/dominic/ZK/.worktrees/aspis-next','show',pin+':programs/aspis-pool/src/nullifier.rs'])
emitted=Path('evidence/aspis-extraction-20261112/x20-disc/host-record/joint-sources/AspisX2/Funs.lean')
inputs={'status':'target not yet established','merged_future_version':'66dc9d04e6b','read_briefs':['/Users/dominic/aspis-lead-infra/prompts/state-'+str(i)+'.txt' for i in range(1,9)],'common_brief':'/Users/dominic/aspis-lead-infra/ASPIS-AGENT-COMMON-20261115.md','source_provenance':[{'path':'programs/aspis-pool/src/nullifier.rs','revision':pin,'sha256':hashlib.sha256(rust).hexdigest(),'address_lines':'146-161','planning_comment_lines':'287-294','finding':'create_with_seed(master, seed, program_id); master is the PDA; source explicitly says no curve test and no bump'},{'path':str(emitted),'sha256':hashlib.sha256(emitted.read_bytes()).hexdigest(),'definition':'AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address','address_lines':'14108-14157'}],'new_trust_premises':[],'RuntimeFaithfulPool6_status':'adopted; unused in new source/log theorems','EntryOwner8_status':'named unadopted; round-34 proposed owner-only clause; unused','RuntimeAtomic6_status':'named unadopted hypothesis with the owner; unused','RUNTIME_CUSTODY21_status':'adopted prose PDA-only signing row; not strengthened to seeded addresses','wallet_actions':False,'rust_or_emission_changes':False}
(rec/'STATE-ROUND9-INPUTS.json').write_text(json.dumps(inputs,indent=2)+'\n')
