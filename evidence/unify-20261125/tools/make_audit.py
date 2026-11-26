#!/usr/bin/env python3
"""Emit one committed headline check/axiom/type-and-proof-closure audit."""
import argparse,csv,pathlib
parser=argparse.ArgumentParser();parser.add_argument("--per-root",action="store_true");args=parser.parse_args()
p=pathlib.Path('evidence/unify-20261125');rows=list(csv.DictReader((p/'ROOTS.tsv').open(),delimiter='\t'))
def emit(rows):
 s=''.join('import '+m+'\n' for m in dict.fromkeys(r['module'] for r in rows))+'import Lean\n\n'
 for r in rows:s+='#check '+r['headline']+'\n#print axioms '+r['headline']+'\n'
 s+='''
-- Constant traversal follows the prior code rebuild's native-sharing audit.
open Lean Elab Command

elab "#unify_no_rejected_row" : command => do
  let env ← getEnv
  let roots := ['''+',\n    '.join('``'+r['headline'] for r in rows)+''']
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if !seen.contains n then
        seen := seen.insert n
        if let some info := env.find? n then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if seen.contains `I2.StdVecReserveRows72Success then
      throwError "{root}: rejected row occurs in the type/proof constant closure"
    logInfo m!"NO_REJECTED_ROW\\t{root}\\t{seen.toList.length}"

#unify_no_rejected_row
'''
 return s

if args.per_root:
 for module in dict.fromkeys(r['module'] for r in rows):
  (p/'lean'/('UnifyAudit_'+module.replace('.','_')+'.lean')).write_text(emit([r for r in rows if r['module']==module]))
else:
 (p/'lean/UnifyHeadlineAudit.lean').write_text(emit(rows))
