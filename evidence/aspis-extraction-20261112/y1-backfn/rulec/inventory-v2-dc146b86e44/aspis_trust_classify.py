#!/usr/bin/env python3
"""Deterministic trust-row classifier for an emission's externals.tsv (Stream A lead, 2026-11-15).
Keys on the FULL Rust path (substring rules, most specific first), never on crate + last segment.
Usage: aspis_trust_classify.py <externals.tsv> <out.tsv>  -> prints unmapped rows (must be 0)."""
import csv,sys
R=[ # (predicate on full rust_path and x7 class, row, note) -- most specific first
 (lambda p,c: c=='write boundary', 'AccountWriteBoundary','write boundary instantiation'),
 (lambda p,c: c=='CPI read boundary' or p.startswith('aspis_pool::account_write::invoke_'), 'RuntimeCpi + S2TrustedSdkBorrow','CPI read-back boundary, form 4'),
 (lambda p,c: c=='runtime wrapper', 'RuntimeStackHeight','stack-height wrapper'),
 (lambda p,c: p.startswith('aspis_'), 'GAP','Aspis code with no body: never a row'),
 (lambda p,c: 'program::invoke' in p, 'RuntimeCpi','callee semantics + refreshed post-state'),
 (lambda p,c: 'set_return_data' in p or 'get_return_data' in p, 'RuntimeReturnData',''),
 (lambda p,c: 'sysvar::rent' in p or p.startswith('solana_rent'), 'RuntimeRent','cluster rent parameters by value; SDK arithmetic'),
 (lambda p,c: 'sysvar::clock' in p or 'solana_clock' in p, 'RuntimeClockSlotBinding',''),
 (lambda p,c: 'solana_msg::sol_log' in p, 'RuntimeLog',''),
 (lambda p,c: 'sha256_hasher::hashv' in p, 'RuntimeSha256Value',''),
 (lambda p,c: 'find_program_address' in p or 'create_program_address' in p or 'create_with_seed' in p, 'SdkAddressDerivation',''),
 (lambda p,c: 'system_interface::instruction' in p or 'AccountMeta' in p, 'SdkInstructionBuilders',''),
 (lambda p,c: 'sdk_ids' in p or 'from_str_const' in p or 'STACK_HEIGHT' in p, 'SdkConstant','by value, checked by hash'),
 (lambda p,c: p.startswith('solana_account_info') or p.startswith('core::cell') or p=='alloc::rc::Rc', 'S2TrustedSdkBorrow',''),
 (lambda p,c: p.startswith('solana_pubkey') or p.startswith('solana_hash') or p.startswith('solana_program_error'), 'SdkTypeModels (HM-A)',''),
 (lambda p,c: 'core::option' in p or 'core::result' in p or 'bool}::then_some' in p, 'CoreOptionResultCombinators (HM-C)',''),
 (lambda p,c: 'Iterator::any' in p or ('slice::iter' in p and '::any' in p), 'CoreIteratorAny',''),
 (lambda p,c: 'ChunksExactMut' in p or 'chunks_exact_mut' in p or 'slice::iter' in p and 'Chunks' in p or '{[T]}::chunks' in p or 'core::array::iter' in p, 'CoreSliceIteratorModel (HM-B)',''),
 (lambda p,c: p.startswith('core::array') or 'core::slice::{[T]}::' in p, 'CoreArraySliceOps (HM-D)',''),
 (lambda p,c: 'core::hint' in p or 'ops::range' in p or 'core::str' in p, 'TrustedStd',''),
 (lambda p,c: p.startswith('alloc::vec') or p.startswith('alloc::boxed') or 'TryReserveError' in p, 'AllocatorABICompilerSourceToELF + TrustedStd',''),
 (lambda p,c: 'MaybeUninit' in p, 'NONE (type referenced by no emitted definition)',''),
]
src,out=sys.argv[1],sys.argv[2]
rows=list(csv.DictReader(open(src),delimiter='\t')); un=[]
with open(out,'w') as f:
    f.write('rust_path\tkind\tx7_class\ttrust_row\tnote\taspis_callers\n')
    for r in rows:
        p,c=r['rust_path'],r['class']
        hit=next(((row,note) for pred,row,note in R if pred(p,c)),('UNMAPPED',''))
        if hit[0]=='UNMAPPED': un.append(p)
        f.write('\t'.join([p,r['kind'],c,hit[0],hit[1],r.get('aspis_callers (file:line of the call)','')[:300]])+'\n')
print(len(rows),'rows;',len(un),'unmapped'); [print('  UNMAPPED',u) for u in un]
