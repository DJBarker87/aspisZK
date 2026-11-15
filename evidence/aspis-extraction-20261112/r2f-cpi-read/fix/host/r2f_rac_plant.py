#!/usr/bin/env python3
"""Lane R2F, teeth of gate (viii') account-sensitive (tool record, not a proof): two planted violations in a copy of
the fix's tree (only programs/aspis-pool/src/pair_forest.rs changes; the planted tree is emitted by Charon to LLBC):
  P1 moved read: in the deposit's genesis-page preparation, the page's lamports are read BEFORE the page's creation
     (which passes the page writable) and used AFTER it (a comparison);
  P2 post-call read: in the checkpoint handler, the checkpoint's lamports are read directly AFTER its creation (which
     passes it writable), not from the creation's copy.
The gate must report both and fail. usage: r2f_rac_plant.py <tree>"""
import sys
p = sys.argv[1] + '/programs/aspis-pool/src/pair_forest.rs'
s = open(p).read()
a = """                let page_copy = create_or_allocate_pda_copy_v1(
                    runtime,
                    payer,
                    current_page,"""
assert s.count(a) == 1
s = s.replace(a, """                let planted_page_lamports_before = current_page.lamports();
                let page_copy = create_or_allocate_pda_copy_v1(
                    runtime,
                    payer,
                    current_page,""")
a = """                require_program_owned_zeroed_copy_v1(
                    current_page,
                    &page_copy,"""
assert s.count(a) == 1
s = s.replace(a, """                if planted_page_lamports_before == u64::MAX {
                    return Err(PoolV1ProgramError::InvalidFreshAccount.into());
                }
                require_program_owned_zeroed_copy_v1(
                    current_page,
                    &page_copy,""")
a = """    // Round 2f: the zeroed check, on the creation's copy if the checkpoint was created and on the account otherwise"""
assert s.count(a) == 1
s = s.replace(a, """    if checkpoint.lamports() == u64::MAX {
        return Err(PoolV1ProgramError::InvalidFreshAccount.into());
    }
""" + a)
open(p, 'w').write(s)
print('planted P1, P2 in', p)
