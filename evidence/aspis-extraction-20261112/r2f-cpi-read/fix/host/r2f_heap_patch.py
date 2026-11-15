#!/usr/bin/env python3
"""Lane R2F: add the heap measurement build (feature pool-heap-measure-audit, exactly the text of commit 093bd37aef4)
to a Pool source tree that lacks it (frozen 3d700effcab, round 2f 17ac974ab2e), or remove it from the fix's tree (to
show that the deployed ELF does not depend on it). Changes only programs/aspis-pool/Cargo.toml and
programs/aspis-pool/src/processor.rs. A tool record, not a proof.
usage: r2f_heap_patch.py add|remove|blank <tree>
  blank: as remove, but the processor.rs block is replaced by as many empty lines as it had, so that every later
  line keeps its number (panic locations, file:line, are compiled into the ELF)."""
import sys
mode, tree = sys.argv[1], sys.argv[2]
ORIG = '#[cfg(not(feature = "no-entrypoint"))]\nsolana_program::entrypoint!(process_instruction);\n\n'
BLOCK = '#[cfg(all(not(feature = "no-entrypoint"), not(feature = "pool-heap-measure-audit")))]\nsolana_program::entrypoint!(process_instruction);\n\n// Heap measurement build (feature `pool-heap-measure-audit`, off in every release build; it enables the SDK\'s\n// `custom-heap` switch, so the `entrypoint!` macro installs no allocator and this module installs the same one). The\n// global allocator is the SDK\'s own `BumpAllocator` on the same region, as `entrypoint!` would install it; it never\n// frees, so the bytes it has handed out when the instruction returns are the instruction\'s heap high-water mark,\n// including the entrypoint\'s account deserialization. They are logged with `sol_log_64(0x48454150, bytes, 0, 0, 0)`\n// ("HEAP") after `process_instruction` returns, on success and on error. Logging changes the compute figure, so\n// compute is never read from this build.\n#[cfg(all(not(feature = "no-entrypoint"), feature = "pool-heap-measure-audit"))]\nsolana_program::entrypoint!(process_instruction_heap_measured_v1);\n\n#[cfg(all(feature = "pool-heap-measure-audit", target_os = "solana"))]\n#[global_allocator]\n#[allow(deprecated)]\nstatic POOL_HEAP_MEASURE_ALLOCATOR_V1: solana_program::entrypoint::BumpAllocator =\n    solana_program::entrypoint::BumpAllocator {\n        start: solana_program::entrypoint::HEAP_START_ADDRESS as usize,\n        len: solana_program::entrypoint::HEAP_LENGTH,\n    };\n\n#[cfg(feature = "pool-heap-measure-audit")]\nfn process_instruction_heap_measured_v1(\n    program_id: &Pubkey,\n    accounts: &[AccountInfo],\n    instruction_data: &[u8],\n) -> ProgramResult {\n    let result = process_instruction(program_id, accounts, instruction_data);\n    #[cfg(target_os = "solana")]\n    {\n        let start = solana_program::entrypoint::HEAP_START_ADDRESS as usize;\n        // The allocator keeps its position (the lowest address handed out) in the first word of the region; zero\n        // means nothing was allocated.\n        let position = unsafe { *(start as *const usize) };\n        let used = if position == 0 { 0 } else { start + solana_program::entrypoint::HEAP_LENGTH - position };\n        solana_program::log::sol_log_64(0x4845_4150, used as u64, 0, 0, 0);\n    }\n    result\n}\n\n'
FEAT = '# The SDK\'s `entrypoint!` installs its default bump allocator unless the program crate enables a feature with this\n# name. Enabled only through `pool-heap-measure-audit`.\ncustom-heap = []\n# Default-off heap measurement build: the same bump allocator, installed by the Pool itself, and one log of the\n# bytes allocated when the instruction returns (its heap high-water mark; the allocator never frees). Logging changes\n# compute, so compute is never read from this build. Never part of a release feature list.\npool-heap-measure-audit = ["custom-heap"]\n'
p = tree + '/programs/aspis-pool/src/processor.rs'
c = tree + '/programs/aspis-pool/Cargo.toml'
s = open(p).read(); t = open(c).read()
if mode == 'add':
    assert s.count(ORIG) == 1 and BLOCK not in s and FEAT not in t
    s = s.replace(ORIG, BLOCK)
    anchor = 'pair-forest-deposit-invariant-audit = ["pair-forest-account-evidence"]\n'
    assert t.count(anchor) == 1
    t = t.replace(anchor, anchor + FEAT)
elif mode in ('remove', 'blank'):
    assert s.count(BLOCK) == 1 and t.count(FEAT) == 1
    filler = '' if mode == 'remove' else '\n' * (BLOCK.count('\n') - ORIG.count('\n'))
    s = s.replace(BLOCK, ORIG + filler)
    t = t.replace(FEAT, '')
else:
    sys.exit('mode')
open(p, 'w').write(s); open(c, 'w').write(t)
print(mode, tree, 'ok')
