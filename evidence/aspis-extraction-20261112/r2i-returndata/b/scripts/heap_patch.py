#!/usr/bin/env python3
"""Status: target not yet established. Measurement-only source copy, never shipped."""
import difflib, hashlib, sys
from pathlib import Path
root=Path(sys.argv[1]); receipt=Path(sys.argv[2])
p=root/'programs/r1-cost-probe/src/lib.rs'
old=p.read_text()
assert old.count('solana_program::entrypoint!(process_r1_cost_probe_instruction);')==1
new=old.replace('solana_program::entrypoint!(process_r1_cost_probe_instruction);','solana_program::entrypoint!(r2ib_heap_probe_process_instruction);')
new+='''
// Status: target not yet established. Measurement-only patched copy, never ships.
// The deployed bump allocator never frees. sol_log_64 allocates nothing.
#[cfg(all(not(feature = "no-entrypoint"), target_os = "solana"))]
fn r2ib_heap_probe_process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo<'_>],
    instruction_data: &[u8],
) -> ProgramResult {
    let result = process_r1_cost_probe_instruction(program_id, accounts, instruction_data);
    let position = unsafe { core::ptr::read_volatile(solana_program::entrypoint::HEAP_START_ADDRESS as *const u64) };
    let top = solana_program::entrypoint::HEAP_START_ADDRESS + 256 * 1024;
    let used = if position == 0 { 0 } else { top - position };
    solana_program::log::sol_log_64(0x5232_4942_4845_4150, position, used, u64::from(result.is_ok()), 256 * 1024);
    result
}
'''
receipt.write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='a/programs/r1-cost-probe/src/lib.rs',tofile='b/programs/r1-cost-probe/src/lib.rs')))
tmp=p.with_suffix('.rs.new');tmp.write_text(new);tmp.replace(p)
print('Status: target not yet established')
print('unpatched',hashlib.sha256(old.encode()).hexdigest(),'patched',hashlib.sha256(new.encode()).hexdigest())
