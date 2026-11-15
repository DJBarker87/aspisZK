# Status: target not yet established
from pathlib import Path
import sys,hashlib
root=Path(sys.argv[1])
for rel,entry,size in [('programs/r1-cost-probe/src/lib.rs','process_r1_cost_probe_instruction',262144),('programs/aspis-pool/src/processor.rs','process_instruction',32768)]:
 p=root/rel;s=p.read_text();old=f'solana_program::entrypoint!({entry});';assert old in s
 s=s.replace(old,'solana_program::entrypoint!(hb_heap_entry);')
 s+='''
// Status: target not yet established. Measurement copy only. No shipped change.
#[cfg(not(feature="no-entrypoint"))]
fn hb_heap_entry(program_id: &Pubkey, accounts: &[AccountInfo<'_>], data: &[u8]) -> ProgramResult {
    let result = ENTRY(program_id, accounts, data);
    #[cfg(target_os="solana")]
    unsafe {
        let start = solana_program::entrypoint::HEAP_START_ADDRESS as usize;
        let top = start + LIMIT;
        let before = core::ptr::read_volatile(start as *const usize);
        solana_program::log::sol_log_64(0x48424245464f5245, (top-before) as u64, u64::from(result.is_ok()), LIMIT, 0);
        let planted = std::alloc::alloc(std::alloc::Layout::from_size_align(4096, 1).unwrap());
        if !planted.is_null() { core::ptr::write_volatile(planted, 0x48); }
        let after = core::ptr::read_volatile(start as *const usize);
        solana_program::log::sol_log_64(0x4842414654455200, (top-after) as u64, u64::from(result.is_ok()), LIMIT, u64::from(!planted.is_null()));
    }
    result
}
'''.replace('ENTRY(',entry+'(').replace('LIMIT',str(size)).replace('std::alloc::', 'alloc::alloc::' if size==32768 else 'std::alloc::')
 n=p.with_suffix('.rs.new');n.write_text(s);n.replace(p)
 print(rel,hashlib.sha256(p.read_bytes()).hexdigest())
