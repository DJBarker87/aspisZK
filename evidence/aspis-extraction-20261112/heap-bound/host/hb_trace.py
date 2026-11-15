# Status: target not yet established. Same bump allocator and default realloc; log layouts, no heap used by logging.
from pathlib import Path
import sys,re
r=Path(sys.argv[1])
for rel,size in [('programs/r1-cost-probe/src/lib.rs',262144),('programs/aspis-pool/src/processor.rs',32768)]:
 p=r/rel;s=p.read_text()
 if size==262144:
  s=re.sub(r'static ALLOCATOR:solana_program::entrypoint::BumpAllocator=.*?;', 'static ALLOCATOR:HbTraceAllocator=HbTraceAllocator;',s)
 else:
  s+='\n#[cfg(target_os="solana")]\n#[global_allocator]\nstatic HB_POOL_TRACE_ALLOCATOR:HbTraceAllocator=HbTraceAllocator;\n'
 s+='''
// Status: target not yet established. Measurement only, never shipped.
#[cfg(target_os="solana")]
struct HbTraceAllocator;
#[cfg(target_os="solana")]
unsafe impl core::alloc::GlobalAlloc for HbTraceAllocator {
 unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
  let bump = solana_program::entrypoint::BumpAllocator { start: solana_program::entrypoint::HEAP_START_ADDRESS as usize, len: LIMIT };
  let p = core::alloc::GlobalAlloc::alloc(&bump, layout);
  let pos = core::ptr::read_volatile(solana_program::entrypoint::HEAP_START_ADDRESS as *const usize);
  solana_program::log::sol_log_64(0x4842414c4c4f4300, layout.size() as u64, layout.align() as u64, (solana_program::entrypoint::HEAP_START_ADDRESS as usize + LIMIT - pos) as u64, u64::from(!p.is_null()));
  p
 }
 unsafe fn dealloc(&self, _p: *mut u8, _layout: core::alloc::Layout) {}
}
'''.replace('LIMIT',str(size))
 n=p.with_suffix('.rs.new');n.write_text(s);n.replace(p)
