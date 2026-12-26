// Offline calls into the unmodified PIN-6 text. No account or transaction interface.
use sha2::{Digest, Sha256};
use solana_sbpf::{
    ebpf::{MM_INPUT_START as BASE, MM_STACK_START},
    elf::Executable,
    interpreter::Interpreter,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinFunctionDefinition, BuiltinProgram, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm},
};
use std::{fs, ptr::NonNull, sync::Arc};

struct Context {
    memory: MemoryMapping,
    trace: Vec<u8>,
    left: u64,
}
impl ContextObject for Context {
    fn consume(&mut self, n: u64) {
        self.left = self.left.saturating_sub(n);
    }
    fn get_remaining(&self) -> u64 {
        self.left
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.memory)
    }
}

struct ParentSha;
impl BuiltinFunctionDefinition<Context> for ParentSha {
    type Error = std::io::Error;
    fn rust(
        c: &mut Context,
        slices: u64,
        count: u64,
        dest: u64,
        _: u64,
        _: u64,
    ) -> Result<u64, Self::Error> {
        assert_eq!(count, 2);
        let mut input = Vec::new();
        for (addr, size) in [(slices, 34), (slices + 16, 32)] {
            let ptr = c.memory.load::<u64>(addr).unwrap();
            assert_eq!(c.memory.load::<u64>(addr + 8).unwrap(), size);
            for i in 0..size {
                input.push(c.memory.load::<u8>(ptr + i).unwrap() as u8);
            }
        }
        assert_eq!(&input[..2], &[82, 2]);
        let digest = Sha256::digest(&input);
        c.trace.extend(input);
        c.trace.extend(digest);
        for (i, b) in digest.into_iter().enumerate() {
            c.memory.store(b, dest + i as u64).unwrap();
        }
        Ok(0)
    }
}

fn call(
    elf: &Executable<Context>,
    pc: u64,
    args: [u64; 5],
    extra: &[u64],
    data: &mut [u8],
    visits: &mut [usize],
) -> (u64, Vec<u8>) {
    let cfg = elf.get_config();
    let version = elf.get_sbpf_version();
    assert_eq!(cfg.stack_frame_size, 4096);
    let mut stack = vec![0u8; cfg.stack_size()];
    for (slot, v) in stack.chunks_exact_mut(8).zip(extra) {
        slot.copy_from_slice(&v.to_le_bytes());
    }
    let regions = vec![
        elf.get_ro_region(),
        MemoryRegion::new(stack.as_mut_slice() as *mut [u8], MM_STACK_START),
        MemoryRegion::new(data as *mut [u8], BASE),
    ];
    // The three regions are disjoint and their backing stores live until the VM drops.
    let memory = unsafe { MemoryMapping::new(regions, cfg, version).unwrap() };
    let mut ctx = Context {
        memory,
        trace: vec![],
        left: 1_300_000,
    };
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let mut vm = EbpfVm::new(elf.get_loader().clone(), version, &mut ctx, stack.len());
    vm.previous_instruction_meter = 1_300_000;
    let mut regs = vm.registers;
    assert_eq!(regs[10], MM_STACK_START + 4096);
    regs[1..6].copy_from_slice(&args);
    regs[11] = pc / 8;
    let mut interpreter = Interpreter::new(&mut vm, elf, regs, &mut frames);
    loop {
        let slot = interpreter.reg[11] as usize;
        visits[slot] += 1;
        match slot * 8 {
            0x1f760 => assert_eq!(interpreter.reg[6], 0x80000001),
            0x8710 | 0xa570 => assert_eq!(interpreter.reg[0], 0),
            0x9460 | 0xb9e8 | 0xba50 => assert_eq!(interpreter.reg[0], 4),
            _ => (),
        }
        if !interpreter.step() {
            break;
        }
    }
    (vm.program_result.unwrap(), ctx.trace)
}

fn main() {
    let bytes = fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(&bytes)),
        "e164995bde7cf163ab94bff7224abd0a6b7167e751c59fdd2c60314c8b0373ed"
    );
    let mut loader = BuiltinProgram::new_loader(Config {
        enable_stack_frame_gaps: false,
        ..Config::default()
    });
    loader
        .register_definition::<ParentSha>("sol_sha256")
        .unwrap();
    let elf = Executable::from_elf(&bytes, Arc::new(loader)).unwrap();
    assert_eq!(elf.get_sbpf_version(), SBPFVersion::V3);
    elf.verify::<RequisiteVerifier>().unwrap();
    let mut visits = vec![0usize; elf.get_text_bytes().1.len() / 8];
    let fields = fs::read("field.bin").unwrap();
    assert_eq!(fields.len() % 20, 0);
    let mut field_out = vec![];
    for x in fields.chunks_exact(20) {
        for (pc, len) in [(0x1b920, 20), (0x1df08, 40)] {
            let mut buf = vec![0xa5; 24 + 4 + len];
            buf[..20].copy_from_slice(x);
            let (_, trace) = call(
                &elf,
                pc,
                [BASE + 24, BASE, 0, 0, 0],
                &[],
                &mut buf,
                &mut visits,
            );
            assert!(trace.is_empty());
            assert_eq!(&buf[..20], x);
            let tag = u32::from_le_bytes(buf[24..28].try_into().unwrap());
            assert!(tag <= 1);
            field_out.push(tag as u8);
            if tag == 1 {
                field_out.extend_from_slice(&buf[28..]);
            }
        }
    }
    fs::write("vm.field", field_out).unwrap();
    let trees = fs::read("tree.bin").unwrap();
    let mut input = trees.as_slice();
    let mut results = vec![];
    let mut calls = vec![];
    while !input.is_empty() {
        let (kind, n) = (input[0], u64::from(input[1]));
        assert!(matches!(kind, 1 | 2));
        let count = kind as usize;
        let len = 84 + count * (32 + 840 + 32 * if kind == 1 { 307 } else { 347 });
        // indices, roots, 40-byte prefixed nodes, fixed sibling slots
        let mut buf = input[2..2 + len].to_vec();
        input = &input[2 + len..];
        let root = BASE + 84;
        let work = root + 32 * kind as u64;
        let nodes = work + 840 * kind as u64;
        let (status, trace) = if kind == 1 {
            call(
                &elf,
                0x86f8,
                [root, BASE, work, n, nodes],
                &[],
                &mut buf,
                &mut visits,
            )
        } else {
            call(
                &elf,
                0xa540,
                [root, root + 32, BASE, work, work + 840],
                &[n, nodes, nodes + 347 * 32],
                &mut buf,
                &mut visits,
            )
        };
        assert!(matches!(status, 0 | 4 | 8));
        results.push(status as u8);
        results.extend_from_slice(&buf[..84]);
        results.extend_from_slice(&buf[(work - BASE) as usize..(nodes - BASE) as usize]);
        calls.extend_from_slice(&((trace.len() / 98) as u32).to_le_bytes());
        calls.extend(trace);
    }
    fs::write("vm.tree", results).unwrap();
    fs::write("vm.sha", calls).unwrap();
    let text = elf.get_text_bytes().1;
    for (start, bytes) in [
        (0x1b920, 9552),
        (0x1df08, 6448),
        (0x86f8, 3864),
        (0xa540, 5976),
    ] {
        let mut pc = start;
        let (mut reached, mut total) = (0, 0);
        while pc < start + bytes {
            total += 1;
            reached += usize::from(visits[pc / 8] > 0);
            // LDDW consumes two slots in sBPF v3.
            pc += if text[pc] == 0x18 { 16 } else { 8 };
        }
        assert_eq!(pc, start + bytes);
        println!("text+{start:#x}: {reached}/{total} instruction starts");
    }
    for pc in [0x1f760, 0x8710, 0xa570, 0x9460, 0xb9e8, 0xba50] {
        let n = visits[pc / 8];
        assert!(n > 0);
        println!("text+{pc:#x}: {n} visits");
    }
}
