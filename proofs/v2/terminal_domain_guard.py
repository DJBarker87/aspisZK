"""Space out the three extra positions used only by the 22-point rank checks."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/prover.rs')
s=p.read_text()
i=s.index('        let mut next=0;',s.index('let mut guard_q='))
j=s.index('    #[cfg(feature="r1p-check")]',i)
s=s[:i]+'''        for i in queries.len()..22 {
            let mut next=(7919*i as u32+12345)%aspis_core::r0::FIBRE_COUNT as u32;
            while guard_q[..i].iter().any(|u|u/4==next/4) {
                next=(next+4)%aspis_core::r0::FIBRE_COUNT as u32;
            }
            guard_q[i]=next;
        }
        let tr=trace_guard(&w,&sem.alpha,&guard_q);
        let gd=guard4::check(&w,&sem.alpha,&weights,gamma,alpha0,alpha1,&guard_q);
        std::eprintln!("spaced trace={} guard4={}",tr.is_ok(),gd);
        tr?;
        if !gd{return Err(semantic_error(SError::ActivePole));}
''' +s[j:]
p.write_text(s)
