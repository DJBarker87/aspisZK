"""Compare each projected fold to a direct E-valued sum on the host."""
import os, importlib
mode=os.environ.get("MODE","rho")
wide=importlib.import_module("terminal_"+mode)
p=wide.p
s=p.read_text()
i=s.index('    Ok(FoldSums{lhs1:combine(')
j=s.index('\n}',i)
s=s[:i]+'''    let mut direct=FoldSums{lhs1:E::ZERO,rhs1:E::ZERO,rhs2:E::ZERO};
    for i in 0..QUERIES {
        let q=&openings[i*OPENING..(i+1)*OPENING];
        let point=p.queries[i] as usize;
        let value=crate::verifier::circle_fold(p.alpha[0],point,crate::fast_dots::four_dots(q,g));
        let slot:[E;4]=core::array::from_fn(|j|field(&q[672..800],j));
        let line=crate::verifier::line_fold(p.alpha[1],point/4,slot);
        direct.lhs1=direct.lhs1.add(value.mul(w[i]));
        direct.rhs1=direct.rhs1.add(slot[point%4].mul(w[i]));
        direct.rhs2=direct.rhs2.add(line.mul(w[i]));
    }
    assert!(w[1].c1()!=K::ZERO);
    assert_eq!(combine(low.lhs1,high.lhs1),direct.lhs1);
    assert_eq!(combine(low.rhs1,high.rhs1),direct.rhs1);
    assert_eq!(combine(low.rhs2,high.rhs2),direct.rhs2);
    Ok(direct)'''+s[j:]
p.write_text(s)
driver=open('terminal_inverse_check.rs').read().replace("inverse/stage2-fixtures",mode+"/stage2-fixtures")
i=driver.index('        let at =')
j=driver.index('        let statement',i)
driver=driver[:i]+'''        let at = N+84039;
        assert_eq!(bytes.len(),N+84923);
        assert!(bytes[..at]==previous[..at]);
        assert!(bytes[at..at+384]!=previous[at..at+384]);
        assert!(bytes[at+384..]==previous[at+384..]);
'''+driver[j:]
i=driver.index('        for i in at..')
j=driver.index('        count +=',i)
driver=driver[:i]+driver[j:]
driver=driver[:driver.index('    println!')]+'''    println!("8 direct fold comparisons passed and 8 previous certificates rejected");
}
'''
open('stage/proofs/emission/r1-cost-probe/src/bin/terminal_check.rs','w').write(driver)
