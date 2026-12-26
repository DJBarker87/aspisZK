"""Lower iterator pipelines to indexing to keep borrowed iterators out of loops."""
def lower(p, cut):
    p = p.replace(cut(p,'    let cap =','    let target'),'''    let mut usable = Vec::new();
    let mut caps = Vec::new();
    for i in 0..notes.len() {
        if notes[i].1 > fee {
            usable.push(i);
            caps.push(cap(notes,fee,i));
        }
    }
    caps.sort_unstable_by(|a,b| b.cmp(a));
''').replace('for c in &caps {','for t in 0..caps.len() { let c = caps[t];')
    p = p.replace(cut(p,'            let mut others','            if cap'),'''            let mut others = Vec::new();
            for r in 0..free.len() {
                if r != pos {others.push(cap(notes,fee,free[r]));}
            }
            others.sort_unstable_by(|a,b| b.cmp(a));
            let mut rest = 0u64;
            for r in 0..slots {if r < others.len() {rest += others[r];}}
''')
    fields = cut(p,'SplitPart {\n            note_cm:', '})\n        .collect();')
    p = p.replace(cut(p,'    let mut parts:', '    parts.sort_by'),'''    let mut parts = Vec::new();
    for j in 0..chosen.len() {
        let i = chosen[j];
        parts.push('''+fields+'''});
    }
''')
    return '''fn cap(notes:&[(String,u32)],fee:u32,i:usize)->u64 { u64::from(notes[i].1 - fee) }
''' + p.replace('cap(i)', 'cap(notes,fee,i)').replace('cap(free[pos])','cap(notes,fee,free[pos])').replace(
        'cap(*chosen.last().unwrap())','cap(notes,fee,chosen[chosen.len()-1])')
