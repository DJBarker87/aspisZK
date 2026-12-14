"""Diagnostic greedy chart search. No change to the original guard decision."""
exec(open('guard25.py').read())
s=p.read_text()
i=s.index('fn padding_rank(',s.index('mod trace25 {'))
j=s.index('\n}',i)
s=s[:i]+'''fn padding_rank(raw:&GuardRaw,active:&[u16;64])->bool {
 let mut matrix=[[K::ZERO;106];106]; let mut rank=0;let mut picked=[0usize;106];
 for row in PADDING[..94].iter().map(|&r|r as usize).chain(1..1023) {
   if !inactive(active,row){continue;}
   let mut v=own_k(raw,active,row);
   for k in 0..106 {
     let x=v[k];
     if x==K::ZERO{continue;}
     if matrix[k][k]!=K::ZERO {padding_reduce(&mut v,&matrix[k],x,k);}
     else {padding_scale(&mut v,x.inv(),k);matrix[k]=v;picked[rank]=row;rank+=1;break;}
   }
   if rank==106{break;}
 }
 std::eprintln!("padding rank={} end={:?}",rank,&picked[94..]);
 rank==106
'''+s[j:]
i=s.index(' let mut j=0;let mut ok=true;while j<124',s.index('fn local_chart(',s.index('mod trace25 {')))
j=s.index('\n}',i)
s=s[:i]+'''
 let mut rank=0;let mut picked=[0usize;124];
 for row in OWN[..112].iter().map(|&r|r as usize).chain(1..1023) {
   if SEMANTIC.iter().any(|&x|x as usize%1024==row && (x as usize/1024+16)==lane){continue;}
   let mut v=compensated_column(raw,alpha,active,lane,row,a,b,deps);
   local_reduce(&mut v,matrix,124);
   let mut at=0;while at<124 && v[0][at]==M31::ZERO {at+=1;}
   if at<124 {
     let iv=v[0][at].inv();local_normalize(&mut v,iv,at);matrix[at]=v;
     picked[rank]=row;rank+=1;
   }
   if rank==124 {break;}
 }
 std::eprintln!("lane={} local={} end={:?}",lane,rank,&picked[112..]);
 rank==124
'''+s[j:]
p.write_text(s)
