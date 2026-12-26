"""Lift reset through the range decoder and its error exits."""
from pathlib import Path
v2 = Path(__file__).resolve().parents[1]
s = (v2/'clientproof3/ClientFolded.lean').read_text()
print(s.split('-- The evaluator')[0].replace('import ClientActive','import ClientCommitments'))
for tag in ('c1','c2'):
    print(s[s.index('theorem foldedBuffers'):s.index('    obtain ⟨fib,hf')].replace(
        'folded',tag).replace('    (input : SameInputs ws ws\')',f"""    (shared : ws.shared1024 = ws'.shared1024) (dom : ws.dom = ws'.dom)
    (ch : ws.ch = ws'.ch) (scratch : ws.scratch = ws'.scratch)
    (leaves : ws.{tag}_leaf_bufs = ws'.{tag}_leaf_bufs)
    (size : ws.block_leaves.slice.val.length = ws'.block_leaves.slice.val.length)
    (sub : ws.sub_buf.slice.val.length = ws'.sub_buf.slice.val.length)"""))
    print(f"""    obtain ⟨i,hi,run⟩ := returned run
    obtain ⟨units,hu,run⟩ := returned run
    obtain ⟨⟨d,u,c,s,w,t,o⟩,hz,hend⟩ := returned run
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    let initial : Block := (ws.dom,ws.{tag}_leaf_bufs,ws.ch,ws.scratch,ws.block_leaves,
      ws.sub_buf,alloc.vec.Vec.new U8)
    let other : Block := (ws'.dom,ws'.{tag}_leaf_bufs,ws'.ch,ws'.scratch,ws'.block_leaves,
      ws'.sub_buf,alloc.vec.Vec.new U8)
    obtain ⟨⟨d',u',c',s',w',t',o'⟩,hz',_,_,_,_,_,_,eq⟩ :=
      {tag}Reset i ws.shared1024.len ws.shared1024.lo_pts seed job ws.shared1024.len units
        a b (Nat.le_of_not_lt le) initial other ⟨dom,leaves,ch,scratch,size,sub,rfl⟩
        (d,u,c,s,w,t,o) hz
    change o = o' at eq
    subst o'
    simp only [{tag}Run,other] at hz'
    refine ⟨{{ ws' with dom := d', {tag}_leaf_bufs := u', ch := c', scratch := s',
                            block_leaves := w', sub_buf := t' }},?_⟩
    simp only [{tag}_subtrees_range_24,← shared,le,okB,ite_false,hlim,bind_ok,decode,
      core.result.Result.Insts.CoreOpsTry.branch,hi,lift,alloc.vec.Vec.with_capacity,hu,hz',uncurry]

#print axioms {tag}Buffers""")
print('end V2.ClientProof.Interval')
