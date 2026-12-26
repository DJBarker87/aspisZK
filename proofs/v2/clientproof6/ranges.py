"""Reuse the PIN-5 range elimination with the encoder's size invariant."""
from pathlib import Path
out = Path("proof6/src")
old = Path("proof5/src/DomainRanges.lean").read_text()
header = old[:old.index("theorem remember")].replace("import DomainEncoding","import BufferShape")
text = header + """
def shape (k : Nat) (x : Block) :=
  Domain.Shape x.1 ∧ Buffer.Fits k x.2.1.slice x.2.2.1 x.2.2.2.1.slice

def agree (k : Nat) (x y : Block) :=
  shape k x ∧ shape k y ∧ x.1 = y.1 ∧ x.2.2.2.2 = y.2.2.2.2
"""
for p,n,k,proj in ((1,8,524288,"1"),(2,3,163840,"2.1")):
    text += f"""
theorem c{p}RunPair (calls : reversals) (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack {n}#usize) (n1 units : Usize)
    (a b : Usize) (le : a.val ≤ b.val) (size : v.val.length = 1024) (x y : Block)
    (rel : agree {k} x y) :
    Sim (agree {k}) (c{p}Run i n v seed job n1 units a b x) (c{p}Run i n v seed job n1 units a b y) := by
  apply simulation (c{p}Iter ..) _ _ _ _ le _ _ rel
  rintro j ⟨d,u,c,s,l,r,o⟩ ⟨d',u',c',s',tail⟩ ⟨⟨hd,h⟩,⟨_,h'⟩,de,eq⟩
  change (l,r,o) = tail at eq
  change d = d' at de
  subst tail; subst d'
  change Domain.Shape d at hd
  simp only [c{p}Step,lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,encode_c{p}_block_into,
    ite_true,Std.bind_assoc,hd.len]
  apply remember
  intro d1 fill
  have good := Domain.stable _ _ _ _ hd size fill
  obtain ⟨z,channels,scratch,left,right,hz⟩ :=
    Buffer.encode{p} calls d1 good job u.slice u'.slice c c' s.slice s'.slice h h'
  simp only [left,right,bind_ok]
  apply same
  intro hashes
  apply same
  rintro ⟨roots,out⟩
  exact pureSim ⟨⟨good,hz⟩,⟨good,hz⟩,rfl,rfl⟩

theorem c{p}Always (calls : reversals) (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) : c{p}After w data seed := by
  intro job _ i _ d u c s l r o run v fill
  have size := (Workspace.workerTable w hw).2.2
  have init : shape {k} (c{p}Start w) := ⟨Domain.constructed w hw,(Buffer.sizes w hw).{proj}⟩
  obtain ⟨_,_,⟨hd,h⟩,_⟩ := c{p}RunPair calls 256#usize 1024#usize w.shared1024.lo_pts seed job
    1024#usize 4#usize 0#usize i (Nat.zero_le _) size (c{p}Start w) (c{p}Start w)
    ⟨init,init,rfl,rfl⟩ (d,u,c,s,l,r,o) run
  change Domain.Shape d at hd
  have good := Domain.stable _ _ _ _ hd size fill
  obtain ⟨z,b,t,left,_,hz⟩ := Buffer.encode{p} calls v good job u.slice u.slice c c s.slice s.slice h h
  rw [hd.len]
  exact ⟨v,z,b,t,left,hz.1.ge⟩

def fit{p} (w : WorkerScratch24) :=
  Buffer.Fits {k} w.c{p}_leaf_bufs.slice w.ch w.scratch.slice

theorem c{p}Replace (calls : reversals) (ws ws' : WorkerScratch24) (bytes : Slice U8) (seed : Seed)
    (a b : Usize) (out : Output) (last : WorkerScratch24)
    (hd : Domain.Shape ws.dom) (h : fit{p} ws) (h' : fit{p} ws')
    (size : ws.shared1024.lo_pts.val.length = 1024)
    (shared : ws.shared1024 = ws'.shared1024) (dom : ws.dom = ws'.dom)
    (leaf : ws.block_leaves = ws'.block_leaves) (sub : ws.sub_buf = ws'.sub_buf)
    (run : c{p}_subtrees_range_24 ws bytes seed a b = .ok (.Ok out,last)) :
    fit{p} last ∧ ∃ last', c{p}_subtrees_range_24 ws' bytes seed a b = .ok (.Ok out,last') := by
"""
    fragment = old.split(f"theorem c{p}Domain")[1]
    fragment = fragment[fragment.index(f"  unfold c{p}_subtrees_range"):fragment.index("#print")]
    text += fragment.replace(f"c{p}Pair ",f"c{p}RunPair calls ").replace(
        "⟨hd,hd',rfl⟩","""⟨⟨hd,h⟩,⟨show Domain.Shape ws'.dom from dom ▸ hd,h'⟩,dom,
          show (ws.block_leaves,ws.sub_buf,alloc.vec.Vec.new U8) = _ by
            unfold other; dsimp only; rw [leaf,sub]⟩""").replace(
        "hz',good,_,eq","hz',⟨_,good⟩,_,_,eq").replace("fun z => z.2.2.2.2.2","fun z => z.2.2").replace(
        "_range_24,ws',le","_range_24,← shared,le")
(out/"WorkRanges.lean").write_text(text+"end V2.ClientProof.Interval\n")
