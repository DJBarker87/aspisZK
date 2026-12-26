"""Prove scratch independence of both translated commitment loops."""
from pathlib import Path
v2 = Path(__file__).resolve().parents[1]
s = (v2/'clientproof3/ClientActive.lean').read_text()
print(s.replace('import Folded','import ClientScratch').replace('194#','546#').replace(
    'hash_c2','hash_c1').replace('fillActive','fillFirst').replace('activeHash','firstHash').split(
    'end V2.ClientProof.Interval')[0])
for tag, groups, hashfn in [('c1',8,'firstHash'),('c2',3,'activeHash')]:
    print(f"""
theorem {tag}Reset (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack {groups}#usize) (n1 units : Usize)
    (a b : Usize) (le : a.val ≤ b.val) (x y : Block) (rel : resetBlock x y) :
    Sim resetBlock ({tag}Run i n v seed job n1 units a b x) ({tag}Run i n v seed job n1 units a b y) := by
  apply simulation ({tag}Iter ..) _ _ _ _ le _ _ rel
  rintro j ⟨d,u,c,s,l,r,o⟩ ⟨d',u',c',s',l',r',o'⟩ h
  simp only [resetBlock] at h
  obtain ⟨rfl,rfl,rfl,rfl,len,sub⟩ := h
  simp only [{tag}Step,lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,encode_{tag}_block_into,
    ite_true,Std.bind_assoc]
  apply same
  intro
  apply same
  rintro ⟨d1,u1,c1,s1⟩
  apply thenSim ({hashfn} _ _ _ _ _ _ len)
  rintro hashes _ rfl
  apply thenSim (subtreeReset i _ units (r,o) (r',o') sub)
  exact fun _ _ e => pureSim ⟨rfl,rfl,rfl,rfl,rfl,e⟩

#print axioms {tag}Reset""")
print('end V2.ClientProof.Interval')
