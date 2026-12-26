"""Specialise the prefix invariant and remaining evaluation premise by packing width."""
print("""import ClientWidths
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

def fits (z : Block) := z.2.2.2.2.1.slice.val.length = 1024 ∧
  z.2.2.2.2.2.1.slice.val.length = 256

def sizes (w : WorkerScratch24) :=
  w.block_leaves.slice.val.length = 1024 ∧ w.sub_buf.slice.val.length = 256
""")
for tag,g,width in [('c1',8,512),('c2',3,160)]:
    run = f'{tag}Run 256#usize 1024#usize w.shared1024.lo_pts seed job 1024#usize 4#usize'
    print(f"""
def {tag}Start (w : WorkerScratch24) : Block :=
  (w.dom,w.{tag}_leaf_bufs,w.ch,w.scratch,w.block_leaves,w.sub_buf,alloc.vec.Vec.new U8)

def {tag}Eval (w : WorkerScratch24) (data : Slice U8) (seed : Seed) :=
  data.val.length = {g*16384} ∧ ∀ job, deserialize_{tag}_packed data = .ok (.Ok job) →
    ∀ i : Usize, i.val < 2048 → ∀ d u c s l t o,
    {run}
      0#usize i ({tag}Start w) = .ok (d,u,c,s,l,t,o) →
    ∃ d1 d2 bytes ch scratch,
      BlockDomainF5.fill_block d ⟨1024#usize,w.shared1024.lo_pts⟩
        (Usize.wrapping_mul i 1024#usize) = .ok d1 ∧
      encode_{tag}_block_into_loop0 ⟨0#usize,{g}#usize⟩ d1 job u.slice c s.slice d.len =
        .ok (d2,bytes,ch,scratch) ∧ 1024*{width} ≤ bytes.val.length

theorem {tag}Success (hash : Total) (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) (eval : {tag}Eval w data seed)
    (b : Usize) (le : b.val ≤ 2048) :
    ∃ out last, {tag}_subtrees_range_24 w data seed 0#usize b = .ok (.Ok out,last) ∧
      sizes last ∧ last.shared1024 = w.shared1024 := by
  obtain ⟨job,dec⟩ := Decoding.{tag}Decode data eval.1
  have done : ∃ z, {run}
      0#usize b ({tag}Start w) = .ok z ∧ fits z := by
    apply progress ({tag}Iter ..) fits ({tag}Start w) (widths w hw)
    rintro i hi ⟨d,u,c,s,l,t,o⟩ h ⟨hl,ht⟩
    change l.slice.val.length = 1024 at hl
    change t.slice.val.length = 256 at ht
    obtain ⟨d1,d2,bytes,ch,scratch,fill,encode,room⟩ :=
      eval.2 job dec i (by omega) d u c s l t o h
    obtain ⟨hs,hashed,len⟩ := {tag}Leaves hash aspis_core.r0.merkle.{tag.upper()}_TAG bytes seed
      (Usize.wrapping_mul i 1024#usize) l.slice (by rw [hl]; exact room)
    have out := {tag}Length _ _ _ _ _ _ _ _ _ (Nat.zero_le _) _ _ h
    change o.val.length = 0 + (i.val-0)*(4*32) at out
    have hashes := len.trans hl
    obtain ⟨⟨r,v⟩,inner,lr⟩ := innerFull hash ⟨hs⟩ t o hashes ht (by omega)
    simp only [innerRun] at inner
    simp only [{tag}Step,lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,encode_{tag}_block_into,
      ite_true,fill,encode,hashed]
    exact ⟨(d2,⟨bytes⟩,ch,⟨scratch⟩,⟨hs⟩,r,v),by rw [show {tag}_subtrees_range_24_loop0_loop0
      256#usize ⟨0#usize,4#usize⟩ ⟨hs⟩ t o = .ok (r,v) from inner,bind_ok]; rfl,hashes,lr⟩
  obtain ⟨⟨d,u,c,s,l,t,o⟩,h,good⟩ := done
  have size := (Workspace.workerTable w hw).2.1
  have lower : ¬ 0#usize > b := Nat.not_lt.mpr (Nat.zero_le _)
  have upper : ¬ b > 2048#usize := Nat.not_lt.mpr le
  simp only [{tag}Run,{tag}Start] at h
  refine ⟨o,{{ w with dom := d, {tag}_leaf_bufs := u, ch := c, scratch := s, block_leaves := l, sub_buf := t }},?_,good,rfl⟩
  simp only [{tag}_subtrees_range_24,lower,upper,ite_false,blocks,bind_ok,dec,
    core.result.Result.Insts.CoreOpsTry.branch,lift,alloc.vec.Vec.with_capacity,
    subtreeSize,size,groups,h,uncurry]

#print axioms {tag}Success""")
print("end V2.ClientProof.Interval")
