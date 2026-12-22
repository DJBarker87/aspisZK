import Output
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def blockPad (p : List U8) (x y : Block) :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
  x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2.1 = y.2.2.2.2.1 ∧
  paired p x.2.2.2.2.2 y.2.2.2.2.2

abbrev Seed := Array U8 32#usize
abbrev Pack (k : Usize) := Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize)
  4#usize) k

theorem secondInner (i : Usize) (v : Roots) (lo hi : Usize) (s : Roots × Output) :
    c2_subtrees_range_24_loop0_loop0 i ⟨lo,hi⟩ v s.1 s.2 = innerRun i v lo hi s := by
  with_unfolding_all rfl

theorem c1Pad (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack 8#usize) (n1 units : Usize) (p : List U8)
    (a b : Usize) (le : a.val ≤ b.val) (x y : Block) (rel : blockPad p x y) :
    Sim (blockPad p) (c1Run i n v seed job n1 units a b x) (c1Run i n v seed job n1 units a b y) := by
  apply simulation (c1Iter ..) _ _ _ _ le _ _ rel
  rintro j ⟨d,u,c,s,l,r,o⟩ ⟨d',u',c',s',l',r',o'⟩ h
  simp only [blockPad,paired] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,old⟩ := h
  simp only [c1Step,lift,bind_ok,uncurry]
  apply same
  rintro ⟨d1,u1,c1,s1,l1⟩
  apply thenSim (innerPad i _ p units (_,o) (_,o') ⟨rfl,old⟩)
  exact fun _ _ e => pureSim ⟨rfl,rfl,rfl,rfl,rfl,e⟩

theorem c2Pad (i n : Usize) (v : alloc.vec.Vec aspis_core.field.CM31)
    (seed : Seed) (job : Pack 3#usize) (n1 units : Usize) (p : List U8)
    (a b : Usize) (le : a.val ≤ b.val) (x y : Block) (rel : blockPad p x y) :
    Sim (blockPad p) (c2Run i n v seed job n1 units a b x) (c2Run i n v seed job n1 units a b y) := by
  apply simulation (c2Iter ..) _ _ _ _ le _ _ rel
  rintro j ⟨d,u,c,s,l,r,o⟩ ⟨d',u',c',s',l',r',o'⟩ h
  simp only [blockPad,paired] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,old⟩ := h
  simp only [c2Step,lift,bind_ok,uncurry]
  apply same
  rintro ⟨d1,u1,c1,s1,l1⟩
  apply thenSim (innerPad i _ p units (_,o) (_,o') ⟨rfl,old⟩)
  exact fun _ _ e => pureSim ⟨rfl,rfl,rfl,rfl,rfl,e⟩

theorem foldedPad (seed : Seed) (job : Array (Array speed_kernels.m31_simd.M31x4 256#usize) 3#usize)
    (active : Usize) (p : List U8) (a b : Usize) (le : a.val ≤ b.val)
    (x y : WorkerScratch24 × Output) (rel : paired p x y) :
    Sim (paired p) (foldedRun seed job active a b x) (foldedRun seed job active a b y) := by
  apply simulation (foldedIter ..) _ _ _ _ le _ _ rel
  rintro j ⟨ws,o⟩ ⟨ws',o'⟩ ⟨eq,old⟩
  change ws = ws' at eq
  subst ws'
  simp only [foldedStep,lift,bind_ok,uncurry]
  apply same
  intro
  apply same
  intro
  apply thenSim (extend p o o' old _)
  exact fun _ _ e => pureSim ⟨rfl,e⟩

#print axioms c1Pad
#print axioms c2Pad
#print axioms foldedPad
end V2.ClientProof.Interval
