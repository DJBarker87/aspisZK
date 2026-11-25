import PathRows9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding

def carryPairs10 : Array (Usize × Usize) 7#usize :=
  Array.make 7#usize [(1#usize,2#usize),(2#usize,3#usize),(25#usize,26#usize),
    (27#usize,28#usize),(28#usize,29#usize),(30#usize,31#usize),(31#usize,32#usize)]

def carryRow10 (p : Usize × Usize) : PoolV1PairCopyRowLinkV1 :=
  ⟨.SpongeCarry (UScalar.cast .U8 p.1) (UScalar.cast .U8 p.2),
   UScalar.cast .U16 ((p.1.wrapping_mul 16#usize).wrapping_add 11#usize),
   UScalar.cast .U16 (p.2.wrapping_mul 16#usize)⟩

def carryRows10 : List PoolV1PairCopyRowLinkV1 := carryPairs10.val.map carryRow10

def carryVec10 : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from carryRows10 (by simp [carryRows10,carryPairs10,Array.make]; scalar_tac)

#print axioms carryVec10
end I2
