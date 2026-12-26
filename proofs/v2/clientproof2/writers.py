"""Specialise the slice transfers to the distinct state and rate arrays."""
from pathlib import Path
import re

base = Path(__file__).resolve().parent.parent
source = (base / "funds3/Poseidon24Match.lean").read_text().splitlines(True)
def part(a, b):
    return ''.join(source[a-1:b])

print("""import WriteBlock
import ClientLeaves
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std Result AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open aspis_statement.poseidon24
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096""")
print(part(378, 397))
print("""
def finishBlock (t : CTrace) (k : Usize) (s : State) (a : Rate) : Result (Words × CTrace) := do
  let (v,u) ← write_permutation_24 t k s a
  let d ← firstTen v
  .ok (d,u)

def zeros := List.replicate 10 (0#u32)
theorem splitInput (l r : Words) (t : CTrace) (k : Usize) :
    ∃ s : State, ∃ a : Rate,
      s.val = zeros ++ r.val ++ List.replicate 4 (0#u32) ∧
      a.val = l.val ++ List.replicate 4 (0#u32) ∧
      write_node_24 t k l r = (do
        let w ← Array.update s 23#usize aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        finishBlock t k w a) ∧
      ∀ occ, write_pair_leaf_24 t k l r occ = (do
        let v ← Array.update s 22#usize (if occ then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO)
        let w ← Array.update v 23#usize PAIR_LEAF_COMPRESSION_TWEAK
        finishBlock t k w a) := by""")
print(re.sub(r'\b24\b','14',part(1675,1722).replace('replicate 14 ', 'replicate 4 ')))
print("""  let st1 := Array.repeat 24#usize aspis_core.field.M31.ZERO
  let z : Words := Array.repeat 10#usize aspis_core.field.M31.ZERO
  have hs : st1.val = z.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by rfl""")
print(part(1724,1775).replace('l.val','z.val').replace('l.property','z.property').replace('hst1Val','hs'))
print("""  unfold st1 at hIdx2
  refine ⟨st2,back1 s2,by rw [hst2Val]; unfold z aspis_core.field.M31.ZERO; rfl,by rw [hst1Val,aspis_core.field.M31.ZERO],?_,?_⟩
  · simp only [write_node_24,hIdx1,hIdx2,lift,hS2,hS5,uncurry,bind_ok,finishBlock,firstTen,Aeneas.Std.bind_assoc]; rfl
  intro occ
  cases occ <;> simp only [write_pair_leaf_24,hIdx1,hIdx2,lift,hS2,hS5,uncurry,bind_ok,
    ite_true,Bool.false_eq_true,ite_false,finishBlock,firstTen,Aeneas.Std.bind_assoc] <;> rfl

#print axioms splitInput
end V2.ClientProof.Matrix""")
