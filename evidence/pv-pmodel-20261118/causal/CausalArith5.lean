import CausalEval4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude

abbrev E5 := Fin 8 → F4
abbrev Vector5 (n : Nat) := Fin n → E5

def ordinarySample5 (s : State) : E5 := fun i =>
  f4 (Semantic.rank s / 2147483647^i.val)
def gammaSample5 (s : State) : E5 := fun i =>
  f4 ((Semantic.rank s % (2147483647^8-1)+1) / 2147483647^i.val)

/-- All earlier arithmetic operands, with both Ready salt functions restricted.
No history or oracle is exposed to an arithmetic callback. -/
structure Material5 where
  material : Material4
  alpha : List Q4
  z0 : Circle4
  z1 : Circle4

def restrictMaterial5 (m : Material5) : Material5 :=
  {m with material := restrictMaterial4 m.material}

/-- Function parameters only. Option models the source's recoverable allocation
refusals in materialize and domain.evaluate. The fixed dimensions are S2's:
1024 coefficients, 256 after fold0, 64 after fold1; seven round coefficients.
There is no rho-dependent arithmetic before publication: rho is sampled only. -/
structure Arith5 (Columns : Type) where
  columns : Material5 → Columns
  y1 : Columns → Circle4 → Vector5 29
  batch : Columns → E5 → Vector5 1024
  inactive : Vector5 1024 → Material5 → E5
  weights : Material5 → E5 → Option (Vector5 1024)
  round : {n : Nat} → Vector5 n → Vector5 n → Vector5 7
  fold : {n : Nat} → Vector5 (4*n) → E5 → Bool → Vector5 n
  evaluate : Vector5 256 → Option (Vector5 (2^18))
  encode : {n : Nat} → Vector5 n → FixedBytes4 (32*n)

/-- Enc(q1) means domain evaluation then groups of four. The last 3/4 of
leaves are exactly 128 zero bytes, not additional coefficients or salts. -/
def foldedPayload5 {C : Type} (a : Arith5 C) (word : Vector5 (2^18))
    (i : Nat) : FixedBytes4 128 :=
  if hi : i < 2^16 then
    a.encode (fun j : Fin 4 => word ⟨4*i+j.val,by omega⟩)
  else ⟨List.replicate 128 0,by simp⟩

theorem foldedPayload5_width {C : Type} (a : Arith5 C) (word : Vector5 (2^18)) (i : Nat) :
    (foldedPayload5 a word i).1.length = 128 := (foldedPayload5 a word i).2

#print axioms foldedPayload5_width
end PVSim.Causal
end
