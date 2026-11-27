import AspisHonestPoseidonTrace
import AspisHonestSpend

/-! Forward hash/copy linkage for a symbolic contiguous sponge chain.
Each block's initial state is the previous block's output, and its rate-8
absorption is the supplied chunk. Permutation terms remain irreducible.
This is not yet placement of all chains in the production copy registry. -/
set_option autoImplicit false
namespace AspisRefine.HonestHashChain
open R0P
variable {K : Type} [Field K]
attribute [local irreducible] poseidonPermutation poseidonTransition

/-- The mathematical sponge recurrence shared by all trace blocks. -/
def states (initial : Fin 16 → K) (chunks : Nat → Digest K) : Nat → Fin 16 → K
  | 0 => initial
  | n+1 => spongeStep (states initial chunks n) (chunks n)

/-- Full-state copies live at row zero; only rate-8 absorption lives at row 12. -/
def seed (initial : Fin 16 → K) (chunks : Nat → Digest K) : Trace K := fun c b =>
  if hc : c.val < 16 then
    if b.val%16 = 0 then states initial chunks (b.val/16) ⟨c.val,hc⟩
    else if b.val%16 = 12 then
      if hr : c.val < 8 then chunks (b.val/16) ⟨c.val,hr⟩ else 0
    else 0
  else 0

def trace (initial : Fin 16 → K) (chunks : Nat → Digest K) : Trace K :=
  HonestPoseidonTrace.fill (seed initial chunks)

theorem initial_read (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonState (trace initial chunks) block 0 = states initial chunks block.val := by
  funext l
  rw [trace, show poseidonState (HonestPoseidonTrace.fill (seed initial chunks)) block 0 l =
    HonestPoseidonTrace.fill (seed initial chunks) (l.castAdd 13) (poseidonBlockRow block 0) from rfl,
    HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inl (by
      dsimp [poseidonBlockRow]; omega))))]
  simp [seed, poseidonBlockRow]

theorem absorption_read (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonState (trace initial chunks) block 12 =
      fun l => if h : l.val < 8 then chunks block.val ⟨l.val,h⟩ else 0 := by
  rw [trace, HonestPoseidonTrace.absorption_read]
  funext l
  simp [poseidonState, seed, poseidonBlockRow,
    show (16*block.val+12)/16 = block.val by omega]

theorem absorbed_input (initial : Fin 16 → K) (chunks : Nat → Digest K) (block : Fin 57) :
    poseidonAbsorbedInput (trace initial chunks) block =
      absorb (states initial chunks block.val) (chunks block.val) := by
  have hi := initial_read initial chunks block
  have ha := absorption_read initial chunks block
  funext l
  simp only [poseidonAbsorbedInput, absorb]
  split_ifs with h
  · change poseidonState _ block 0 l + poseidonState _ block 12 l = _
    rw [congrFun hi l, congrFun ha l]
    simp only [dif_pos h]
  · exact congrFun hi l

/-- Output of every filled block is the next sponge state. -/
theorem output (pub : Public K) (initial : Fin 16 → K) (chunks : Nat → Digest K)
    (block : Fin 57) :
    poseidonState (trace initial chunks) block 11 = states initial chunks (block.val+1) := by
  rw [trace, HonestPoseidonTrace.output pub]
  change poseidonPermutation (poseidonAbsorbedInput (trace initial chunks) block) = _
  rw [absorbed_input]
  rfl

/-- The copy between consecutive blocks is proved from one recurrence. -/
theorem output_copy (pub : Public K) (initial : Fin 16 → K) (chunks : Nat → Digest K)
    (block : Fin 56) :
    poseidonState (trace initial chunks) (block.castLE (by omega)) 11 =
      poseidonState (trace initial chunks) ⟨block.val+1, by omega⟩ 0 := by
  rw [output pub, initial_read]
  rfl

/-- The owner-key digest at the first output is the spend model's exact hash. -/
theorem owner_output (pub : Public K) (sk : Digest K) :
    digestOf (poseidonState (trace (spongeInit 0x4153_0001 8) (fun _ => sk)) 0 11) =
      ownerKey sk := by
  rw [output pub]
  rfl

def noteChunks (pk : Digest K) (value asset : K) (salt : Digest K) : Nat → Digest K
  | 0 => pk
  | 1 => fun i => if i.val = 0 then value else if i.val = 1 then asset
      else salt ⟨i.val-2, by omega⟩
  | _ => fun i => if h : i.val < 2 then salt ⟨i.val+6, by omega⟩ else 0

/-- Three linked blocks produce the same chosen commitment, without hash evaluation. -/
theorem note_output (pub : Public K) (pk : Digest K) (value asset : K) (salt : Digest K) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0003 18) (noteChunks pk value asset salt)) 2 11) =
      noteCommitment pk value asset salt := by
  rw [output pub]
  rfl

theorem nullifier_output (pub : Public K) (sk salt : Digest K) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then sk else salt)) 1 11) =
      nullifierHash sk salt := by
  rw [output pub]
  rfl

/-- The positive spend's chosen input commitment is the linked note-chain digest. -/
theorem chosen_input_output (d : HonestSpend.Data) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0003 18)
        (noteChunks (ownerKey d.sk) 2 d.asset d.salt)) 2 11) =
      HonestSpend.inputCommitment d :=
  note_output (HonestSpend.statement d) _ _ _ _

/-- The same spend's public nullifier is the two-block chain digest. -/
theorem chosen_nullifier_output (d : HonestSpend.Data) :
    digestOf (poseidonState
      (trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then d.sk else d.salt)) 1 11) =
      (HonestSpend.statement d).nullifier :=
  nullifier_output (HonestSpend.statement d) _ _

#print axioms initial_read
#print axioms absorption_read
#print axioms absorbed_input
#print axioms output
#print axioms output_copy
#print axioms owner_output
#print axioms note_output
#print axioms nullifier_output
#print axioms chosen_input_output
#print axioms chosen_nullifier_output
end AspisRefine.HonestHashChain
