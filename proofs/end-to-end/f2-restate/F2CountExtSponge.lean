import F2WitnessIdeal

set_option autoImplicit false

namespace AspisE2E.F2CountExt

open R0P AspisE2E.ExtractorCost AspisE2E.IdealKeyRecovery

/-- A query and its reply are each a complete width-16 permutation state. -/
abbrev PermQ (K R : Type) := QProg (Fin 16 → K) (Fin 16 → K) R

def evalCount {K R : Type} (p : Perm K) (prog : PermQ K R) : R × Nat :=
  (run p prog, (qs p prog).length)

theorem eval_ret {K R : Type} (p : Perm K) (r : R) :
    evalCount p (.ret r) = (r, 0) := rfl

theorem eval_bind {K R S : Type} (p : Perm K) (prog : PermQ K R) (k : R → PermQ K S) :
    evalCount p (prog.bind k) =
      let a := evalCount p prog
      let b := evalCount p (k a.1)
      (b.1, a.2 + b.2) := by
  simp only [evalCount, F2WitnessIdeal.run_bind, F2WitnessIdeal.qs_bind, List.length_append]

def ask {K : Type} (s : Fin 16 → K) : PermQ K (Fin 16 → K) := .query s .ret

theorem eval_ask {K : Type} (p : Perm K) (s : Fin 16 → K) :
    evalCount p (ask s) = (p s, 1) := rfl

section Sponge

variable {K : Type} [Field K]

def spongeStepQ (s : Fin 16 → K) (chunk : Digest K) : PermQ K (Fin 16 → K) :=
  ask (absorb s chunk)

def ownerKeyQ (sk : Digest K) : PermQ K (Digest K) :=
  (spongeStepQ (spongeInit 0x4153_0001 8) sk).bind fun s => .ret (digestOf s)

def nullifierHashQ (sk salt : Digest K) : PermQ K (Digest K) :=
  (spongeStepQ (spongeInit 0x4153_0002 16) sk).bind fun s =>
  (spongeStepQ s salt).bind fun s => .ret (digestOf s)

def noteCommitmentQ (pk : Digest K) (value asset : K) (salt : Digest K) : PermQ K (Digest K) :=
  let chunk2 : Digest K := fun i =>
    if i.val = 0 then value else if i.val = 1 then asset else salt ⟨i.val - 2, by omega⟩
  let chunk3 : Digest K := fun i => if h : i.val < 2 then salt ⟨i.val + 6, by omega⟩ else 0
  (spongeStepQ (spongeInit 0x4153_0003 18) pk).bind fun s =>
  (spongeStepQ s chunk2).bind fun s =>
  (spongeStepQ s chunk3).bind fun s => .ret (digestOf s)

def nodeCompressQ (left right : Digest K) : PermQ K (Digest K) :=
  (ask (fun l =>
    if h : l.val < 8 then left ⟨l.val, h⟩
    else if l.val = 15 then right 7 - (1051521018 : K)
    else right ⟨l.val - 8, by omega⟩)).bind fun s => .ret (digestOf s)

theorem eval_ownerKey (p : Perm K) (sk : Digest K) :
    evalCount p (ownerKeyQ sk) = ownerKeyP p sk := rfl

theorem eval_nullifierHash (p : Perm K) (sk salt : Digest K) :
    evalCount p (nullifierHashQ sk salt) = nullifierHashP p sk salt := rfl

theorem eval_noteCommitment (p : Perm K) (pk : Digest K) (value asset : K) (salt : Digest K) :
    evalCount p (noteCommitmentQ pk value asset salt) = noteCommitmentP p pk value asset salt := rfl

theorem eval_nodeCompress (p : Perm K) (left right : Digest K) :
    evalCount p (nodeCompressQ left right) = nodeCompressP p left right := rfl

def merkleStepQ (cur : Digest K) (bit : Bool) (sibling : Digest K) : PermQ K (Digest K) :=
  if bit then nodeCompressQ sibling cur else nodeCompressQ cur sibling

theorem eval_merkleStep (p : Perm K) (cur : Digest K) (bit : Bool) (sibling : Digest K) :
    evalCount p (merkleStepQ cur bit sibling) = merkleStepP p cur bit sibling := by
  cases bit <;> exact eval_nodeCompress p _ _

def merkleRootAuxQ (leaf : Digest K) (path : Fin 24 → Bool × Digest K) : Nat → PermQ K (Digest K)
  | 0 => .ret leaf
  | n + 1 =>
    if h : n < 24 then
      (merkleRootAuxQ leaf path n).bind fun cur =>
        merkleStepQ cur (path ⟨n, h⟩).1 (path ⟨n, h⟩).2
    else merkleRootAuxQ leaf path n

theorem eval_merkleRootAux (p : Perm K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (n : Nat) :
    evalCount p (merkleRootAuxQ leaf path n) = merkleRootAuxP p leaf path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 24
    · simp only [merkleRootAuxQ, merkleRootAuxP, dite_eq_left h, eval_bind, ih, eval_merkleStep]
    · simpa only [merkleRootAuxQ, merkleRootAuxP, dite_eq_right h] using ih

end Sponge

#print axioms evalCount
#print axioms eval_bind
#print axioms eval_ownerKey
#print axioms eval_nullifierHash
#print axioms eval_noteCommitment
#print axioms eval_nodeCompress
#print axioms eval_merkleRootAux

end AspisE2E.F2CountExt
