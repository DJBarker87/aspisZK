import R2LEffectsGmProofPrimitives
import R2LEffectsGmSourceD

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Complete Program for `prover.folded_leaves_loop0`, preserving every
`private_leaf_hash_with_digest` oracle read (tree tag `114#u8`) in leaf index order. -/
def foldedLeavesLoopProgram {A : Type}
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    Nat → alloc.vec.Vec (Array U8 32#usize) → Usize →
    (alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, leaves, _, cont => cont leaves
  | n + 1, leaves, u, cont =>
    let values := Array.repeat 128#usize 0#u8
    let i1 := Usize.wrapping_shl 1#usize 16#u32
    let valuesRes : Result (Array U8 128#usize) :=
      if u < i1 then prover.folded_leaves_loop0_loop0 word u values 0#usize else ok values
    resultProgram valuesRes fun values1 =>
      resultProgram (host_commitment.PrivateSalts.get salts u) fun a =>
        privateLeafHashProgram 114#u8 (Array.to_slice values1) a fun a1 =>
          resultProgram (alloc.vec.Vec.push leaves a1) fun leaves1 =>
            foldedLeavesLoopProgram word salts n leaves1 (Usize.wrapping_add u 1#usize) cont

theorem folded_leaves_loop0_source_program {A : Type} (oracle : Hash)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) (n : Nat) :
    ∀ (leaves : alloc.vec.Vec (Array U8 32#usize)) (u : Usize)
      (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)),
      u.val + n = (Usize.wrapping_shl 1#usize 18#u32).val →
      Aeneas.Std.bind
        (prover.folded_leaves_loop0 oracleDigest oracle word salts leaves u)
        (fun out => (eval oracle (cont out)).2) =
        (eval oracle (foldedLeavesLoopProgram word salts n leaves u cont)).2 := by
  induction n with
  | zero =>
    intro leaves u cont hn
    have hnot : ¬(u < Usize.wrapping_shl 1#usize 18#u32) := by
      change ¬u.val < (Usize.wrapping_shl 1#usize 18#u32).val
      omega
    unfold prover.folded_leaves_loop0 foldedLeavesLoopProgram
    rw [loop]
    dsimp only
    rw [show prover.folded_leaves_loop0.body oracleDigest oracle word salts leaves u =
        ok (ControlFlow.done leaves) by
      unfold prover.folded_leaves_loop0.body
      simp only [lift, bind_ok, if_neg hnot]]
    simp only [bind_ok]
  | succ n ih =>
    intro leaves u cont hn
    have hlt : u < Usize.wrapping_shl 1#usize 18#u32 := by
      change u.val < (Usize.wrapping_shl 1#usize 18#u32).val
      omega
    have hnxt := Material.advance_before_end u (Usize.wrapping_shl 1#usize 18#u32) hlt
    unfold prover.folded_leaves_loop0
    rw [loop]
    dsimp only
    by_cases h16 : u < Usize.wrapping_shl 1#usize 16#u32
    · rw [show prover.folded_leaves_loop0.body oracleDigest oracle word salts leaves u =
          (do
            let values1 ← prover.folded_leaves_loop0_loop0 word u (Array.repeat 128#usize 0#u8) 0#usize
            let a ← host_commitment.PrivateSalts.get salts u
            let a1 ← aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
              oracleDigest oracle 114#u8 (Array.to_slice values1) a
            let leaves1 ← alloc.vec.Vec.push leaves a1
            ok (ControlFlow.cont (leaves1, Usize.wrapping_add u 1#usize))) by
        unfold prover.folded_leaves_loop0.body
        simp only [lift, bind_ok, if_pos hlt, if_pos h16]]
      simp only [foldedLeavesLoopProgram, if_pos h16, result_program_eval, Std.bind_assoc]
      apply effect_bind_congr
      intro values1
      apply effect_bind_congr
      intro a
      rw [← private_leaf_hash_source_program oracle 114#u8 (Array.to_slice values1) a]
      apply effect_bind_congr
      intro a1
      simp only [result_program_eval]
      apply effect_bind_congr
      intro leaves1
      simp only [bind_ok]
      exact ih leaves1 (Usize.wrapping_add u 1#usize) cont (by rw [hnxt]; omega)
    · rw [show prover.folded_leaves_loop0.body oracleDigest oracle word salts leaves u =
          (do
            let a ← host_commitment.PrivateSalts.get salts u
            let a1 ← aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
              oracleDigest oracle 114#u8 (Array.to_slice (Array.repeat 128#usize 0#u8)) a
            let leaves1 ← alloc.vec.Vec.push leaves a1
            ok (ControlFlow.cont (leaves1, Usize.wrapping_add u 1#usize))) by
        unfold prover.folded_leaves_loop0.body
        simp only [lift, bind_ok, if_pos hlt, if_neg h16]]
      simp only [foldedLeavesLoopProgram, if_neg h16, result_program_eval, bind_ok, Std.bind_assoc]
      apply effect_bind_congr
      intro a
      rw [← private_leaf_hash_source_program oracle 114#u8
        (Array.to_slice (Array.repeat 128#usize 0#u8)) a]
      apply effect_bind_congr
      intro a1
      simp only [result_program_eval]
      apply effect_bind_congr
      intro leaves1
      exact ih leaves1 (Usize.wrapping_add u 1#usize) cont (by rw [hnxt]; omega)

/-- Complete Program for `prover.folded_leaves`. -/
def foldedLeavesProgram {A : Type}
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts)
    (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let i := Usize.wrapping_shl 1#usize 18#u32
  foldedLeavesLoopProgram word salts i.val
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) i) 0#usize cont

theorem folded_leaves_source_program {A : Type} (oracle : Hash)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts)
    (cont : alloc.vec.Vec (Array U8 32#usize) → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.folded_leaves oracleDigest oracle word salts)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (foldedLeavesProgram word salts cont)).2 := by
  unfold prover.folded_leaves foldedLeavesProgram
  simp only [lift, bind_ok]
  exact folded_leaves_loop0_source_program oracle word salts
    (Usize.wrapping_shl 1#usize 18#u32).val
    (alloc.vec.Vec.with_capacity (Array U8 32#usize) (Usize.wrapping_shl 1#usize 18#u32))
    0#usize cont (by simp)

#print axioms folded_leaves_loop0_source_program
#print axioms folded_leaves_source_program

end PTOP.R2L.Gm
end
