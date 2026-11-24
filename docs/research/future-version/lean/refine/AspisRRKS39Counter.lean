import AspisRRKS31Body
import AspisRRKS14Decision

/-! An unsorted sibling pair distinguishes the source and model branch tests. -/
set_option autoImplicit false
namespace AspisRR.RoundKS39
open Aeneas Aeneas.Std AspisX1 AspisRefine Result ControlFlow
open AspisRR.RoundKS31
open AspisR1.OraclePortFrozenOrder AspisRR.RoundKS14
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

theorem unsorted_pair_tests :
    (0#u32 = (1#u32 ^^^ 1#u32)) ∧ ¬ paired 1 0 := by
  constructor
  · decide
  · simp [paired]

theorem model_unsorted_empty (H : Bytes → State) (a b : State) :
    (eval H (level separatedNode 2 [(1,a),(0,b)] [])).2 = none := by
  simp [level, paired, AspisR1.SemanticRecordCodec.decodeState, eval]

def exampleIdx : Array U32 22#usize :=
  Array.from (1#u32 :: 0#u32 :: List.replicate 20 0#u32) (by simp)

theorem emitted_unsorted_step (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur nxt : Array (Array U8 32#usize) 22#usize) (slot : Slice U8) :
    ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level_loop.body
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur 2#usize slot
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8])
      exampleIdx nxt 0#usize 0#usize 0#usize 1#u32 =
      .ok (.cont (idx', nxt', 0#usize, 1#usize, 2#usize, 0#u32)) := by
  have hs : 2 < Usize.size := by
    have h : 22 < Usize.size := by simpa using (22#usize).hSize
    omega
  have hx := unsorted_pair_tests.1
  rw [body_runtime H runtime]
  simp [bodyOracle, exampleIdx, Array.index_usize, Array.index_mut_usize,
    Array.update, cur.property, nxt.property, lift, Nat.mod_eq_of_lt (by omega : 1 < Usize.size),
    Nat.mod_eq_of_lt hs, ← hx]
  constructor <;> apply UScalar.eq_of_val_eq
  all_goals simp [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (by omega : 1 < Usize.size)]

theorem emitted_unsorted_loop (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur nxt : Array (Array U8 32#usize) 22#usize) (slot : Slice U8) :
    ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level_loop
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () exampleIdx cur nxt 2#usize slot 0#usize
      (Array.make 1#usize [18#u8]) (Array.make 1#usize [255#u8])
      0#usize 0#usize 1#u32 = .ok (some (1#usize, 0#usize), idx', nxt') := by
  obtain ⟨idx', nxt', h⟩ := emitted_unsorted_step H runtime cur nxt slot
  refine ⟨idx', nxt', ?_⟩
  unfold aspis_r1_cost_probe.multiproof.merged_level_loop
  rw [loop]
  simp only [h, bind_ok]
  rw [loop]
  simp [aspis_r1_cost_probe.multiproof.merged_level_loop.body]

theorem emitted_unsorted_merged_level (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (cur nxt : Array (Array U8 32#usize) 22#usize) (slot : Slice U8) :
    ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level
      SolanaDigest.Insts.Aspis_coreDigestDigest32 () exampleIdx cur nxt 2#usize slot 0#usize =
      .ok (some (1#usize, 0#usize), idx', nxt') := by
  obtain ⟨idx', nxt', h⟩ := emitted_unsorted_loop H runtime cur nxt slot
  refine ⟨idx', nxt', ?_⟩
  simpa [aspis_r1_cost_probe.multiproof.merged_level, exampleIdx, Array.index_usize,
    AspisX1.aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG,
    AspisX1.aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP] using h

#print axioms emitted_unsorted_merged_level
#print axioms emitted_unsorted_loop
#print axioms emitted_unsorted_step
#print axioms unsorted_pair_tests
#print axioms model_unsorted_empty
end AspisRR.RoundKS39
