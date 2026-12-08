import R2LEffectsGmBinaryTree
import R2LEffectsGmTranscriptHash

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_private_merkle
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem slice_update_len {α : Type} (s s1 : Slice α) (u : Usize) (x : α)
    (h : Slice.update s u x = ok s1) :
    (Slice.len s1).val = (Slice.len s).val := by
  unfold Slice.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    simp [Slice.len, List.length_set]

/-- 1. Complete Program for `host_commitment.salted_leaves_loop`, preserving every
`private_leaf_hash_with_digest` oracle read in fibre index order. -/
def saltedLeavesLoopProgram {A : Type} (tag : U8) (lanes : Slice Usize)
    (words : Slice host_commitment.Word) (salts : host_commitment.PrivateSalts) :
    Nat → Slice (Array U8 32#usize) → Usize →
    (Slice (Array U8 32#usize) → Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, leaves, _, cont => cont leaves
  | n + 1, leaves, u, cont =>
    resultProgram (host_commitment.leaf_bytes words lanes u) fun p =>
      resultProgram
        (core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          p.1 { «end» := p.2 }) fun s =>
        resultProgram (host_commitment.PrivateSalts.get salts u) fun a =>
          privateLeafHashProgram tag s a fun a1 =>
            resultProgram (Slice.update leaves u a1) fun s1 =>
              saltedLeavesLoopProgram tag lanes words salts n s1 (Usize.wrapping_add u 1#usize) cont

theorem salted_leaves_loop_source_program {A : Type} (oracle : Hash) (tag : U8)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (n : Nat) :
    ∀ (leaves : Slice (Array U8 32#usize)) (u : Usize)
      (cont : Slice (Array U8 32#usize) → Program Bytes State (Result A)),
      u.val + n = (Slice.len leaves).val →
      Aeneas.Std.bind
        (host_commitment.salted_leaves_loop oracleDigest oracle tag lanes words salts leaves u)
        (fun out => (eval oracle (cont out)).2) =
        (eval oracle (saltedLeavesLoopProgram tag lanes words salts n leaves u cont)).2 := by
  induction n with
  | zero =>
    intro leaves u cont hn
    have hnot : ¬(u < Slice.len leaves) := by
      change ¬u.val < (Slice.len leaves).val
      omega
    unfold host_commitment.salted_leaves_loop saltedLeavesLoopProgram
    rw [loop]
    dsimp only
    rw [show host_commitment.salted_leaves_loop.body oracleDigest oracle tag lanes words salts
        leaves u = ok (ControlFlow.done leaves) by
      unfold host_commitment.salted_leaves_loop.body
      simp only [if_neg hnot]]
    simp only [bind_ok]
  | succ n ih =>
    intro leaves u cont hn
    have hlt : u < Slice.len leaves := by
      change u.val < (Slice.len leaves).val
      omega
    have hnxt := Material.advance_before_end u (Slice.len leaves) hlt
    unfold host_commitment.salted_leaves_loop
    rw [loop]
    dsimp only
    rw [show host_commitment.salted_leaves_loop.body oracleDigest oracle tag lanes words salts
        leaves u =
        (do
          let (bytes, «at») ← host_commitment.leaf_bytes words lanes u
          let s ← core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
            bytes { «end» := «at» }
          let a ← host_commitment.PrivateSalts.get salts u
          let a1 ← private_leaf_hash_with_digest oracleDigest oracle tag s a
          let s1 ← Slice.update leaves u a1
          ok (ControlFlow.cont (s1, Usize.wrapping_add u 1#usize))) by
      unfold host_commitment.salted_leaves_loop.body
      simp only [if_pos hlt, lift, bind_ok]]
    unfold saltedLeavesLoopProgram
    rw [Std.bind_assoc, Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; rintro ⟨bytes, «at»⟩
    refine (Std.bind_assoc _ _ _).trans ?_
    rw [result_program_eval]
    apply effect_bind_congr; intro s
    rw [Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; intro a
    rw [Std.bind_assoc, ← private_leaf_hash_source_program oracle tag s a]
    apply effect_bind_congr; intro a1
    rw [Std.bind_assoc, result_program_eval]
    apply effect_bind_returned_congr; intro s1 hs1
    simp only [bind_ok]
    have hlen := slice_update_len leaves s1 u a1 hs1
    exact ih s1 (Usize.wrapping_add u 1#usize) cont (by rw [hnxt, hlen]; omega)

def saltedLeavesProgram {A : Type} (tag : U8) (lanes : Slice Usize)
    (words : Slice host_commitment.Word) (salts : host_commitment.PrivateSalts)
    (leaves : Slice (Array U8 32#usize))
    (cont : Slice (Array U8 32#usize) → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  saltedLeavesLoopProgram tag lanes words salts (Slice.len leaves).val leaves 0#usize cont

theorem salted_leaves_source_program {A : Type} (oracle : Hash) (tag : U8)
    (lanes : Slice Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (leaves : Slice (Array U8 32#usize))
    (cont : Slice (Array U8 32#usize) → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_commitment.salted_leaves oracleDigest oracle tag lanes words salts leaves)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (saltedLeavesProgram tag lanes words salts leaves cont)).2 :=
  salted_leaves_loop_source_program oracle tag lanes words salts (Slice.len leaves).val leaves
    0#usize cont (by simp)

/-- 2. Complete Program for `host_commitment.Commitment.new_salted` (salted leaf hashes
followed by `BinaryTree.new`). -/
def commitmentNewSaltedProgram {A : Type} (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts)
    (cont : core.result.Result host_commitment.Commitment aspis_core.r0.Error →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if Slice.len messages != aspis_core.r0.opening.LANES then
    cont (.Err aspis_core.r0.Error.WrongLength)
  else
    resultProgram (host_commitment.PrivateSalts.len salts) fun i1 =>
    resultProgram aspis_core.r0.FIBRE_COUNT fun i2 =>
    if i1 = i2 then
      resultProgram (host_commitment.commitment_lanes time) fun r =>
      match r with
      | .Err e => cont (.Err e)
      | .Ok val =>
        resultProgram
          (alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
            (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len val)) fun p1 =>
        resultProgram
          (core.result.Result.map_err
            (host_commitment.Commitment.build.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
              oracleDigest) p1.1 ()) fun r2 =>
        match r2 with
        | .Err e => cont (.Err e)
        | .Ok _ =>
          resultProgram
            (alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
              (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
              (alloc.vec.Vec.len val)) fun p2 =>
          resultProgram
            (core.result.Result.map_err
              (host_commitment.Commitment.build.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
                oracleDigest) p2.1 ()) fun r4 =>
          match r4 with
          | .Err e => cont (.Err e)
          | .Ok _ =>
            resultProgram
              (host_commitment.encode_lanes domain messages variant (alloc.vec.Vec.deref val)
                p1.2 p2.2) fun p3 =>
            match p3.1 with
            | .Err e => cont (.Err e)
            | .Ok _ =>
              resultProgram aspis_core.r0.FIBRE_COUNT fun i3 =>
              resultProgram
                (aspis_core.r0.heap.filled
                  (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
                  i3 (Array.repeat 32#usize 0#u8)) fun r6 =>
              match r6 with
              | .Err e => cont (.Err e)
              | .Ok val1 =>
                let tag := match time with
                  | .C1 => aspis_core.r0.merkle.C1_TAG
                  | .C2 => aspis_core.r0.merkle.C2_TAG
                let dm := alloc.vec.Vec.deref_mut val1
                saltedLeavesProgram tag (alloc.vec.Vec.deref val)
                  (alloc.vec.Vec.deref (p3.2).1) salts dm.1 fun s4 =>
                binaryTreeNewProgram (dm.2 s4) fun o =>
                resultProgram (prover.some_or o aspis_core.r0.Error.WrongLength) fun r7 =>
                match r7 with
                | .Err e => cont (.Err e)
                | .Ok val2 =>
                  cont (.Ok {
                    time := time,
                    lanes := val,
                    messages := (p3.2).2,
                    words := (p3.2).1,
                    tree := val2,
                    private_salts := some salts
                  })
    else
      cont (.Err aspis_core.r0.Error.WrongLength)

theorem commitment_new_salted_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts)
    (cont : core.result.Result host_commitment.Commitment aspis_core.r0.Error →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_commitment.Commitment.new_salted oracleDigest oracle domain time messages variant salts)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (commitmentNewSaltedProgram domain time messages variant salts cont)).2 := by
  unfold host_commitment.Commitment.new_salted host_commitment.Commitment.build
    commitmentNewSaltedProgram
  by_cases hne : (Slice.len messages != aspis_core.r0.opening.LANES) = true
  · simp only [hne, ite_true, bind_ok]
  · have hne_f : (Slice.len messages != aspis_core.r0.opening.LANES) = false :=
      Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ite_false]
    rw [Std.bind_assoc, Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; intro i1
    rw [Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; intro i2
    simp only [bind_ok]
    by_cases heq : i1 = i2
    · simp only [if_pos heq, decide_eq_true heq, ite_true]
      apply bind_result_program; intro r
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply bind_result_program; rintro ⟨r1, words⟩
        refine (Std.bind_assoc _ _ _).trans ?_
        rw [result_program_eval]
        apply effect_bind_congr; intro r2
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          apply bind_result_program; rintro ⟨r3, saved⟩
          refine (Std.bind_assoc _ _ _).trans ?_
          rw [result_program_eval]
          apply effect_bind_congr; intro r4
          cases r4 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
              bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            apply bind_result_program; rintro ⟨r5, words1, saved1⟩
            refine (Std.bind_assoc _ _ _).trans ?_
            cases r5 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
                bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              apply bind_result_program; intro i3
              apply bind_result_program; intro r6
              cases r6 with
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
                  bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
              | Ok val1 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                cases time <;> (
                  simp only [Std.bind_assoc, lift, bind_ok]
                  refine (Std.bind_assoc _ _ _).trans ?_
                  rw [← salted_leaves_source_program oracle _ (alloc.vec.Vec.deref val)
                    (alloc.vec.Vec.deref words1) salts (alloc.vec.Vec.deref_mut val1).1]
                  apply effect_bind_congr; intro s4
                  simp only [bind_ok]
                  rw [← binary_tree_new_source_program platform oracle
                    ((alloc.vec.Vec.deref_mut val1).2 s4)]
                  apply effect_bind_congr; intro o
                  rw [result_program_eval]
                  apply effect_bind_congr; intro r7
                  cases r7 with
                  | Err e =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc,
                      bind_tc_eq, bind_ok,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from]
                  | Ok val2 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok])
    · simp only [if_neg heq, decide_eq_false heq, Bool.false_eq_true, ite_false, bind_ok]

/-- 3. Complete Program for `prover.Backend.Insts...Commitments.c1`. -/
def backendCommitC1Program {A : Type} (self : prover.Backend Hash)
    (columns : Array host_semantic.Column 27#usize)
    (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let dm := alloc.vec.Vec.deref_mut self.messages
  resultProgram (prover.write_c1_columns dm.1 columns) fun s1 =>
  let p := core.option.Option.take self.c1_salts
  resultProgram (prover.some_or p.1 r1_wire.Error.Public) fun r =>
  match r with
  | .Err e => cont (.Err e, { self with messages := dm.2 s1, c1_salts := p.2 })
  | .Ok val =>
    let v := dm.2 s1
    commitmentNewSaltedProgram self.domain host_commitment.CommitmentTime.C1
      (alloc.vec.Vec.deref v) self.variant val fun r1 =>
    resultProgram
      (core.result.Result.map_err
        (prover.CommitmentsBackend.c1.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
          oracleDigest) r1 ()) fun r2 =>
    match r2 with
    | .Err e => cont (.Err e, { self with messages := v, c1_salts := p.2 })
    | .Ok val1 =>
      resultProgram (host_commitment.Commitment.root val1) fun root =>
        cont (.Ok root, { self with messages := v, c1 := some val1, c1_salts := p.2 })

theorem backend_commit_c1_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : prover.Backend Hash) (sameOracle : self.hash = oracle)
    (columns : Array host_semantic.Column 27#usize)
    (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1 oracleDigest self columns)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (backendCommitC1Program self columns cont)).2 := by
  unfold prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1
    backendCommitC1Program
  simp only [lift, bind_ok]
  refine (Std.bind_assoc _ _ _).trans ?_
  rw [result_program_eval]
  apply effect_bind_congr; intro s1
  refine (Std.bind_assoc _ _ _).trans ?_
  rw [result_program_eval]
  apply effect_bind_congr; intro r
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rfl
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, sameOracle]
    rw [Std.bind_assoc, ← commitment_new_salted_source_program platform oracle self.domain
      host_commitment.CommitmentTime.C1 _ self.variant val]
    apply effect_bind_congr; intro r1
    apply bind_result_program; intro r2
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro root
      simp only [bind_ok]
      rfl

/-- 4. Complete Program for `prover.Backend.Insts...Commitments.c2`. -/
def backendCommitC2Program {A : Type} (self : prover.Backend Hash)
    (columns : Array (Array aspis_core.field.QM31 1024#usize) 2#usize)
    (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram
    (alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      self.messages 26#usize) fun p0 =>
  resultProgram (Array.index_usize columns 0#usize) fun a1 =>
  resultProgram (prover.write_extension p0.1 a1) fun a2 =>
  resultProgram
    (alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (p0.2 a2) 27#usize) fun p1 =>
  resultProgram (Array.index_usize columns 1#usize) fun a4 =>
  resultProgram (prover.write_extension p1.1 a4) fun a5 =>
  let p := core.option.Option.take self.c2_salts
  resultProgram (prover.some_or p.1 r1_wire.Error.Public) fun r =>
  match r with
  | .Err e => cont (.Err e, { self with messages := p1.2 a5, c2_salts := p.2 })
  | .Ok val =>
    let v1 := p1.2 a5
    commitmentNewSaltedProgram self.domain host_commitment.CommitmentTime.C2
      (alloc.vec.Vec.deref v1) self.variant val fun r1 =>
    resultProgram
      (core.result.Result.map_err
        (prover.CommitmentsBackend.c2.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
          oracleDigest) r1 ()) fun r2 =>
    match r2 with
    | .Err e => cont (.Err e, { self with messages := v1, c2_salts := p.2 })
    | .Ok val1 =>
      resultProgram (host_commitment.Commitment.root val1) fun root =>
        cont (.Ok root, { self with messages := v1, c2 := some val1, c2_salts := p.2 })

theorem backend_commit_c2_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash) (self : prover.Backend Hash) (sameOracle : self.hash = oracle)
    (columns : Array (Array aspis_core.field.QM31 1024#usize) 2#usize)
    (cont : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c2 oracleDigest self columns)
      (fun out => (eval oracle (cont out)).2) =
      (eval oracle (backendCommitC2Program self columns cont)).2 := by
  unfold prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c2
    backendCommitC2Program
  apply bind_result_program; rintro ⟨a, index_mut_back⟩
  refine (Std.bind_assoc _ _ _).trans ?_
  rw [result_program_eval]
  apply effect_bind_congr; intro a1
  apply bind_result_program; intro a2
  apply bind_result_program; rintro ⟨a3, index_mut_back1⟩
  refine (Std.bind_assoc _ _ _).trans ?_
  rw [result_program_eval]
  apply effect_bind_congr; intro a4
  apply bind_result_program; intro a5
  refine (Std.bind_assoc _ _ _).trans ?_
  rw [result_program_eval]
  apply effect_bind_congr; intro r
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rfl
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, sameOracle]
    rw [Std.bind_assoc, ← commitment_new_salted_source_program platform oracle self.domain
      host_commitment.CommitmentTime.C2 _ self.variant val]
    apply effect_bind_congr; intro r1
    apply bind_result_program; intro r2
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro root
      simp only [bind_ok]
      rfl

#print axioms salted_leaves_loop_source_program
#print axioms salted_leaves_source_program
#print axioms commitment_new_salted_source_program
#print axioms backend_commit_c1_source_program
#print axioms backend_commit_c2_source_program

end PTOP.R2L.Gm
end
