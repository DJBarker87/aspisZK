import R2LEffectsGmLeafSalt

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

/-- 1. Private leaf hash (aspis_core.state_only_private_merkle.private_leaf_hash_with_digest). -/
def privateLeafParts (tree_tag : U8) (value : Slice U8) (salt : Array U8 32#usize) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [
    Array.to_slice (Array.make 2#usize [DOM_LEAF, tree_tag]),
    value,
    Array.to_slice salt
  ])

theorem private_leaf_hash_address (tree_tag : U8) (value : Slice U8) (salt : State) :
    digestAddress (privateLeafParts tree_tag value (sourceState salt)) =
      [16, sourceByte tree_tag] ++ value.val.map sourceByte ++ bytes salt := by
  simp only [digestAddress, privateLeafParts, DOM_LEAF, Array.to_slice, Array.make_val,
    Slice.from_val, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, sourceState_bytes, List.append_assoc]
  rfl

def privateLeafHashProgram {A : Type} (tree_tag : U8) (value : Slice U8)
    (salt : Array U8 32#usize)
    (next : Array U8 32#usize → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  .ask (digestAddress (privateLeafParts tree_tag value salt)) fun answer =>
    next (sourceState answer)

theorem private_leaf_hash_source_program {A : Type} (oracle : Hash)
    (tree_tag : U8) (value : Slice U8) (salt : Array U8 32#usize)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    Aeneas.Std.bind (private_leaf_hash_with_digest oracleDigest oracle tree_tag value salt)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (privateLeafHashProgram tree_tag value salt next)).2 := by
  unfold private_leaf_hash_with_digest privateLeafHashProgram
  simp only [lift, oracleDigest, privateLeafParts, bind_tc_eq, bind_ok, eval]

/-- 2. Merkle internal node hash (multiproof.binary_parent). -/
def binaryParentParts (left right : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_TAG]),
    Array.to_slice left,
    Array.to_slice (Array.make 1#usize [multiproof.BINARY_NODE_SEP]),
    Array.to_slice right
  ])

theorem binary_parent_address (left right : State) :
    digestAddress (binaryParentParts (sourceState left) (sourceState right)) =
      [18] ++ bytes left ++ [255] ++ bytes right := by
  simp only [digestAddress, binaryParentParts, multiproof.BINARY_NODE_TAG,
    multiproof.BINARY_NODE_SEP, Array.to_slice, Array.make_val, Slice.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    sourceState_bytes, List.append_assoc]
  rfl

def binaryParentProgram {A : Type} (left right : Array U8 32#usize)
    (next : Array U8 32#usize → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  .ask (digestAddress (binaryParentParts left right)) fun answer =>
    next (sourceState answer)

theorem binary_parent_source_program {A : Type} (oracle : Hash)
    (left right : Array U8 32#usize)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    Aeneas.Std.bind (multiproof.binary_parent oracleDigest oracle left right)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (binaryParentProgram left right next)).2 := by
  unfold multiproof.binary_parent binaryParentProgram
  simp only [lift, oracleDigest, binaryParentParts, bind_tc_eq, bind_ok, eval]

/-- 3. Private salt derivation step (prover.derive_private_salt_step).
Preserves the repeated ExtraFrame.attemptBinding read followed by ExtraFrame.salt. -/
def derivePrivateSaltStepProgram {A : Type}
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8) (index : U32) (salts : alloc.vec.Vec (Array U8 32#usize))
    (next : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  leafSaltProgram reserved context tag index fun r =>
    resultProgram
      (core.result.Result.map_err
        (prover.derive_private_salt_step.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          oracleDigest) r ())
      fun r1 =>
        match r1 with
        | .Err e => next (.Err e)
        | .Ok val =>
          resultProgram (alloc.vec.Vec.push salts val) fun salts1 =>
            next (.Ok salts1)

theorem derive_private_salt_step_source_program {A : Type} (oracle : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8) (index : U32) (salts : alloc.vec.Vec (Array U8 32#usize))
    (next : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.derive_private_salt_step oracleDigest reserved context oracle tag index salts)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (derivePrivateSaltStepProgram reserved context tag index salts next)).2 := by
  unfold prover.derive_private_salt_step derivePrivateSaltStepProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← leaf_salt_source_program oracle reserved context tag index]
  apply effect_bind_congr
  intro r
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro r1
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
      Std.bind_assoc, result_program_eval]

/-- 4. Duplex transcript primitives (Transcript.new, absorb, block, scalar, scalar_k). -/
def transcriptNewDomain : Slice U8 :=
  Array.to_slice (Array.make 29#usize [
    85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 82#u8,
    49#u8, 58#u8, 80#u8, 82#u8, 73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8,
    83#u8, 65#u8, 76#u8, 84#u8, 69#u8, 68#u8, 58#u8, 80#u8, 51#u8
  ])

def transcriptNewParts (variantTag : U8) (semantic_state : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [
    transcriptNewDomain,
    Array.to_slice (Array.make 1#usize [variantTag]),
    Array.to_slice semantic_state
  ])

def transcriptNewProgram {A : Type} (oracle : Hash)
    (semantic_state : Array U8 32#usize) (variant : transport.Variant)
    (next : transcript.Transcript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (transport.Variant.tag variant) fun tag =>
    .ask (digestAddress (transcriptNewParts tag semantic_state)) fun answer =>
      next { state := sourceState answer, hash := oracle }

theorem transcript_new_source_program {A : Type} (oracle : Hash)
    (semantic_state : Array U8 32#usize) (variant : transport.Variant)
    (next : transcript.Transcript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.new oracleDigest oracle semantic_state variant)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptNewProgram oracle semantic_state variant next)).2 := by
  unfold transcript.Transcript.new transcriptNewProgram
  simp only [lift, result_program_eval, bind_tc_eq, bind_ok, Std.bind_assoc]
  apply effect_bind_congr
  intro tag
  simp only [lift, oracleDigest, transcriptNewParts, transcriptNewDomain, bind_tc_eq, bind_ok, eval]

def transcriptAbsorbParts (state : Array U8 32#usize) (row : U8) (payload : Slice U8) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice state,
    Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
    Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload))),
    payload
  ])

theorem transcript_absorb_model_address (s : State) (row : U8) (payload : Slice U8) :
    digestAddress (transcriptAbsorbParts (sourceState s) row payload) =
      AspisV8R19.DuplexFrames.absorb (bytes s) (sourceByte (U8.wrapping_add 160#u8 row))
        ((core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload))).val.map sourceByte ++
          payload.val.map sourceByte) := by
  simp only [digestAddress, transcriptAbsorbParts, AspisV8R19.DuplexFrames.absorb,
    Array.to_slice, Array.make_val, Slice.from_val, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, sourceState_bytes, List.append_assoc]
  rfl

def transcriptAbsorbProgram {A : Type} (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8)
    (next : transcript.Transcript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  .ask (digestAddress (transcriptAbsorbParts self.state row payload)) fun answer =>
    next { self with state := sourceState answer }

theorem transcript_absorb_source_program {A : Type} (oracle : Hash)
    (self : transcript.Transcript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (payload : Slice U8)
    (next : transcript.Transcript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.absorb oracleDigest self row payload)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptAbsorbProgram self row payload next)).2 := by
  unfold transcript.Transcript.absorb transcriptAbsorbProgram
  simp only [lift, sameOracle, oracleDigest, transcriptAbsorbParts, bind_tc_eq, bind_ok, eval]

theorem duplex_squeeze_address (s : State) :
    digestAddress (Array.to_slice (Array.make 2#usize [
      Array.to_slice (sourceState s),
      Array.to_slice (Array.make 1#usize [1#u8])
    ])) = AspisV8R19.DuplexFrames.squeeze (bytes s) := by
  simp only [digestAddress, AspisV8R19.DuplexFrames.squeeze, Array.to_slice, Array.make_val,
    Slice.from_val, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, sourceState_bytes]
  rfl

theorem duplex_advance_address (s : State) :
    digestAddress (Array.to_slice (Array.make 2#usize [
      Array.to_slice (sourceState s),
      Array.to_slice (Array.make 1#usize [2#u8])
    ])) = AspisV8R19.DuplexFrames.advance (bytes s) := by
  simp only [digestAddress, AspisV8R19.DuplexFrames.advance, Array.to_slice, Array.make_val,
    Slice.from_val, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, sourceState_bytes]
  rfl

/-- Exact 3-read Program for Transcript.block: absorb, then DuplexFrames.squeeze, then DuplexFrames.advance. -/
def transcriptBlockProgram {A : Type} (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8)
    (next : (Array U8 32#usize) × transcript.Transcript Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  .ask (digestAddress (transcriptAbsorbParts self.state row payload)) fun s1 =>
    .ask (AspisV8R19.DuplexFrames.squeeze (bytes s1)) fun block =>
      .ask (AspisV8R19.DuplexFrames.advance (bytes s1)) fun s2 =>
        next (sourceState block, { self with state := sourceState s2 })

theorem transcript_block_source_program {A : Type} (oracle : Hash)
    (self : transcript.Transcript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (payload : Slice U8)
    (next : (Array U8 32#usize) × transcript.Transcript Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.block oracleDigest self row payload)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptBlockProgram self row payload next)).2 := by
  unfold transcript.Transcript.block transcript.Transcript.absorb transcriptBlockProgram
  simp only [lift, sameOracle, oracleDigest, transcriptAbsorbParts, bind_tc_eq, bind_ok,
    eval, duplex_squeeze_address, duplex_advance_address]

/-- Complete Program for Transcript.scalar (3 duplex reads + pure sampling). -/
def transcriptScalarProgram {A : Type} (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8) (nonzero : Bool)
    (next : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  transcriptBlockProgram self row payload fun pair =>
    resultProgram
      (if nonzero then sampler.gamma_sample pair.1 else sampler.ordinary_sample pair.1)
      fun out => next (out, pair.2)

theorem transcript_scalar_source_program {A : Type} (oracle : Hash)
    (self : transcript.Transcript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (payload : Slice U8) (nonzero : Bool)
    (next : aspis_core.field.wide_exact.WideExact × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.scalar oracleDigest self row payload nonzero)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptScalarProgram self row payload nonzero next)).2 := by
  unfold transcript.Transcript.scalar transcriptScalarProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← transcript_block_source_program oracle self sameOracle row payload]
  apply effect_bind_congr
  rintro ⟨block, self1⟩
  simp only [uncurry_apply_pair, result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro out
  simp only [lift, trace.value, bind_tc_eq, bind_ok]

/-- Complete Program for Transcript.scalar_k (3 duplex reads + pure QM31 sampling). -/
def transcriptScalarKProgram {A : Type} (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8)
    (next : aspis_core.field.QM31 × transcript.Transcript Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  transcriptBlockProgram self row payload fun pair =>
    resultProgram (sampler.qm31_sample pair.1) fun out =>
      resultProgram (aspis_core.field.wide_exact.WideExact.from_qm31 out) fun _ =>
        next (out, pair.2)

theorem transcript_scalar_k_source_program {A : Type} (oracle : Hash)
    (self : transcript.Transcript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (payload : Slice U8)
    (next : aspis_core.field.QM31 × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.scalar_k oracleDigest self row payload)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptScalarKProgram self row payload next)).2 := by
  unfold transcript.Transcript.scalar_k transcriptScalarKProgram
  simp only [bind_tc_eq, Std.bind_assoc]
  rw [← transcript_block_source_program oracle self sameOracle row payload]
  apply effect_bind_congr
  rintro ⟨block, self1⟩
  simp only [uncurry_apply_pair, result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro out
  simp only [lift, trace.value, bind_tc_eq, bind_ok, Std.bind_assoc, result_program_eval]

#print axioms private_leaf_hash_address
#print axioms private_leaf_hash_source_program
#print axioms binary_parent_address
#print axioms binary_parent_source_program
#print axioms derive_private_salt_step_source_program
#print axioms transcript_new_source_program
#print axioms transcript_absorb_model_address
#print axioms transcript_absorb_source_program
#print axioms duplex_squeeze_address
#print axioms duplex_advance_address
#print axioms transcript_block_source_program
#print axioms transcript_scalar_source_program
#print axioms transcript_scalar_k_source_program
end PTOP.R2L.Gm
end
