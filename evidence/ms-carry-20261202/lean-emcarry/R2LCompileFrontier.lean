import R2LCompileFieldsChain

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-- The twenty source rows in increasing index order. -/
def frontierWords (values : Array (Array aspis_core.field.M31 8#usize) 20#usize) :
    List (List aspis_core.field.M31) :=
  [ (values[0]!).val,
    (values[1]!).val,
    (values[2]!).val,
    (values[3]!).val,
    (values[4]!).val,
    (values[5]!).val,
    (values[6]!).val,
    (values[7]!).val,
    (values[8]!).val,
    (values[9]!).val,
    (values[10]!).val,
    (values[11]!).val,
    (values[12]!).val,
    (values[13]!).val,
    (values[14]!).val,
    (values[15]!).val,
    (values[16]!).val,
    (values[17]!).val,
    (values[18]!).val,
    (values[19]!).val ]

/-- Complete equation for the exact unrolled frontier wrapper. Fields are
visited in order, and the first Rust error retains the corresponding prefix.
The checked Vec panic of fieldsRun remains an Aeneas failure. -/
theorem frontier_spec (out : alloc.vec.Vec U8)
    (values : Array (Array aspis_core.field.M31 8#usize) 20#usize) :
    r0.Public.public_bytes.frontier out values = chunksRun (frontierWords values) out := by
  -- Normalize the pure continuation without splitting any field result.
  simp only [r0.Public.public_bytes.frontier,
    I2.idx_ok29 values 0#usize (by decide),
    I2.idx_ok29 values 1#usize (by decide),
    I2.idx_ok29 values 2#usize (by decide),
    I2.idx_ok29 values 3#usize (by decide),
    I2.idx_ok29 values 4#usize (by decide),
    I2.idx_ok29 values 5#usize (by decide),
    I2.idx_ok29 values 6#usize (by decide),
    I2.idx_ok29 values 7#usize (by decide),
    I2.idx_ok29 values 8#usize (by decide),
    I2.idx_ok29 values 9#usize (by decide),
    I2.idx_ok29 values 10#usize (by decide),
    I2.idx_ok29 values 11#usize (by decide),
    I2.idx_ok29 values 12#usize (by decide),
    I2.idx_ok29 values 13#usize (by decide),
    I2.idx_ok29 values 14#usize (by decide),
    I2.idx_ok29 values 15#usize (by decide),
    I2.idx_ok29 values 16#usize (by decide),
    I2.idx_ok29 values 17#usize (by decide),
    I2.idx_ok29 values 18#usize (by decide),
    I2.idx_ok29 values 19#usize (by decide),
    lift, Aeneas.Std.bind_ok, fields_spec, Array.val_to_slice,
    frontierWords, chunksRun, fieldsThen, Aeneas.Std.bind_tc_eq]
  -- The emitter uses Aeneas.Std.uncurry, not the root uncurry function.
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _)
       funext pair
       rcases pair with ⟨r, o⟩
       simp only [Aeneas.Std.uncurry_apply_pair]
       cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
         Aeneas.Std.bind_ok,
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
         Aeneas.Std.bind_tc_ok, core.convert.FromSame.from])

#print axioms frontier_spec
end PTOP.R2L.Compile
