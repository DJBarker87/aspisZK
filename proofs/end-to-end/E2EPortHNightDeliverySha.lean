import E2EPortHNightSha

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Result AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw

abbrev DeliveryResult := core.result.Result Unit solana_program_error.ProgramError

/-- The translated carrier checks through the direct hashv site.
Early Rust errors finish the program before any hash query. -/
def deliveryPrefix
  (sysvar_data : Slice Std.U8) (program_id : Array Std.U8 32#usize)
  (withdrawal : Bool) : Result (solana_program_error.ProgramError ⊕ Parts)
  := do
  let i := Slice.len sysvar_data
  if i < 2#usize
  then
    let pe ←
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.InvalidInstructionsSysvar
    ok (.inl pe)
  else
    let i1 := Slice.len sysvar_data
    let i2 ← lift (Std.Usize.wrapping_sub i1 2#usize)
    let o ← pair_forest.sysvar_u16_v1 sysvar_data i2
    match o with
    | none =>
      let pe ←
        core.convert.IntoFrom.into
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
          error.PoolV1ProgramError.InvalidInstructionsSysvar
      ok (.inl pe)
    | some value =>
      if value = 0#usize
      then
        let pe ←
          core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidDeliveryCarrier
        ok (.inl pe)
      else
        let o1 ← pair_forest.sysvar_instruction_ranges_v1 sysvar_data value
        match o1 with
        | none =>
          let pe ←
            core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidInstructionsSysvar
          ok (.inl pe)
        | some ranges =>
          let (current_program, _, _) := ranges
          let i3 ← lift (Std.Usize.wrapping_add current_program 32#usize)
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sysvar_data
              { start := current_program, «end» := i3 }
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) program_id ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
          if b
          then
            let pe ←
              core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.InvalidDeliveryCarrier
            ok (.inl pe)
          else
            let i4 ← lift (Std.Usize.wrapping_sub value 1#usize)
            let o2 ← pair_forest.sysvar_instruction_ranges_v1 sysvar_data i4
            match o2 with
            | none =>
              let pe ←
                core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.InvalidInstructionsSysvar
              ok (.inl pe)
            | some ranges1 =>
              let (program, body, len) := ranges1
              let i5 ← lift (Std.Usize.wrapping_add program 32#usize)
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                  sysvar_data { start := program, «end» := i5 }
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                  aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_CARRIER_PROGRAM
                  ()
              let b1 ←
                core.cmp.PartialEq.ne.trait_default
                  (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2
                  s3
              if b1
              then
                let pe ←
                  core.convert.IntoFrom.into
                    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                    error.PoolV1ProgramError.InvalidDeliveryCarrier
                ok (.inl pe)
              else
                if len <
                  aspis_statement.pool_v1.delivery_digest.POOL_V2_DELIVERY_CARRIER_MIN_BYTES
                then
                  let pe ←
                    core.convert.IntoFrom.into
                      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                      error.PoolV1ProgramError.InvalidDeliveryCarrier
                  ok (.inl pe)
                else
                  if len >
                    aspis_statement.pool_v1.delivery_digest.POOL_V2_DELIVERY_CARRIER_MAX_BYTES
                  then
                    let pe ←
                      core.convert.IntoFrom.into
                        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                        error.PoolV1ProgramError.InvalidDeliveryCarrier
                    ok (.inl pe)
                  else
                    let i6 ← lift (Std.Usize.wrapping_add body len)
                    let carrier ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        sysvar_data { start := body, «end» := i6 }
                    let kind ← if withdrawal
                                 then ok 2#u8
                                 else ok 1#u8
                    let s4 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                        carrier { «end» := 4#usize }
                    let s5 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                        aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_CARRIER_MAGIC
                        ()
                    let b2 ←
                      core.cmp.PartialEq.ne.trait_default
                        (Slice.Insts.CoreCmpPartialEqSlice
                        core.cmp.PartialEqU8) s4 s5
                    if b2
                    then
                      let pe ←
                        core.convert.IntoFrom.into
                          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                          error.PoolV1ProgramError.InvalidDeliveryCarrier
                      ok (.inl pe)
                    else
                      let i7 ← Slice.index_usize carrier 4#usize
                      if i7 !=
                        aspis_statement.pool_v1.delivery_digest.POOL_V2_DELIVERY_CARRIER_VERSION
                      then
                        let pe ←
                          core.convert.IntoFrom.into
                            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                            error.PoolV1ProgramError.InvalidDeliveryCarrier
                        ok (.inl pe)
                      else
                        let i8 ←
                          Slice.index_usize carrier
                            aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_CARRIER_KIND_OFFSET
                        if i8 != kind
                        then
                          let pe ←
                            core.convert.IntoFrom.into
                              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                              error.PoolV1ProgramError.InvalidDeliveryCarrier
                          ok (.inl pe)
                        else
                          let i9 ←
                            Slice.index_usize carrier
                              aspis_statement.pool_v1.delivery_digest.POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET
                          if i9 = 0#u8
                          then
                            let pe ←
                              core.convert.IntoFrom.into
                                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                                error.PoolV1ProgramError.InvalidDeliveryCarrier
                            ok (.inl pe)
                          else
                            let s6 ←
                              core.slice.index.Slice.index
                                (core.slice.index.SliceIndexRangeFromUsizeSlice
                                Std.U8) carrier
                                {
                                  start :=
                                    aspis_statement.pool_v1.delivery_digest.POOL_V2_DELIVERY_RANGE_START
                                }
                            let s7 ←
                              lift (Array.to_slice
                                (Array.make 2#usize [
                                  aspis_statement.pool_v1.delivery_digest.POOL_V1_DELIVERY_DIGEST_DOMAIN,
                                  s6
                                  ]))
                            ok (.inr s7)


def deliveryFinish (expected_digest digest : DigestBytes) : Result DeliveryResult := do
  let b3 ←
    core.array.equality.PartialEqArray.ne
      core.cmp.PartialEqU8 digest expected_digest
  if b3
  then
    let pe ←
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.DeliveryDigestMismatch
    ok (core.result.Result.Err pe)
  else ok (core.result.Result.Ok ())

def delivery (sysvarData : Slice U8) (program : DigestBytes)
    (withdrawal : Bool) (expected : DigestBytes) : Trace DeliveryResult :=
  (Trace.lift (deliveryPrefix sysvarData program withdrawal)).bind fun start =>
    match start with
    | .inl error => Trace.lift (.ok (.Err error))
    | .inr parts => (query parts).bind fun digest => Trace.lift (deliveryFinish expected digest)

private def finishPrefix (expected : DigestBytes) (start : Result (solana_program_error.ProgramError ⊕ Parts)) :
    Result DeliveryResult :=
  Aeneas.Std.bind start fun
    | .inl error => .ok (.Err error)
    | .inr parts => Aeneas.Std.bind (sdkDigest parts) (deliveryFinish expected)

private theorem finishPrefix_bind {α : Type} (expected : DigestBytes)
    (r : Result α) (k : α → Result (solana_program_error.ProgramError ⊕ Parts)) :
    finishPrefix expected (Aeneas.Std.bind r k) =
      Aeneas.Std.bind r (fun a => finishPrefix expected (k a)) := by
  simp only [finishPrefix, Aeneas.Std.bind_assoc]

private theorem sharedPrefix {α : Type} (expected : DigestBytes)
    (r : Result α) (before : α → Result (solana_program_error.ProgramError ⊕ Parts))
    (after : α → Result DeliveryResult)
    (same : ∀ a, finishPrefix expected (before a) = after a) :
    finishPrefix expected (Aeneas.Std.bind r before) = Aeneas.Std.bind r after := by
  rw [finishPrefix_bind]
  simp only [same]

private theorem sharedIf (expected : DigestBytes) (c : Prop) [Decidable c]
    (beforeYes beforeNo : Result (solana_program_error.ProgramError ⊕ Parts)) (afterYes afterNo : Result DeliveryResult)
    (yes : finishPrefix expected beforeYes = afterYes)
    (no : finishPrefix expected beforeNo = afterNo) :
    finishPrefix expected (if c then beforeYes else beforeNo) =
      if c then afterYes else afterNo := by
  by_cases h : c
  · simpa only [ite_eq_left h] using yes
  · simpa only [ite_eq_right h] using no

private theorem finishPrefix_early (expected : DigestBytes) (error : solana_program_error.ProgramError) :
    finishPrefix expected (.ok (.inl error)) = .ok (.Err error) := by
  simp only [finishPrefix, bind_ok]

private theorem finishPrefix_reached (expected : DigestBytes) (parts : Parts) :
    finishPrefix expected (.ok (.inr parts)) =
      Aeneas.Std.bind (sdkDigest parts) (deliveryFinish expected) := by
  simp only [finishPrefix, bind_ok]

set_option maxRecDepth 512 in
theorem delivery_sdk (sysvarData : Slice U8) (program : DigestBytes)
    (withdrawal : Bool) (expected : DigestBytes) :
    outcome sdkDigest (delivery sysvarData program withdrawal expected) =
      pair_forest.check_delivery_carrier_bytes_v1 sysvarData program withdrawal expected := by
  have eq : outcome sdkDigest (delivery sysvarData program withdrawal expected) =
      finishPrefix expected (deliveryPrefix sysvarData program withdrawal) := by
    simp only [delivery, outcome_bind, outcome_lift, finishPrefix]
    apply congrArg (Aeneas.Std.bind (deliveryPrefix sysvarData program withdrawal))
    funext start
    cases start <;> simp only [outcome_lift, outcome_bind, outcome_query]
  rw [eq]
  clear eq
  unfold deliveryPrefix pair_forest.check_delivery_carrier_bytes_v1
  dsimp only
  repeat' first
    | (apply sharedPrefix; intro arg; try casesm Option _)
    | apply sharedIf
    | apply finishPrefix_early
    | (rw [finishPrefix_reached]; simp only [sdkDigest, Aeneas.Std.bind_assoc])
  rfl

/-- Exact sequence for either start outcome, with no assumption of
carrier acceptance or digest equality. -/
theorem delivery_log (digest : Parts → Result DigestBytes) (sysvarData : Slice U8)
    (program : DigestBytes) (withdrawal : Bool) (expected : DigestBytes) :
    (eval digest (delivery sysvarData program withdrawal expected)).1 =
      match (deliveryPrefix sysvarData program withdrawal).match with
      | .ok (.inr parts) => [(parts, digest parts)]
      | _ => [] := by
  unfold delivery
  rcases AspisE2E.PoolCostF.result_trichotomy (deliveryPrefix sysvarData program withdrawal) with
    ⟨p, h⟩ | ⟨e, h⟩ | h
  · cases p with
    | inl r => simp [h, Trace.bind, Trace.lift, AspisV8R19.OracleProgramOps.bind, eval]
    | inr parts =>
      rcases AspisE2E.PoolCostF.result_trichotomy (digest parts) with
        ⟨bytes, hd⟩ | ⟨e, hd⟩ | hd <;>
        simp [h, hd, Trace.bind, Trace.lift, AspisV8R19.OracleProgramOps.bind, query, eval]
  · simp [h, Trace.bind, Trace.lift, AspisV8R19.OracleProgramOps.bind, eval]
  · simp [h, Trace.bind, Trace.lift, AspisV8R19.OracleProgramOps.bind, eval]

/-- Successful carrier validation always passes the digest site. The query
uses exactly the slices returned by the executed prefix. -/
theorem delivery_accept_log (sysvarData : Slice U8) (program : DigestBytes) (withdrawal : Bool)
    (expected : DigestBytes)
    (accepted : pair_forest.check_delivery_carrier_bytes_v1 sysvarData program withdrawal expected =
      .ok (.Ok ())) :
    ∃ parts, deliveryPrefix sysvarData program withdrawal = .ok (.inr parts) ∧
      (eval sdkDigest (delivery sysvarData program withdrawal expected)).1 =
        [(parts, sdkDigest parts)] := by
  rw [← delivery_sdk] at accepted
  unfold delivery at accepted
  rw [outcome_bind, outcome_lift] at accepted
  rcases AspisE2E.PoolCostF.result_trichotomy (deliveryPrefix sysvarData program withdrawal) with
    ⟨p, h⟩ | ⟨e, h⟩ | h
  · cases p with
    | inl err =>
      rw [h, bind_ok, outcome_lift] at accepted
      cases Result.ok_injective accepted
    | inr parts =>
      exact ⟨parts, h, by simp [delivery_log, h]⟩
  · simp [h] at accepted
  · simp [h] at accepted

#print axioms delivery_sdk
#print axioms delivery_log
#print axioms delivery_accept_log

end AspisE2E.PortH.Night.Sha
