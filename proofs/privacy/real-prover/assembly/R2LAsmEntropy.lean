import R2LAsmRetry

/-! # R2LAsmEntropy — OS Entropy Tape & `PublicationSecrets` Provider Alignment

Deliverable 3 of job `gm-r2lasm` (frozen pin `pin-20261202-v2`, format `pin3`).
Proves directly against frozen `ProverAspis.Funs`:
1. `call_sampler_refines`: `StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy`
   under `callEntropy available failure` draws attempt `k`'s exact `(coinsOf50 pc k)`
   coordinates, returning `encodeEntropy wrap32 detailed.1` and advancing the shared cursor.
2. `provider_attempt_cursor_bookkeeping`: `RealR1_client.publication.PublicationSecrets`'s
   `AttemptSecretsProvider.attempt_secrets` reads `(coinsOf50 pc k).1` from
   `sourceCallerKeys pc`, runs `getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)`,
   strictly raises `cursorRank` from `16 * k` to `16 * (k + 1)`, and preserves `ProviderReady`
   for attempt `k + 1` (matching `compiled_single_attempt_with_entropy`).
3. `attemptCode21_entropy_error`: when `getSecrets` returns `.error b`, the model attempt
   `attemptCode21 (withCoins50 s pc) k store` makes zero oracle queries, preserves `store`,
   and terminates with `.terminal (if b then .entropyOS else .entropyZero)`.
4. `publication_provider_step_interface`: inhabits `ProviderStepInterface` for the real
   emitted `PublicationSecrets` provider over `CallEntropyState`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm

open Aeneas Aeneas.Std Result ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_entropy

attribute [local instance] Classical.propDecidable

/-! ### 1. Zeroizing wrapper contract & byte/pair/array lemmas -/

abbrev byteZeroize (n : Usize) :=
  Array.Insts.ZeroizeZeroize n (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)

/-- Behavioral contract for opaque `zeroize.Zeroizing<[u8; n]>`. -/
structure ZeroizingArrayRow (n : Usize)
    (wrap : Array U8 n → zeroize.Zeroizing (Array U8 n)) : Prop where
  new_eq : ∀ a, zeroize.Zeroizing.new (byteZeroize n) a = ok (wrap a)
  deref_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (byteZeroize n)
    (wrap a) = ok a
  deref_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut (byteZeroize n)
    (wrap a) = ok (a, wrap)
  as_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut
    (Array.Insts.CoreConvertAsMutSlice U8 n) (byteZeroize n) (wrap a) =
    ok ((Array.to_slice_mut a).1, fun s => wrap ((Array.to_slice_mut a).2 s))

theorem sourceByte_val (b : U8) : (sourceByte b).val = b.val :=
  Nat.mod_eq_of_lt b.lt_succ_max

theorem sourceByte_ofNat (b : AspisV8R19.DuplexFrames.Byte) :
    sourceByte (U8.ofNatCore b.val b.isLt) = b := by
  apply Fin.ext
  rw [sourceByte_val, U8.ofNatCore_val_eq]

theorem sourceState_bytes (s : State) :
    (sourceState s).val.map sourceByte = bytes s := by
  simp only [sourceState, Array.make_val, bytes, List.map_ofFn]
  congr 1
  funext i
  exact sourceByte_ofNat (s i)

theorem sourceState_val_injective {s t : State}
    (h : (sourceState s).val = (sourceState t).val) : s = t := by
  have hb := congrArg (List.map sourceByte) h
  rw [sourceState_bytes, sourceState_bytes] at hb
  exact List.ofFn_injective hb

theorem sourceState_zero_val :
    (sourceState (fun _ => 0)).val = (Array.repeat 32#usize 0#u8).val := by
  simp [sourceState, Array.make_val, List.ofFn_const, Array.repeat]
  apply UScalar.eq_of_val_eq
  rw [U8.ofNatCore_val_eq]
  rfl

theorem sourceState_eq_zero_iff (s : State) :
    (sourceState s).val = (Array.repeat 32#usize 0#u8).val ↔ ¬nonzero s := by
  rw [← sourceState_zero_val]
  constructor
  · intro h
    have hz := sourceState_val_injective h
    simp [hz, nonzero]
  · intro h
    have hz : s = fun _ => 0 := by
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    rw [hz]

def sourcePair (root salt : State) : Array U8 64#usize :=
  Array.make 64#usize ((sourceState root).val ++ (sourceState salt).val)
    (by simp [sourceState, Array.make])

theorem sourcePair_first (root salt : State) :
    (sourcePair root salt).val.take 32 = (sourceState root).val := by
  have h : (sourceState root).val.length = 32 := by simp [sourceState, Array.make]
  change (((sourceState root).val ++ (sourceState salt).val).take 32) = _
  simpa only [h] using @List.take_left U8 (sourceState root).val (sourceState salt).val

theorem sourcePair_second (root salt : State) :
    (sourcePair root salt).val.drop 32 = (sourceState salt).val := by
  have h : (sourceState root).val.length = 32 := by simp [sourceState, Array.make]
  change (((sourceState root).val ++ (sourceState salt).val).drop 32) = _
  simpa only [h] using @List.drop_left U8 (sourceState root).val (sourceState salt).val

theorem allM_zip_eq {A : Type} [DecidableEq A] (p : A × A → Result Bool)
    (hp : ∀ x y, p (x, y) = ok (decide (x = y)))
    (xs ys : List A) (size : xs.length = ys.length) :
    List.allM p (List.zip xs ys) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at size
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have hs : xs.length = ys.length := by simpa using size
      simp only [List.zip_cons_cons, List.allM, hp, bind_tc_eq, bind_ok]
      by_cases h : x = y
      · subst y
        simpa using ih ys hs
      · simp [h]
        rfl

theorem byte_eq_list (xs ys : List U8) (size : xs.length = ys.length) :
    List.allM (fun (p : U8 × U8) => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      ok (!b)) (List.zip xs ys) = ok (decide (xs = ys)) := by
  apply allM_zip_eq _ _ xs ys size
  intro x y
  simp [core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.ne, liftFun2, lift,
    bind_tc_eq, bind_ok]
  exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩

theorem byte_array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (decide (a.val = b.val)) := by
  simp only [core.array.equality.PartialEqArray.eq, Array.length, Array.property, ↓reduceIte]
  exact byte_eq_list a.val b.val (a.property.trans b.property.symm)

theorem byte_array_ne {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      ok (decide (a.val ≠ b.val)) := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq, bind_tc_eq, bind_ok]

theorem sourceState_ne_zero (s : State) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      (sourceState s) (Array.repeat 32#usize 0#u8) = ok (decide (nonzero s)) := by
  simp only [byte_array_ne, ne_eq, sourceState_eq_zero_iff, not_not]

theorem array_mut_slice {n : Usize} (a : Array U8 n) :
    (Array.to_slice_mut a).1 = a.to_slice := rfl

theorem array_back_slice {n : Usize} (old replacement : Array U8 n) :
    (Array.to_slice_mut old).2 replacement.to_slice = replacement := by
  apply Aeneas.Std.Array.ext
  simp [Array.to_slice_mut, Array.from_slice, Array.to_slice]

theorem copy_equal_array_slices {n : Usize} (old replacement : Array U8 n) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 old.to_slice replacement.to_slice =
      ok replacement.to_slice := by
  simp [core.slice.Slice.copy_from_slice, Array.to_slice, Slice.len]

theorem sourcePair_index_first (root salt : State) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (sourcePair root salt)
      { «end» := 32#usize } = ok (sourceState root).to_slice := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · apply congrArg ok
    apply Aeneas.Std.Slice.ext
    simpa [Array.to_slice, Slice.from_val, List.slice] using sourcePair_first root salt
  · rename_i h
    exfalso
    apply h
    simp [UScalar.le_equiv, Slice.length, Array.to_slice]

theorem sourcePair_index_second (root salt : State) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (sourcePair root salt)
      { start := 32#usize } = ok (sourceState salt).to_slice := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · apply congrArg ok
    apply Aeneas.Std.Slice.ext
    simpa [Slice.drop, Array.to_slice, Slice.from_val] using sourcePair_second root salt
  · rename_i h
    exfalso
    apply h
    simp [Slice.length, Array.to_slice]

/-! ### 2. Draw range, detailed entropy trace, and shared cursor over `PC50` -/

def drawIndex (k : Nat) (h : k ≤ 16) : Usize :=
  Usize.ofNatCore k (by
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    simp only [UScalarTy.Usize_numBits_eq]
    omega)

theorem drawIndex_val (k : Nat) (h : k ≤ 16) : (drawIndex k h).val = k :=
  Usize.ofNatCore_val_eq _

def drawRange (k : Nat) (h : k ≤ 16) : core.ops.range.Range Usize :=
  ⟨drawIndex k h, 16#usize⟩

theorem drawRange_next (k : Nat) (h : k < 16) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (drawRange k (by omega)) =
      ok (some (drawIndex k (by omega)), drawRange (k + 1) (by omega)) := by
  have hmax : (drawIndex k (by omega)).val < UScalar.max .Usize := by
    rw [drawIndex_val]
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  have hkmax : k < UScalar.max .Usize := by simpa only [drawIndex_val] using hmax
  simp [drawRange, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hkmax, drawIndex_val, h, bind_tc_eq, bind_ok]
  all_goals rfl

theorem drawRange_end :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (drawRange 16 (by decide)) =
      ok (none, drawRange 16 (by decide)) := by
  simp [drawRange, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, drawIndex_val]

theorem drawList_cons (j : Nat) (h : j < 16) :
    (List.finRange 16).drop j = ⟨j, h⟩ :: (List.finRange 16).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_finRange]
  rfl

def entropyDetailed (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    List (Fin 16) → Except (Option getrandom_1.error.Error) Secrets × List (Fin 16)
  | [] => (.error none, [])
  | i :: is => if !available i then (.error (some (failure i)), [i]) else
      if nonzero (t i).1 ∧ nonzero (t i).2 then
        (.ok ⟨nonce, (t i).1, (t i).2⟩, [i]) else
        let next := entropyDetailed nonce t available failure is
        (next.1, i :: next.2)

def eraseEntropyError : Except (Option getrandom_1.error.Error) Secrets → Except Bool Secrets
  | .ok secret => .ok secret
  | .error none => .error false
  | .error (some _) => .error true

theorem entropyDetailed_result (nonce : State) (t : PrivateTape)
    (available : Fin 16 → Bool) (failure : Fin 16 → getrandom_1.error.Error)
    (is : List (Fin 16)) :
    eraseEntropyError (entropyDetailed nonce t available failure is).1 =
      entropy nonce t available is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [entropyDetailed, entropy]
    split
    · rfl
    · split
      · rfl
      · exact ih

def getSecretsDetailed (coins : Coins) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    Except (Option getrandom_1.error.Error) Secrets × List (Fin 16) :=
  if nonzero coins.1 then entropyDetailed coins.1 coins.2 available failure (List.finRange 16)
  else (.error none, [])

theorem getSecretsDetailed_result (coins : Coins) (available : Fin 16 → Bool)
    (failure : Fin 16 → getrandom_1.error.Error) :
    eraseEntropyError (getSecretsDetailed coins available failure).1 =
      getSecrets coins available := by
  unfold getSecretsDetailed getSecrets
  split
  · exact entropyDetailed_result coins.1 coins.2 available failure (List.finRange 16)
  · rfl

structure SharedCursor where
  attempt : Nat
  draw : Nat
  fills : Nat
  deriving DecidableEq

def cursorRank (s : SharedCursor) : Nat := 16 * s.attempt + s.draw

def sharedNext (s : SharedCursor) (accepted : Prop) [Decidable accepted] : SharedCursor :=
  if accepted then ⟨s.attempt + 1, 0, s.fills + 1⟩
  else ⟨s.attempt, s.draw + 1, s.fills + 1⟩

def sharedFinish (s : SharedCursor)
    (result : Except (Option getrandom_1.error.Error) Secrets) (reads : Nat) : SharedCursor :=
  match result with
  | .ok _ => ⟨s.attempt + 1, 0, s.fills + reads⟩
  | .error _ => ⟨s.attempt, s.draw + reads, s.fills + reads⟩

theorem shared_finish_rejected (s : SharedCursor)
    (result : Except (Option getrandom_1.error.Error) Secrets) (reads : Nat) :
    sharedFinish (sharedNext s False) result reads = sharedFinish s result (reads + 1) := by
  cases result <;> simp [sharedFinish, sharedNext, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

abbrev CallEntropyState := PC50 × SharedCursor

def sharedEntropy (tapes : Fin 8 → PrivateTape)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : EntropySource SharedCursor where
  fill s buffer :=
    if hk : s.attempt < 8 then
      if hj : s.draw < 16 then
        if buffer.val.length = 64 then
          let k : Fin 8 := ⟨s.attempt, hk⟩
          let j : Fin 16 := ⟨s.draw, hj⟩
          if available k j then
            ok (.Ok (), sharedNext s (nonzero (tapes k j).1 ∧ nonzero (tapes k j).2),
              (sourcePair (tapes k j).1 (tapes k j).2).to_slice)
          else ok (.Err (failure k j), sharedNext s False, buffer)
        else fail .panic
      else fail .panic
    else fail .panic

def callEntropy (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) : EntropySource CallEntropyState where
  fill state buffer := do
    let (result, cursor, out) ←
      (sharedEntropy (fun k => (coinsOf50 state.1 k).2) available failure).fill state.2 buffer
    ok (result, (state.1, cursor), out)

def initialCallEntropy (pc : PC50) : CallEntropyState := (pc, ⟨0, 0, 0⟩)

theorem call_fill_success (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (ready : available k j = true) :
    (callEntropy available failure).fill (pc, ⟨k.val, j.val, n⟩) buffer =
      ok (.Ok (), (pc, sharedNext ⟨k.val, j.val, n⟩
          (nonzero ((coinsOf50 pc k).2 j).1 ∧ nonzero ((coinsOf50 pc k).2 j).2)),
        (sourcePair ((coinsOf50 pc k).2 j).1 ((coinsOf50 pc k).2 j).2).to_slice) := by
  simp only [callEntropy, sharedEntropy, k.isLt, j.isLt, size, ready, ↓reduceDIte, ↓reduceIte,
    bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

theorem call_fill_error (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (k : Fin 8) (j : Fin 16) (n : Nat) (buffer : Slice U8)
    (size : buffer.val.length = 64) (failed : available k j = false) :
    (callEntropy available failure).fill (pc, ⟨k.val, j.val, n⟩) buffer =
      ok (.Err (failure k j), (pc, ⟨k.val, j.val + 1, n + 1⟩), buffer) := by
  simp only [callEntropy, sharedEntropy, k.isLt, j.isLt, size, failed, ↓reduceDIte, ↓reduceIte,
    Bool.false_eq_true, sharedNext, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

/-! ### 3. Emitted sampler & `PublicationSecrets` provider refinement -/

def wrappedSecrets (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (nonce : Array U8 32#usize) (root salt : State) : StateOnlyAttemptSecrets :=
  ⟨nonce, wrap32 (sourceState root), wrap32 (sourceState salt)⟩

def encodeEntropy (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)) :
    Except (Option getrandom_1.error.Error) Secrets →
      core.result.Result StateOnlyAttemptSecrets StateOnlyAttemptEntropyError
  | .ok s => .Ok (wrappedSecrets wrap32 (sourceState s.nonce) s.root s.saltSeed)
  | .error none => .Err .RepeatedZeroBlock
  | .error (some error) => .Err (.Os error)

def providerEntropyResult
    (r : core.result.Result StateOnlyAttemptSecrets StateOnlyAttemptEntropyError) :
    core.result.Result StateOnlyAttemptSecrets verifier.Error :=
  match r with
  | .Ok secret => .Ok secret
  | .Err _ => .Err .Entropy

theorem sampler_loop_unroll {T : Type} (inst : EntropySource T)
    (iter : core.ops.range.Range Usize) (nonce : Array U8 32#usize) (state : T) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst iter nonce state = (do
      let step ← StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state
      match step with
      | .done result => ok result
      | .cont next => StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst next.1 nonce next.2) := by
  unfold StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
  rw [loop]
  simp only [Aeneas.Std.uncurry, bind_tc_eq]
  congr 1
  all_goals
    funext step
    cases step <;> rfl

theorem sampler_body_exhausted {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize) (state : T)
    (ended : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, next)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      ok (ControlFlow.done (.Err .RepeatedZeroBlock, state)) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    ended, bind_tc_eq, bind_ok, Aeneas.Std.uncurry]

theorem sampler_body_os_error {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize)
    (state state' : T) (i : Usize) (error : getrandom_1.error.Error) (out : Slice U8)
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row64 : ZeroizingArrayRow 64#usize wrap64)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i, next))
    (fill : inst.fill state (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
      ok (.Err error, state', out)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      ok (ControlFlow.done (.Err (.Os error), state')) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    step, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, row64.new_eq, row64.as_mut_eq, fill]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError,
    StateOnlyAttemptEntropyError.Insts.CoreConvertFromError.from]

theorem sampler_body_filled {T : Type} (inst : EntropySource T)
    (nonce : Array U8 32#usize) (iter next : core.ops.range.Range Usize)
    (state state' : T) (i : Usize) (root salt : State)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i, next))
    (fill : inst.fill state (Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1 =
      ok (.Ok (), state', (sourcePair root salt).to_slice)) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state =
      if nonzero root ∧ nonzero salt then
        ok (ControlFlow.done (.Ok (wrappedSecrets wrap32 nonce root salt), state'))
      else ok (ControlFlow.cont (next, state')) := by
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body,
    step, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, row64.new_eq, row64.as_mut_eq, fill,
    core.result.Result.Insts.CoreOpsTry.branch, row32.new_eq, row32.deref_mut_eq,
    lift, array_back_slice, row64.deref_eq, sourcePair_index_first, sourcePair_index_second,
    row32.deref_eq]
  simp only [array_mut_slice, copy_equal_array_slices, bind_tc_eq, bind_ok,
    array_back_slice, row32.deref_eq, sourceState_ne_zero]
  by_cases hr : nonzero root <;> by_cases hs : nonzero salt <;>
    simp [hr, hs, wrappedSecrets]

theorem call_sampler_loop_refines (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (j n : Nat) (hj : j ≤ 16) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
      (callEntropy available failure) (drawRange j hj)
      (sourceState (coinsOf50 pc k).1) (pc, ⟨k.val, j, n⟩) =
    let detailed := entropyDetailed (coinsOf50 pc k).1 (coinsOf50 pc k).2
      (available k) (failure k) ((List.finRange 16).drop j)
    ok (encodeEntropy wrap32 detailed.1,
      (pc, sharedFinish ⟨k.val, j, n⟩ detailed.1 detailed.2.length)) := by
  suffices ∀ fuel j n (hj : j ≤ 16), j + fuel = 16 →
      StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
        (callEntropy available failure) (drawRange j hj)
        (sourceState (coinsOf50 pc k).1) (pc, ⟨k.val, j, n⟩) =
      let detailed := entropyDetailed (coinsOf50 pc k).1 (coinsOf50 pc k).2
        (available k) (failure k) ((List.finRange 16).drop j)
      ok (encodeEntropy wrap32 detailed.1,
        (pc, sharedFinish ⟨k.val, j, n⟩ detailed.1 detailed.2.length)) by
    exact this (16 - j) j n hj (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro j n hj hsum
    have he : j = 16 := by omega
    subst j
    rw [sampler_loop_unroll, sampler_body_exhausted _ _ _ _ _ drawRange_end]
    simp [bind_tc_eq, bind_ok, entropyDetailed, encodeEntropy, sharedFinish]
  | succ fuel ih =>
    intro j n hj hsum
    have hjlt : j < 16 := by omega
    let i : Fin 16 := ⟨j, hjlt⟩
    have hsize : ((Array.to_slice_mut (Array.repeat 64#usize 0#u8)).1).val.length = 64 := by
      simp [Array.to_slice_mut, Array.to_slice]
    rw [sampler_loop_unroll, drawList_cons j hjlt]
    by_cases ready : available k i = true
    · have fill := call_fill_success pc available failure k i n _ hsize ready
      rw [sampler_body_filled _ _ _ _ _ _ _ _ _ wrap32 wrap64 row32 row64 (drawRange_next j hjlt) fill]
      by_cases good : nonzero ((coinsOf50 pc k).2 i).1 ∧ nonzero ((coinsOf50 pc k).2 i).2
      · simp [good, entropyDetailed, ready, encodeEntropy, i, bind_tc_eq, bind_ok,
          sharedNext, sharedFinish]
      · simp only [good, ite_false, sharedNext, bind_tc_eq, bind_ok]
        rw [ih (j + 1) (n + 1) (by omega) (by omega)]
        dsimp only [i] at ready good
        simp only [entropyDetailed, ready, Bool.not_true, Bool.false_eq_true, ite_false, good,
          List.length_cons]
        congr 1
        exact congrArg (fun s => (encodeEntropy wrap32
          (entropyDetailed (coinsOf50 pc k).1 (coinsOf50 pc k).2 (available k) (failure k)
            ((List.finRange 16).drop (j + 1))).1, (pc, s)))
          (shared_finish_rejected ⟨k.val, j, n⟩ _ _)
    · have failed : available k i = false := Bool.eq_false_iff.mpr ready
      have fill := call_fill_error pc available failure k i n _ hsize failed
      rw [sampler_body_os_error _ _ _ _ _ _ _ _ _ wrap64 row64 (drawRange_next j hjlt) fill]
      simp [entropyDetailed, failed, encodeEntropy, i, bind_tc_eq, bind_ok, sharedFinish]

/-- Complete emitted per-attempt sampler against `getSecretsDetailed (coinsOf50 pc k)`. -/
theorem call_sampler_refines (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (n : Nat) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy
      (callEntropy available failure) (sourceState (coinsOf50 pc k).1) (pc, ⟨k.val, 0, n⟩) =
    let detailed := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
    ok (encodeEntropy wrap32 detailed.1,
      (pc, sharedFinish ⟨k.val, 0, n⟩ detailed.1 detailed.2.length)) := by
  have zeroIndex : drawIndex 0 (by omega) = 0#usize := by
    apply UScalar.eq_of_val_eq
    exact drawIndex_val _ _
  have range0 : ({ start := 0#usize, «end» := ENTROPY_RETRY_LIMIT } : core.ops.range.Range Usize) =
      drawRange 0 (by omega) := by
    simp [drawRange, zeroIndex, ENTROPY_RETRY_LIMIT]
  simp only [StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy, byte_array_eq,
    sourceState_eq_zero_iff]
  by_cases nonz : nonzero (coinsOf50 pc k).1
  · simp only [nonz, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [range0]
    simpa [getSecretsDetailed, nonz] using
      call_sampler_loop_refines pc available failure wrap32 wrap64 row32 row64 k 0 n (by omega)
  · simp [nonz, getSecretsDetailed, encodeEntropy, sharedFinish]

/-! ### 4. `PublicationSecrets` provider invariant & `ProviderStepInterface` -/

def ProviderReady (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (k : Nat) : Prop :=
  self.keys = sourceCallerKeys pc ∧
  self.entered = count k ∧
  ∃ n, self.entropy = (pc, ⟨k, 0, n⟩)

def initPublicationSecrets (pc : PC50) :
    RealR1_client.publication.PublicationSecrets CallEntropyState :=
  { keys := sourceCallerKeys pc, entered := 0#usize, entropy := initialCallEntropy pc }

theorem initPublicationSecrets_ready (pc : PC50) :
    ProviderReady (initPublicationSecrets pc) pc 0 :=
  ⟨rfl, rfl, 0, rfl⟩

theorem source_caller_keys_index (pc : PC50) (ki : Usize) (hk : ki.val < 8) :
    Array.index_usize (sourceCallerKeys pc) ki = ok (sourceState (coinsOf50 pc ⟨ki.val, hk⟩).1) := by
  simp [Array.index_usize, sourceCallerKeys, Array.make_val, hk]
  match h : ki.val, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem publication_provider_attempt_refines (platform : I1.PlatformWord64)
    (self : RealR1_client.publication.PublicationSecrets CallEntropyState)
    (pc : PC50) (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (k : Fin 8) (n : Nat)
    (hkeys : self.keys = sourceCallerKeys pc)
    (hentered : self.entered = count k.val)
    (hcursor : self.entropy = (pc, ⟨k.val, 0, n⟩)) :
    let detailed := getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)
    let nextSelf := { self with
      entered := count (k.val + 1)
      entropy := (pc, sharedFinish ⟨k.val, 0, n⟩ detailed.1 detailed.2.length) }
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
      (callEntropy available failure) self (count k.val) =
      ok (providerEntropyResult (encodeEntropy wrap32 detailed.1), nextSelf) ∧
    (∀ secret, detailed.1 = .ok secret →
      ProviderReady nextSelf pc (k.val + 1) ∧
      cursorRank ⟨k.val, 0, n⟩ < cursorRank nextSelf.entropy.2) := by
  have hcv : (count k.val).val = k.val := count_val platform k.val (by omega)
  have hlt : (count k.val).val < 8 := by rw [hcv]; exact k.isLt
  have hfin : (⟨(count k.val).val, hlt⟩ : Fin 8) = k := Fin.ext hcv
  have hidx : Array.index_usize self.keys (count k.val) = ok (sourceState (coinsOf50 pc k).1) := by
    rw [hkeys]
    simpa only [hfin] using source_caller_keys_index pc (count k.val) hlt
  have hsam := call_sampler_refines pc available failure wrap32 wrap64 row32 row64 k n
  refine ⟨?_, ?_⟩
  · simp only [RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets,
      hentered, ↓reduceIte, hidx, hcursor, lift, bind_tc_eq, bind_ok, hsam, count]
    cases he : (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 with
    | ok sec => rfl
    | error err => cases err <;> rfl
  · intro secret hok
    refine ⟨⟨hkeys, rfl, n + (getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).2.length, ?_⟩, ?_⟩
    · simp [hok, sharedFinish]
    · simp [hok, sharedFinish, cursorRank]

/-! ### 5. Model entropy-error alignment & `ProviderStepInterface` inhabitation -/

/-- When model `getSecrets` returns `.error b` at attempt `k`, `attemptCode21` makes zero
oracle queries, leaves `store` unchanged, and returns `.terminal (if b then .entropyOS else .entropyZero)`. -/
theorem attemptCode21_entropy_error {C D : Type}
    (s : CallInputs21 C D) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8)
    (available : Fin 8 → Fin 16 → Bool) (b : Bool)
    (havail : (s.data k.val).available = available k)
    (herr : getSecrets (coinsOf50 pc k) (available k) = .error b) :
    (eval H (attemptCode21 (withCoins50 s pc) k.val store)).1 = [] ∧
    (eval H (attemptCode21 (withCoins50 s pc) k.val store)).2.store = store ∧
    (eval H (attemptCode21 (withCoins50 s pc) k.val store)).2.outcome =
      .terminal (if b then .entropyOS else .entropyZero) := by
  have hcoins : (attemptData7 (backbone21 (withCoins50 s pc)).data k.val store).coins =
      coinsOf50 pc k := by
    simp [attemptData7, backbone21, withCoins50, k.isLt]
  have hav : (attemptData7 (backbone21 (withCoins50 s pc)).data k.val store).available =
      available k := by
    simpa [attemptData7, backbone21, withCoins50] using havail
  have hst : (attemptData7 (backbone21 (withCoins50 s pc)).data k.val store).store = store := rfl
  have hpre : preludeProgram14m (attemptData7 (backbone21 (withCoins50 s pc)).data k.val store)
      (withCoins50 s pc).publicInput =
      .done ⟨.Rejected (if b then .entropyOS else .entropyZero), store, []⟩ := by
    simp only [preludeProgram14m, preludeCode, hcoins, hav, hst, herr]
  simp only [attemptCode21, hpre, eval_bind, record_eval, eval, List.nil_append,
    afterPrelude614m, afterPrelude314m, afterPrefix4, afterPrefix6, prefixMaterial4,
    openingMaterial6, finishAttempt21, prefixRun7, preludeCode, hcoins, hav, hst, herr,
    preludeFailure21, List.append_nil]
  cases b <;> simp

/-- Exact secrets extracted from `pc` at attempt `k`, wrapped for `StateOnlyAttemptSecrets`
(totalized arbitrarily on error/out-of-range branches, which are never invoked on `.Err .Entropy`). -/
def tapeSecret (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool) (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (k : Nat) : StateOnlyAttemptSecrets :=
  if hk : k < 8 then
    match (getSecretsDetailed (coinsOf50 pc ⟨k, hk⟩) (available ⟨k, hk⟩) (failure ⟨k, hk⟩)).1 with
    | .ok sec => wrappedSecrets wrap32 (sourceState sec.nonce) sec.root sec.saltSeed
    | .error _ => wrappedSecrets wrap32 (sourceState (coinsOf50 pc ⟨k, hk⟩).1) (fun _ => 0) (fun _ => 0)
  else wrappedSecrets wrap32 (Array.repeat 32#usize 0#u8) (fun _ => 0) (fun _ => 0)

/-- The real emitted `PublicationSecrets` provider with `callEntropy available failure`
directly inhabits `ProviderStepInterface` for all 8 attempts, with zero residual entropy-error
hypotheses beyond `havail` (`(s.data k).available = available k`) and `hfatal`
(`fatal .entropyOS = .Entropy ∧ fatal .entropyZero = .Entropy`). -/
theorem publication_provider_step_interface {C D : Type}
    (s : CallInputs21 C D)
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (fatal : Terminal21 → verifier.Error)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    ProviderStepInterface s
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (callEntropy available failure))
      (fun pc k self => ProviderReady self pc k)
      (tapeSecret wrap32 available failure)
      fatal := by
  constructor
  intro pc k hk self hready
  rcases hready with ⟨hkeys, hentered, n, hcursor⟩
  let kf : Fin 8 := ⟨k, hk⟩
  have href := publication_provider_attempt_refines platform self pc available failure
    wrap32 wrap64 row32 row64 kf n hkeys hentered hcursor
  rcases href with ⟨hstep, hsucc⟩
  dsimp only at hstep hsucc
  cases hd : (getSecretsDetailed (coinsOf50 pc kf) (available kf) (failure kf)).1 with
  | ok sec =>
    refine ⟨_, Or.inl ⟨?_, (hsucc sec hd).1⟩⟩
    have hts : tapeSecret wrap32 available failure pc k =
        wrappedSecrets wrap32 (sourceState sec.nonce) sec.root sec.saltSeed := by
      simp [tapeSecret, hk, kf, hd]
    rw [hts]
    simpa [hd, encodeEntropy, providerEntropyResult] using hstep
  | error err =>
    cases err with
    | none =>
      have hg : getSecrets (coinsOf50 pc kf) (available kf) = .error false := by
        rw [← getSecretsDetailed_result (coinsOf50 pc kf) (available kf) (failure kf), hd]; rfl
      refine ⟨_, Or.inr ⟨by simpa [hd, encodeEntropy, providerEntropyResult] using hstep, fun H store => ?_⟩⟩
      obtain ⟨hr0, hs0, ho0⟩ := attemptCode21_entropy_error s pc H store kf available false (havail kf) hg
      exact ⟨hr0, hs0, .entropyZero, by simpa using ho0, hfatalZero⟩
    | some e =>
      have hg : getSecrets (coinsOf50 pc kf) (available kf) = .error true := by
        rw [← getSecretsDetailed_result (coinsOf50 pc kf) (available kf) (failure kf), hd]; rfl
      refine ⟨_, Or.inr ⟨by simpa [hd, encodeEntropy, providerEntropyResult] using hstep, fun H store => ?_⟩⟩
      obtain ⟨hr0, hs0, ho0⟩ := attemptCode21_entropy_error s pc H store kf available true (havail kf) hg
      exact ⟨hr0, hs0, .entropyOS, by simpa using ho0, hfatalOS⟩

#print axioms call_sampler_refines
#print axioms publication_provider_attempt_refines
#print axioms attemptCode21_entropy_error
#print axioms publication_provider_step_interface

end PTOP.R2L.Asm
end
