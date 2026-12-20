import OpeningAudit
import LineScan

/-!
Independent referee probes for V2 verifier refinement passes 2 and 3
(`docs/v2-128/refine/*.lean`, `histories.py`, `check_histories.py`, `library.py`).

Part (a) — Syntax-directed hash history (`Plan`, `Dialogue`, `callsOf`, `onlineUser`, `freshAnswers`):
  1. `erasure_drops_discarded_trailing_call_probe`: constructs a `Plan` whose `.erase` equals the
     emitted `TranscriptF5.queries_loop0.body` under `SHA H` (identical to
     `Observed.TranscriptF5_queries_loop0_body.erase`), yet omits the discarded `suffix d 1` call,
     causing `callsOf` to be `[suffix d 2]` and `scanBlocks` to return `none`. Proves that
     `.erase` equality inside Lean cannot certify completeness of the recorded call list.
  2. `erasure_reorders_calls_probe`: constructs two `Plan`s with identical `.erase` under `SHA H`
     whose `callsOf` lists are `[k1, k2]` and `[k2, k1]` (`k1 ≠ k2`). Proves that `.erase` equality
     inside Lean cannot certify call order.
  3. `stateless_trailing_vs_observed_probe`: reruns Pass 1's stateless `trailing_block` probe
     alongside Pass 3's `Observed.TranscriptF5_queries_loop0_body` + `recorded_calls`, confirming
     that `Boundary.trailing_block` still succeeds on a trace missing `suffix d 1`, while the
     syntax-directed `Observed` plan records `[suffix d 1, suffix d 2]` in chronological order and
     drives `scanBlocks` to `some (value (H (suffix d 2)))`.
  4. `fresh_answers_fixed_H_and_repeat_probe`: witnesses non-vacuity of `Consistent H`,
     `freshAnswers H`, `recorded_calls`, and `fresh_replay` on a repeated-key plan (confirming the
     second tape word is ignored on a cache hit, whereas a fresh key must equal `value (H k)` and
     fails `freshAnswers` for any other digest).

Part (b) — Five instantiated external template declarations (`library.py`, `LibraryLaws`, `LibraryUse`):
  5. `library_instantiations_probe`: exercises all five instantiated definitions in `FunsExternal.lean`
     (`Slice.Insts.CoreCmpPartialEqArray.{eq, ne}` including equal, differing, and mismatched-length
     slices; `Option` `PartialEq.eq` on all four `(none/some)` combinations; `Option` `Try::branch`
     and `FromResidual::from_residual`), plus `option_laws`, `root_law`, and `decode_pair`.

Part (c) — Vacuity and malformed-input probes for Passes 2 and 3 hypothesis bundles:
  6. `merkle_prepared_and_duplicate_probe`: jointly witnesses non-vacuity of `Prepared false`,
     `Prepared true`, `single_verdict_library`, `pair_verdict_library`, `order_test` (sorted vs
     unsorted/duplicate rejection), `pad_one` (zero vs non-zero trailing padding rejection), and
     `DuplicateLeaves.{single_duplicate, pair_duplicate}` (mismatch rejection).
  7. `merged_openings_hypothesis_nonvacuity_probe`: witnesses concrete `b`, `p`, `lines` satisfying
     `merged_openings`'s length and query-alignment hypotheses and exercises `merged_openings`.
  8. `tagged_rows_and_wide_guard_probe`: witnesses non-vacuity of `validRecord`, `parse_tagged`
     (valid and malformed headers), `wide_invalid` (short 539-byte slice and 540-byte slice with
     non-canonical word `= p`), and `read_row_success` / `read_row_step` on tagged row `0#u8`.
  9. `canonical_scan_and_verifier_format_probe`: witnesses non-vacuity of `wireChecks` / `format` /
     `scanned` on a concrete 65,372-byte valid-header zero-payload proof (`parse_shape_f5` and
     `canonical_scan_f5` both succeed), and verifies `VerifierFormat.reject_format` (`Err .Parse`,
     zero hash calls) on five malformed proof shapes.
 10. `decode_f_slice_reservation_and_last_record_probe`: proves `decode_length_error` rejects
     wrong-length input (`2399` bytes for `n = 120`) without any allocation hypothesis; proves
     `decode_alloc_error` returns `Err .Allocation` on valid canonical `2400` bytes whenever
     `reserveF 120#usize` returns `Err e`; proves `decode_iff` / `decode_reserved` accepts valid
     canonical `2400` bytes and rejects non-canonical `2400` bytes (`limb = p`) given reservation
     success; and instantiates `LastRecord.last_record` non-vacuously on a concrete row 27.
 11. `prepared_arithmetic_horner_and_queries_probe`: witnesses non-vacuity of `PrepBuild.built`,
     `prepared_mul`, `prepared_mul_add`, `DecicScalars.{add_f, sub_f, scale_base_g}`,
     `PrepHorner.horner_wide` (`j = 27`), `Queries.queries`, `LineScan.query_lines` (at `Line₁`),
     and `LibraryUse.simultaneous_library`.
-/

namespace V2.Referee.Refine23
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Refine
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
open AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
noncomputable section

private def zeroBlock : Block := Array.repeat 32#usize 0#u8

private def mkSlice (l : List U8) (h : l.length ≤ Usize.max) : Slice U8 := Slice.from l h

private theorem mkSlice_val (l : List U8) (h : l.length ≤ Usize.max) :
    (mkSlice l h).val = l := Slice.from_val l h

private theorem usize_max_ge_65372 : 65372 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

private theorem usize_size_gt_1024 : 1024 < 2 ^ UScalarTy.Usize.numBits := by
  have h := UScalar.hSize 1024#usize
  rw [UScalar.size_def, UScalar.ofNatCore_val_eq] at h
  exact h

private theorem not_word_lt_p_of_p_bytes (xs : Bytes) :
    ¬ Payload.word ([255, 255, 255, 127] ++ xs) 0 < p := by
  simp only [Payload.word, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, p]
  decide

private def suffix33 (d : Block) (tag : U8) : Array U8 33#usize :=
  Array.from (d.val ++ [tag]) (by simp [d.property])

private def suffix33Parts (d : Block) (tag : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 1#usize [Array.to_slice (suffix33 d tag)])

private theorem keyBytes_suffix33 (d : Block) (tag : U8) :
    keyBytes (suffix33Parts d tag) = suffix d (byte tag) := by
  simp [suffix33Parts, key_one, suffix33, suffix, octets_value, bytes, Array.val_to_slice]

private theorem suffix_1_ne_2 (d : Block) : suffix d 1 ≠ suffix d 2 := by
  intro heq
  have h := List.append_cancel_left heq
  simp at h

private theorem scan_miss_single (d a : V2.Sound.RO.Digest) :
    scanBlocks [(octets d ++ [2], a)] 1 d = none := by
  have hne : octets d ++ [1] ≠ octets d ++ [2] := by
    intro heq
    have h := List.append_cancel_left heq
    simp at h
  have hbeq : (octets d ++ [1] == octets d ++ [2]) = false := beq_eq_false_iff_ne.mpr hne
  rw [scanBlocks, presentHash]
  change (do guard ((List.lookup (octets d ++ [1]) [(octets d ++ [2], a)]).isSome = true)
             let next ← advance [(octets d ++ [2], a)] d [2]
             scanBlocks [(octets d ++ [2], a)] 0 next) = none
  rw [List.lookup, hbeq]
  rfl

private theorem probe_recorded_pair {α : Type} (p : Plan α) (H : Bytes → Block) (h : SHA H)
    (live : p.erase ≠ .div) (base : Trace) (known : Consistent H base) (x y : Bytes)
    (keys : callsOf p H = [x, y]) :
    byteRun (onlineUser p base.length) 2 base (answersFor H [x, y]) =
      event H y :: event H x :: base := by
  have e := recorded_calls p H h live base known
  rw [keys] at e
  exact e

private theorem probe_scan_pair (d a b : V2.Sound.RO.Digest) (t : Trace) :
    scanBlocks ((octets d ++ [2], b) :: (octets d ++ [1], a) :: t) 1 d = some b := by
  rw [scanBlocks, presentHash]
  simp [List.lookup, advance, scanBlocks]

/-! ### Part (a): Hash history, erasure non-uniqueness, and trailing-block rerun -/

private def dropTrailingPlan (a : Keys) (d : Block) :
    Plan (ControlFlow (Keys × Usize × Usize × Array U8 33#usize × Block × Block × Usize)
      (Keys × Usize × Block)) :=
  do
    let next ← Plan.hash (suffix33Parts d 2#u8)
    pure (ControlFlow.done (a, 21#usize, next))

/-- Under `SHA H`, `dropTrailingPlan` has the EXACT same `.erase` as the emitted
`TranscriptF5.queries_loop0.body`, yet its `callsOf` drops the discarded `suffix d 1` call
and causes `scanBlocks` to return `none`. -/
theorem erasure_drops_discarded_trailing_call_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) :
    let fake := dropTrailingPlan a d
    let obs := Observed.TranscriptF5_queries_loop0_body s a 21#usize draws buf old d iter
    fake.erase = TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d iter ∧
    fake.erase = obs.erase ∧
    callsOf fake H = [suffix d 2] ∧
    callsOf fake H ≠ [suffix d 1, suffix d 2] ∧
    scanBlocks (history H (callsOf fake H)) 1 (value d) = none := by
  intro fake obs
  have h_er_fake : fake.erase = Result.ok (ControlFlow.done (a, 21#usize, H (suffix d 2))) := by
    simp only [fake, dropTrailingPlan, erase_seq, erase_pure]
    change Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv (suffix33Parts d 2#u8)
                               solana_hash.Hash.to_bytes v) _ = _
    rw [h (suffix33Parts d 2#u8), keyBytes_suffix33, bind_ok]
    rfl
  have h_emitted : TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d iter =
      Result.ok (ControlFlow.done (a, 21#usize, H (suffix d 2))) :=
    trailing_block H h s a draws iter buf old d hi
  have h_calls : callsOf fake H = [suffix d 2] := by
    apply identify_calls fake H [suffix d 2]
      (Result.ok (ControlFlow.done (a, 21#usize, H (suffix d 2)))) 0
    intro m _
    change (Dialogue.seq
      (fun next => Dialogue.stop (Result.ok (ControlFlow.done (a, 21#usize, next))))
      (Dialogue.ask (keyBytes (suffix33Parts d 2#u8)) (fun x => .stop (.ok x)))).read H = _
    simp only [Dialogue.seq, Result.match.ok, Dialogue.read, keyBytes_suffix33, Option.map_some]
    rfl
  have h_scan : scanBlocks (history H [suffix d 2]) 1 (value d) = none := by
    simpa [history, event, suffix] using scan_miss_single (value d) (value (H (suffix d 2)))
  refine ⟨h_er_fake.trans h_emitted.symm,
    h_er_fake.trans (h_emitted.symm.trans (Observed.back_TranscriptF5_queries_loop0_body ..).symm),
    h_calls, ?_, h_calls ▸ h_scan⟩
  rw [h_calls]
  intro heq
  have hlen := congrArg List.length heq
  simp at hlen

/-- Two `Plan`s with identical `.erase` under `SHA H` that invoke two distinct hash keys in
opposite orders, proving `.erase` equality does not constrain call ordering. -/
theorem erasure_reorders_calls_probe (H : Bytes → Block) (h : SHA H) (d : Block) :
    let p1 := suffix33Parts d 1#u8
    let p2 := suffix33Parts d 2#u8
    let orderAB : Plan (Block × Block) := do
      let x ← Plan.hash p1
      let y ← Plan.hash p2
      pure (x, y)
    let orderBA : Plan (Block × Block) := do
      let y ← Plan.hash p2
      let x ← Plan.hash p1
      pure (x, y)
    orderAB.erase = orderBA.erase ∧
    callsOf orderAB H = [suffix d 1, suffix d 2] ∧
    callsOf orderBA H = [suffix d 2, suffix d 1] ∧
    callsOf orderAB H ≠ callsOf orderBA H := by
  intro p1 p2 orderAB orderBA
  have h_er_AB : orderAB.erase = Result.ok (H (suffix d 1), H (suffix d 2)) := by
    simp only [orderAB, erase_seq, erase_pure]
    change Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv p1; solana_hash.Hash.to_bytes v)
      (fun x => Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv p2; solana_hash.Hash.to_bytes v)
        (fun y => Result.ok (x, y))) = _
    rw [h p1, keyBytes_suffix33, bind_ok, h p2, keyBytes_suffix33, bind_ok]; rfl
  have h_er_BA : orderBA.erase = Result.ok (H (suffix d 1), H (suffix d 2)) := by
    simp only [orderBA, erase_seq, erase_pure]
    change Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv p2; solana_hash.Hash.to_bytes v)
      (fun y => Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv p1; solana_hash.Hash.to_bytes v)
        (fun x => Result.ok (x, y))) = _
    rw [h p2, keyBytes_suffix33, bind_ok, h p1, keyBytes_suffix33, bind_ok]; rfl
  have h_cAB : callsOf orderAB H = [suffix d 1, suffix d 2] := by
    apply identify_calls orderAB H [suffix d 1, suffix d 2]
      (Result.ok (H (suffix d 1), H (suffix d 2))) 0
    intro m _
    change (Dialogue.seq (fun x => Dialogue.seq (fun y => Dialogue.stop (.ok (x, y)))
      (Dialogue.ask (keyBytes p2) (fun y => .stop (.ok y))))
      (Dialogue.ask (keyBytes p1) (fun x => .stop (.ok x)))).read H = _
    simp only [Dialogue.seq, Result.match.ok, Dialogue.read, p1, p2, keyBytes_suffix33,
      Option.map_some]
    rfl
  have h_cBA : callsOf orderBA H = [suffix d 2, suffix d 1] := by
    apply identify_calls orderBA H [suffix d 2, suffix d 1]
      (Result.ok (H (suffix d 1), H (suffix d 2))) 0
    intro m _
    change (Dialogue.seq (fun y => Dialogue.seq (fun x => Dialogue.stop (.ok (x, y)))
      (Dialogue.ask (keyBytes p1) (fun x => .stop (.ok x))))
      (Dialogue.ask (keyBytes p2) (fun y => .stop (.ok y)))).read H = _
    simp only [Dialogue.seq, Result.match.ok, Dialogue.read, p1, p2, keyBytes_suffix33,
      Option.map_some]
    rfl
  refine ⟨h_er_AB.trans h_er_BA.symm, h_cAB, h_cBA, ?_⟩
  rw [h_cAB, h_cBA]
  intro heq
  exact suffix_1_ne_2 d (List.cons.inj heq).1

private theorem obs_trailing_calls (H : Bytes → Block) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) :
    callsOf (Observed.TranscriptF5_queries_loop0_body s a 21#usize draws buf old d iter) H =
      [suffix d 1, suffix d 2] := by
  obtain ⟨slot, back, ea, ca, ra⟩ := prefix_copy buf (by simp) d
  let x := back (Array.to_slice d)
  obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z, ez, rz⟩ := set_byte y 32#usize 2#u8 (by simp)
  have ht : (buf.val.drop 32).length = 1 := by simp
  obtain ⟨k, hk⟩ : ∃ k, buf.val.drop 32 = [k] := by
    match hdrop : buf.val.drop 32 with
    | [] => simp [hdrop] at ht
    | [b] => exact ⟨b, rfl⟩
    | _ :: _ :: _ => simp [hdrop] at ht
  have hx : x.val = d.val ++ [k] := by unfold x; rw [ra, hk]
  have hy : bytes y.val = suffix d 1 := by rw [ry, hx]; exact advance_bytes d k 1#u8
  have hz : bytes z.val = suffix d 2 := by rw [rz, ry, List.set_set, hx]; exact advance_bytes d k 2#u8
  unfold x at *
  apply identify_calls _ _ _ (.ok (.done (a, 21#usize, H (suffix d 2)))) 0
  intro m _
  simp only [Observed.TranscriptF5_queries_loop0_body, show iter < 8#usize from hi, ↓reduceIte,
    ea, ca, ey, ez, Aeneas.Std.lift, local_ok, ask_view, local_pure, Dialogue.read, key_one,
    Array.val_to_slice, hy, hz, already_full, Option.map_some]

/-- Reruns Pass 1's stateless `trailing_block` probe side-by-side with Pass 3's
`Observed.TranscriptF5_queries_loop0_body` replay, showing that `Boundary.trailing_block` still
accepts a trace missing `suffix d 1` whereas the syntax-directed `Observed` plan records
`[suffix d 1, suffix d 2]` and satisfies `scanBlocks`. -/
theorem stateless_trailing_vs_observed_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) (base : Trace) (known : Consistent H base) :
    let obs := Observed.TranscriptF5_queries_loop0_body s a 21#usize draws buf old d iter
    let log := byteRun (onlineUser obs base.length) 2 base (answersFor H [suffix d 1, suffix d 2])
    TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d iter =
      Result.ok (.done (a, 21#usize, H (suffix d 2))) ∧
    scanBlocks ([suffix d 2].map (event H)) 1 (value d) = none ∧
    callsOf obs H = [suffix d 1, suffix d 2] ∧
    log = event H (suffix d 2) :: event H (suffix d 1) :: base ∧
    scanBlocks log 1 (value d) = some (value (H (suffix d 2))) := by
  intro obs log
  have hcalls := obs_trailing_calls H s a draws iter buf old d hi
  have hlive : obs.erase ≠ .div := by
    unfold obs
    rw [Observed.back_TranscriptF5_queries_loop0_body, trailing_block H h _ _ _ _ _ _ _ hi]
    exact ok_not_div
  have hrec : log = event H (suffix d 2) :: event H (suffix d 1) :: base :=
    probe_recorded_pair obs H h hlive base known _ _ hcalls
  have hscan_ok : scanBlocks log 1 (value d) = some (value (H (suffix d 2))) := by
    rw [hrec]
    exact probe_scan_pair _ _ _ _
  have hscan_miss : scanBlocks ([suffix d 2].map (event H)) 1 (value d) = none := by
    simpa [event, suffix] using scan_miss_single (value d) (value (H (suffix d 2)))
  exact ⟨trailing_block H h s a draws iter buf old d hi, hscan_miss, hcalls, hrec, hscan_ok⟩

private theorem probe_fresh_repeat {α : Type} (p : Plan α) (H : Bytes → Block) (h : SHA H)
    (live : p.erase ≠ .div) (k : Bytes) (calls : callsOf p H = [k, k])
    (arbitraryWord : Digest) :
    let w : Words 2 := fun i => if i.val = 0 then value (H k) else arbitraryWord
    freshAnswers H [] [k, k] w ∧
    byteRun (onlineUser p 0) 2 [] w = history H [k, k] := by
  intro w
  have hf : freshAnswers H [] [k, k] w := by
    refine ⟨fun _ => rfl, ?_, trivial⟩
    intro hmiss
    simp [event, List.lookup] at hmiss
  have hcons : Consistent H (history H [] ++ []) := by
    intro a v e; simp [history] at e
  have hr := fresh_replay p H h live [] [] [k, k] [] (by simpa using calls) hcons w hf
  exact ⟨hf, by simpa [history] using hr⟩

/-- Non-vacuity of `Consistent H`, `freshAnswers H`, and `fresh_replay` on a repeated-key plan:
the second word of `w` is ignored on a cache hit, while any tape that disagrees with fixed `H`
on a fresh query violates `freshAnswers H`. -/
theorem fresh_answers_fixed_H_and_repeat_probe
    (H : Bytes → Block) (h : SHA H) (d : Block) (arbitraryWord : Digest)
    (badWord : Digest) (hne : badWord ≠ value (H (suffix d 1))) :
    let p : Plan (Block × Block) := do
      let x ← Plan.hash (suffix33Parts d 1#u8)
      let y ← Plan.hash (suffix33Parts d 1#u8)
      pure (x, y)
    let w : Words 2 := fun i => if i.val = 0 then value (H (suffix d 1)) else arbitraryWord
    Consistent H [] ∧
    freshAnswers H [] [suffix d 1, suffix d 1] w ∧
    byteRun (onlineUser p 0) 2 [] w = history H [suffix d 1, suffix d 1] ∧
    ¬ freshAnswers H [] [suffix d 1] (fun _ => badWord) := by
  intro p w
  have hcons : Consistent H [] := fun _ _ e => by simp at e
  have hcalls : callsOf p H = [suffix d 1, suffix d 1] := by
    apply identify_calls p H [suffix d 1, suffix d 1]
      (Result.ok (H (suffix d 1), H (suffix d 1))) 0
    intro m _
    change (Dialogue.seq (fun x => Dialogue.seq (fun y => Dialogue.stop (.ok (x, y)))
      (Dialogue.ask (keyBytes (suffix33Parts d 1#u8)) (fun y => .stop (.ok y))))
      (Dialogue.ask (keyBytes (suffix33Parts d 1#u8)) (fun x => .stop (.ok x)))).read H = _
    simp only [Dialogue.seq, Result.match.ok, Dialogue.read, keyBytes_suffix33, Option.map_some]
    rfl
  have hlive : p.erase ≠ .div := by
    have her : p.erase = Result.ok (H (suffix d 1), H (suffix d 1)) := by
      simp only [p, erase_seq, erase_pure]
      change Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv (suffix33Parts d 1#u8); solana_hash.Hash.to_bytes v)
        (fun x => Aeneas.Std.bind (do let v ← solana_sha256_hasher.hashv (suffix33Parts d 1#u8); solana_hash.Hash.to_bytes v)
          (fun y => Result.ok (x, y))) = _
      rw [h (suffix33Parts d 1#u8), keyBytes_suffix33, bind_ok, bind_ok]; rfl
    rw [her]; exact ok_not_div
  obtain ⟨hfresh, hrun⟩ := probe_fresh_repeat p H h hlive (suffix d 1) hcalls arbitraryWord
  have hbad : ¬ freshAnswers H [] [suffix d 1] (fun _ => badWord) := fun hf => hne (hf.1 rfl)
  exact ⟨hcons, hfresh, hrun, hbad⟩

/-! ### Part (b): Five instantiated external template declarations -/

/-- Direct concrete checks of all five instantiated declarations in `FunsExternal.lean`,
covering equal, differing, and mismatched-length slice-array comparisons, all four
`Option U64` equality cases, `Option` `Try::branch`, `FromResidual::from_residual`,
and `LibraryLaws.decode_pair`. -/
theorem library_instantiations_probe :
    let a32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
    let b32 : Array U8 32#usize := Aeneas.Std.Array.set a32 0#usize 1#u8
    let s31 : Slice U8 := Array.to_slice (Array.repeat 31#usize 0#u8)
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 (Array.to_slice a32) a32 = Result.ok true ∧
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 (Array.to_slice a32) a32 = Result.ok false ∧
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 (Array.to_slice b32) a32 = Result.ok false ∧
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 (Array.to_slice b32) a32 = Result.ok true ∧
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s31 a32 = Result.ok false ∧
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s31 a32 = Result.ok true ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 none none = Result.ok true ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 (some 7#u64) (some 7#u64) = Result.ok true ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 (some 7#u64) (some 8#u64) = Result.ok false ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 (some 7#u64) none = Result.ok false ∧
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some 7#u64) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue 7#u64) ∧
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option U64) =
      Result.ok (core.ops.control_flow.ControlFlow.Break none) ∧
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U64 none =
      Result.ok none ∧
    Decic.from_le_bytes (Array.to_slice (Array.repeat 39#usize 0#u8)) = Result.ok none := by
  intro a32 b32 s31
  have hne_ba : bytes (Array.to_slice b32).val ≠ bytes a32.val := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp [b32, a32, bytes, Array.val_to_slice, Aeneas.Std.Array.set_val_eq] at h0
    exact absurd h0 (by decide)
  have hne_s31 : bytes s31.val ≠ bytes a32.val := by
    intro h
    have hl := congrArg List.length h
    simp [s31, a32, bytes, Array.val_to_slice] at hl
  obtain ⟨r39, er39, mr39, _⟩ := decode_pair (Array.to_slice (Array.repeat 39#usize 0#u8))
  have hr39_none : r39 = none := by
    have hnv : ¬ validPair (bytes (Array.to_slice (Array.repeat 39#usize 0#u8)).val) := by
      intro hv; have hl := hv.1; simp [bytes, Array.val_to_slice] at hl
    rw [ite_eq_right hnv] at mr39
    cases r39 with | none => rfl | some _ => simp at mr39
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    branch_some 7#u64, branch_none U64, no_residual U64 none, hr39_none ▸ er39⟩
  · rw [slice_eq]; simp [Array.val_to_slice]
  · rw [slice_ne]; simp [Array.val_to_slice]
  · rw [slice_eq, decide_eq_false hne_ba]
  · rw [slice_ne, decide_eq_true hne_ba]
  · rw [slice_eq, decide_eq_false hne_s31]
  · rw [slice_ne, decide_eq_true hne_s31]
  · rw [optional_index]; simp
  · rw [optional_index]; simp
  · rw [optional_index]; simp [show (some 7#u64 : Option U64) ≠ some 8#u64 by decide]
  · rw [optional_index]; simp

/-! ### Part (c): Merkle openings, tagged rows, canonical scan, decoder reservation, arithmetic -/

private def slice672 : Slice U8 :=
  mkSlice (List.replicate 672 0#u8) (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

/-- Non-vacuity of `Prepared false`, `Prepared true`, `single_verdict_library`,
`pair_verdict_library`, `order_test` (accepting sorted keys and rejecting duplicate keys),
`pad_one` (accepting zeros and rejecting a non-zero byte), and `single_duplicate`/`pair_duplicate`
(rejecting mismatching duplicates). -/
theorem merkle_prepared_and_duplicate_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b32440 : Slice U8) (hb : 32440 ≤ b32440.val.length)
    (dBad : Block) (hne1 : value dBad ≠ value (H (openingsAt (bytes b32440.val) 0).1))
    (hne3 : value dBad ≠ value (H (openingsAt (bytes b32440.val) 0).2.2)) :
    (∃ (r : Block) (ix : Keys) (src : Bank) (nodes : Slots) (xs : List Cell),
      Prepared false ix src 1#usize nodes xs ∧
      ∃ ks result j u, verify_parents_prefixed_f5 sha s r ix src.1 1#usize nodes.1 =
        Result.ok (result, j, u) ∧ Report H false nodes xs r r ks result) ∧
    (∃ (r q : Block) (ix : Keys) (src : Bank) (nodes : Slots) (xs : List Cell),
      Prepared true ix src 1#usize nodes xs ∧
      ∃ ks result j u v, verify_parents_pair_prefixed_f5 sha s r q ix src.1 src.2 1#usize nodes.1 nodes.2 =
        Result.ok (result, j, u, v) ∧ Report H true nodes xs r q ks result) ∧
    strict_order (Aeneas.Std.Array.set (Array.repeat 21#usize 0#u32) 1#usize 1#u32) 2#usize = Result.ok (.Ok ()) ∧
    strict_order (Array.repeat 21#usize 0#u32) 2#usize = Result.ok (.Err .Parse) ∧
    padding_check_loop (Array.to_slice (Array.repeat 8#usize 0#u8)) = Result.ok (.Ok ()) ∧
    padding_check_loop (Array.to_slice (Aeneas.Std.Array.set (Array.repeat 8#usize 0#u8) 7#usize 1#u8)) =
      Result.ok (.Err .Parse) ∧
    (∃ ix a c it next,
      merged_tree_f5_loop.body sha b32440 zeroBlock 2#usize s it ix a zeroBlock 1#usize =
        Result.ok (.done (.Err .Merkle)) ∧
      merged_tree_pair_f5_loop.body sha b32440 zeroBlock zeroBlock s it ix a c zeroBlock 1#usize =
        Result.ok (.done (.Err .Merkle)) ∧
      next = keyIter (Array.repeat 21#usize 0#u64) 1) := by
  obtain ⟨pn, _, htag⟩ := new_node
  let node0 := replaceD pn zeroBlock
  have hpref0 : Prefixed node0 (value zeroBlock) := write_prefixed pn zeroBlock htag
  have htag0 : tag node0 := by
    unfold node0 tag replaceD
    rw [Array.from_val, List.take_append_of_le_length (by simp), List.take_take, min_self]
    exact htag
  let buf : Buffer := Array.repeat 21#usize node0
  let src : Bank := (buf, buf)
  let ix : Keys := Array.repeat 21#usize 0#u32
  let cell0 : Cell := ⟨0#u32, value zeroBlock, value zeroBlock⟩
  let nodes : Slots := (slice672, slice672)
  have hgetBuf : ∀ j : Usize, j.val < 21 → get21 buf j = node0 := by
    intro j hj
    rw [get21, show buf.val = List.replicate 21 node0 from Array.repeat_val _ _,
      List.getElem?_replicate, ite_eq_left hj]
    rfl
  have hgetIx0 : get21 ix 0#usize = 0#u32 := by
    rw [get21, show ix.val = List.replicate 21 0#u32 from Array.repeat_val _ _,
      List.getElem?_replicate, ite_eq_left (by decide)]
    rfl
  have hsafe : Safe nodes := by
    refine ⟨rfl, ?_⟩
    have hsl : slice672.val.length = 672 := by rw [slice672, mkSlice_val, List.length_replicate]
    have hlow := usize_size_gt_1024
    change slice672.val.length + 32 < 2 ^ UScalarTy.Usize.numBits
    rw [hsl]
    omega
  have hdiv32 : 32 ∣ nodes.1.val.length := by
    change 32 ∣ slice672.val.length
    rw [slice672, mkSlice_val, List.length_replicate]
    decide
  have hprep : ∀ d : Bool, Prepared d ix src 1#usize nodes [cell0] := by
    intro d
    refine ⟨?_, ?_, ?_, ?_, by decide, by decide, hsafe, hdiv32⟩
    · refine ⟨by decide, hgetIx0, ?_, ?_⟩
      · exact ⟨by rw [hgetBuf 0#usize (by decide)]; exact hpref0,
          fun _ => by rw [hgetBuf 0#usize (by decide)]; exact hpref0⟩
      · apply UScalar.val_eq_imp; rw [inc, next_val 0#usize 1#usize (by decide)]; rfl
    · exact List.pairwise_singleton _ _
    · intro x hx
      rw [List.mem_singleton.mp hx]
      decide
    · intro j hj
      exact ⟨by rw [hgetBuf j hj]; exact htag0, fun _ => by rw [hgetBuf j hj]; exact htag0⟩
  have hord_ok : Increasing (Aeneas.Std.Array.set (Array.repeat 21#usize 0#u32) 1#usize 1#u32) 2#usize 1#usize := by
    intro j h1 hlt
    have hj : j.val = 1 := by change 1 ≤ j.val at h1; change j.val < 2 at hlt; omega
    have hj_eq : j = 1#usize := UScalar.val_eq_imp _ _ hj
    subst j
    have hp : predIx 1#usize = 0#usize := UScalar.val_eq_imp _ _ (by rw [pred_val 1#usize (by decide)]; rfl)
    rw [hp]
    simp [get21, Aeneas.Std.Array.set_val_eq]
  have hord_bad : ¬ Increasing (Array.repeat 21#usize 0#u32) 2#usize 1#usize := by
    intro hinc
    have h1 := hinc 1#usize (by decide) (by decide)
    have hp : predIx 1#usize = 0#usize := UScalar.val_eq_imp _ _ (by rw [pred_val 1#usize (by decide)]; rfl)
    rw [hp] at h1
    simp [get21, Array.repeat_val] at h1
  have hpad_ok := pad_one (Array.to_slice (Array.repeat 8#usize 0#u8)) 1 (by simp [Array.val_to_slice])
  have hz_ok : zeroPad (Array.to_slice (Array.repeat 8#usize 0#u8)).val := by
    simp [zeroPad, Array.val_to_slice, Array.repeat_val]
  rw [paddingVerdict, ite_eq_left hz_ok] at hpad_ok
  have hpad_bad := pad_one (Array.to_slice (Aeneas.Std.Array.set (Array.repeat 8#usize 0#u8) 7#usize 1#u8)) 1
    (by simp [Array.val_to_slice, Aeneas.Std.Array.set_val_eq])
  have hz_bad : ¬ zeroPad (Array.to_slice (Aeneas.Std.Array.set (Array.repeat 8#usize 0#u8) 7#usize 1#u8)).val := by
    intro hz
    have h7 := congrArg (fun l => l[7]?) hz
    simp [Array.val_to_slice, Aeneas.Std.Array.set_val_eq, Array.repeat_val] at h7
  rw [paddingVerdict, ite_eq_right hz_bad] at hpad_bad
  let rkeys : RowKeys := Array.repeat 21#usize 0#u64
  have hnext : core.slice.iter.IteratorSliceIter.next (keyIter rkeys 0) =
      Result.ok (some 0#u64, keyIter rkeys 1) := by
    simpa [rkeys, at21, Array.repeat_val] using key_next rkeys ⟨0, by decide⟩
  let nodeBad := replaceD pn dBad
  have hprefBad : Prefixed nodeBad (value dBad) := write_prefixed pn dBad htag
  let bufBad : Buffer := Array.repeat 21#usize nodeBad
  have hpred1 : predIx 1#usize = 0#usize :=
    UScalar.val_eq_imp _ _ (by rw [pred_val 1#usize (by decide)]; rfl)
  have hpaBad : Prefixed (get21 bufBad (predIx 1#usize)) (value dBad) := by
    rw [hpred1]
    have h0 : get21 bufBad 0#usize = nodeBad := by
      rw [get21, show bufBad.val = List.replicate 21 nodeBad from Array.repeat_val _ _,
        List.getElem?_replicate, ite_eq_left (by decide)]; rfl
    rw [h0]; exact hprefBad
  have hsame0 : get21 ix (predIx 1#usize) = rowIndex 0#u64 := by
    rw [hpred1, hgetIx0]; decide
  have hrow0 : (rowNumber 0#u64).val = (0 : Fin 21).val := by
    simp [rowNumber, UScalar.cast_val_mod_pow_of_inBounds_eq]
  have hdupS := single_duplicate H h b32440 hb zeroBlock zeroBlock s
    (keyIter rkeys 0) (keyIter rkeys 1) 0#u64 hnext 0 hrow0 ix bufBad 1#usize
    (by decide) (by decide) hsame0 (value dBad) hpaBad
  dsimp only at hdupS
  rw [ite_eq_right hne3] at hdupS
  have hdupP := pair_duplicate H h b32440 hb zeroBlock zeroBlock zeroBlock s
    (keyIter rkeys 0) (keyIter rkeys 1) 0#u64 hnext 0 hrow0 ix bufBad bufBad 1#usize
    (by decide) (by decide) hsame0 (value dBad) hpaBad (value dBad) hpaBad
  dsimp only at hdupP
  rw [ite_eq_right (fun hc => hne1 hc.1)] at hdupP
  refine ⟨⟨zeroBlock, ix, src, nodes, [cell0], hprep false,
      single_verdict_library H h s zeroBlock ix src 1#usize nodes [cell0] (hprep false)⟩,
    ⟨zeroBlock, zeroBlock, ix, src, nodes, [cell0], hprep true,
      pair_verdict_library H h s zeroBlock zeroBlock ix src 1#usize nodes [cell0] (hprep true)⟩,
    ?_, ?_, hpad_ok, hpad_bad, ⟨ix, bufBad, bufBad, keyIter rkeys 0, keyIter rkeys 1, hdupS, hdupP, rfl⟩⟩
  · rw [order_test _ 2#usize (by decide), paddingVerdict, ite_eq_left hord_ok]
  · rw [order_test _ 2#usize (by decide), paddingVerdict, ite_eq_right hord_bad]

private def zeroProof65372 : Slice U8 :=
  mkSlice (List.replicate 65372 0#u8) (by rw [List.length_replicate]; exact usize_max_ge_65372)

/-- Non-vacuity of `merged_openings`'s length and query-alignment hypotheses on a concrete
65,372-byte buffer, concrete `PreparedF5W24`, and `lines : Fin 21 → Line₁`. -/
theorem merged_openings_hypothesis_nonvacuity_probe (s : SolanaDigest)
    (H : Bytes → Block) (h : SHA H) :
    let lines : Fin 21 → Line₁ := fun j => (⟨j.val, by have := j.isLt; omega⟩, ⟨0, by decide⟩)
    ∃ (p : PreparedF5W24),
      64472 ≤ zeroProof65372.val.length ∧
      (∀ j : Fin 21, (at21 p.queries j).val = (line (lines j)).val) ∧
      (merged_merkle_f5 sha zeroProof65372 p zeroBlock s = Result.ok (.Ok ()) →
        ∃ (_perm : Rows) (slots folded : Slots) (xs ys : List Cell) (ks ts : List Bytes),
          Report H true slots xs (rootAt p 0) (rootAt p 1) ks (.Ok ()) ∧
          Report H false folded ys zeroBlock zeroBlock ts (.Ok ())) := by
  intro lines
  let q : Keys := Array.from (List.ofFn (fun j : Fin 21 => UScalar.ofNatCore (ty := .U32) (4 * j.val) (by
      have := j.isLt; change 4 * j.val < 2^32; omega))) (by simp)
  let zeroPt : QuinticCirclePoint := { x := Quintic.ZERO, y := Quintic.ZERO }
  let p : PreparedF5W24 := {
    roots := Array.repeat 2#usize zeroBlock
    kappa := Quintic.ZERO
    alpha := Array.repeat 2#usize Decic.ZERO
    rho := Quintic.ZERO
    queries := q
    point_alpha := Array.repeat 10#usize Quintic.ZERO
    z := Array.repeat 3#usize zeroPt
    claim := Decic.ZERO
    state := zeroBlock
  }
  have hlen : 64472 ≤ zeroProof65372.val.length := by
    rw [zeroProof65372, mkSlice_val, List.length_replicate]; omega
  have hq : ∀ j : Fin 21, (at21 p.queries j).val = (line (lines j)).val := by
    intro j
    have hlt : j.val < (List.ofFn (fun j : Fin 21 => UScalar.ofNatCore (ty := .U32) (4 * j.val) (by
        have := j.isLt; change 4 * j.val < 2^32; omega))).length := by simp
    simp only [p, q, at21, Array.from_val, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_ofFn, UScalar.ofNatCore_val_eq, line, lines, finProdFinEquiv]
    simp [Nat.mul_comm]
  refine ⟨p, hlen, hq, fun hrun => ?_⟩
  obtain ⟨perm, slots, folded, xs, ys, ks, ts, hpair, hsingle, _⟩ :=
    merged_openings H h s zeroProof65372 hlen p zeroBlock lines hq hrun
  exact ⟨perm, slots, folded, xs, ys, ks, ts, hpair, hsingle⟩

private def shortWide539 : Slice U8 :=
  mkSlice (List.replicate 539 0#u8) (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

private def badWide540 : Slice U8 :=
  mkSlice ([255#u8, 255#u8, 255#u8, 127#u8] ++ List.replicate 536 0#u8)
    (by rw [List.length_append, List.length_replicate]; have := usize_max_ge_65372; simp; omega)

private def body8024 : Slice U8 :=
  mkSlice (List.replicate 8024 0#u8) (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

private theorem read_row0_terminates (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (state : Block) (v data : Slice U8) (hvlen : v.val.length = 5)
    (hget : fetchRow body8024 32#usize (rowEnd 0#u8 32#usize) = Result.ok (some v))
    (hparse_v : parse_record_f5 0#u8 v = Result.ok (.Ok data)) :
    (Observed.read_row 0#u8 body8024 32#usize s state Quintic.ZERO).erase ≠ .div := by
  let d := H (taggedKey 0#u8 state v)
  obtain ⟨a0, back0, ea0, ca0, ra0⟩ := prefix_copy (Array.repeat 39#usize 0#u8) (by simp) state
  let x0 := back0 (Array.to_slice state)
  obtain ⟨y0, ey0, ry0⟩ := set_byte x0 32#usize 0#u8 (by simp)
  obtain ⟨_, set0, es0, rs0⟩ := header_slot y0
  let z0 := set0 (U8.wrapping_add 160#u8 0#u8)
  obtain ⟨b0, bb0, res0, tr0, out0, un0, eb0, et0, eu0, rb0⟩ := borrow_digest (Array.repeat 33#usize 0#u8)
  obtain ⟨c0, bc0, ec0, cc0, rc0⟩ := tag_copy z0 v hvlen
  have hz0 : bytes (z0.val.take 34) = octets (value state) ++ [0, (160 + (0#u8).val).toUInt8] := by
    have hd : state.val.length = 32 := state.property
    unfold z0
    rw [rs0, ry0, show x0.val = state.val ++ List.replicate 7 0#u8 by
      unfold x0; rw [ra0, Array.repeat_val, List.drop_replicate]; rfl,
      UScalar.ofNatCore_val_eq, List.set_append_right _ _ hd.le,
      List.set_append_right _ _ (by omega), List.take_append,
      List.take_of_length_le (by omega), hd, octets_value]
    have e : byte 0#u8 = 0 := rfl
    simp [bytes, row_byte, e]
  have hfirst0 : bytes (bc0 v).val = taggedKey 0#u8 state v := by
    have hmap : bytes (bc0 v).val = bytes (z0.val.take 34) ++ bytes v.val := by
      rw [rc0, bytes, List.map_append]; rfl
    rw [hmap, hz0, taggedKey, rowFrame, List.append_assoc]
  obtain ⟨y1, z1, ey1, ez1, hy1, hz1⟩ := write_suffixes (bb0 (tr0 (un0 d))) d
    (by rw [rb0, Array.repeat_val, List.drop_replicate]; rfl)
  obtain ⟨t0, rt0, _, _⟩ := ordinary_reduce (H (suffix d 1))
  have hget' : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) body8024
      { start := 32#usize, «end» := (Usize.wrapping_add 32#usize 5#usize).wrapping_add 0#usize } =
      Result.ok (some v) := by
    simpa [fetchRow, rowEnd, tagged] using hget
  have her : (Observed.read_row 0#u8 body8024 32#usize s state Quintic.ZERO).erase =
      Result.ok (.Ok (rowEnd 0#u8 32#usize, H (suffix d 2), t0, Quintic.ZERO)) := by
    unfold Observed.read_row
    unfold x0 at ey0
    unfold z0 at ec0
    have h17 : (0#u8) < 17#u8 := by decide
    have h16 : (0#u8) < 16#u8 := by decide
    have hform : row_shape_f5 0#u8 = Result.ok (some (0#u8, 0#usize)) := emitted_shape 0#u8 (by decide)
    have hcall (parts : Slice (Slice U8)) (out : Block) :
        SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts out =
          Result.ok (H (keyBytes parts)) := h parts
    have htag0 : (tagged 0#u8).2 = 0#usize := rfl
    simp only [h17, ↓reduceIte, hform, erase_seq, erase_local, erase_pure, erase_into,
      hget', hparse_v, bind_ok, bind_lift, core.result.Result.Insts.CoreOpsTry.branch,
      ea0, ca0, ey0, es0, eb0, et0, eu0, ec0, cc0, hcall, key_one,
      Array.val_to_slice, hfirst0, ey1, hy1, rt0, ez1, hz1, h16, d, rowEnd, htag0]
  rw [her]
  exact ok_not_div

/-- Non-vacuity of `validRecord`, `parse_tagged` (valid and malformed headers), `wide_invalid`
(short 539-byte slice and 540-byte slice with non-canonical word `= p`), and
`read_row_success` / `read_row_step` on tagged row `0#u8`. -/
theorem tagged_rows_and_wide_guard_probe
    (H : Bytes → Block) (h : SHA H) (s : SolanaDigest) (state : Block) :
    let goodRow0 : Slice U8 := Array.to_slice (Array.repeat 5#usize 0#u8)
    let badTagRow0 : Slice U8 := Array.to_slice (Array.make 5#usize [1#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    let shortRow0 : Slice U8 := Array.to_slice (Array.repeat 4#usize 0#u8)
    let fullProof : Bytes := List.replicate 8040 0
    (∃ d, parse_record_f5 0#u8 goodRow0 = Result.ok (.Ok d) ∧ d.val = []) ∧
    parse_record_f5 0#u8 badTagRow0 = Result.ok (.Err .Semantic) ∧
    parse_record_f5 0#u8 shortRow0 = Result.ok (.Err .Semantic) ∧
    wide_round_f5 shortWide539 Quintic.ZERO Quintic.ZERO = Result.ok (.Err .Semantic) ∧
    wide_round_f5 badWide540 Quintic.ZERO Quintic.ZERO = Result.ok (.Err .Semantic) ∧
    (∃ j z a u, f5w24_verify.read_row sha 0#u8 body8024 32#usize s state Quintic.ZERO =
      Result.ok (.Ok (j, z, a, u)) ∧
      let p := Observed.read_row 0#u8 body8024 32#usize s state Quintic.ZERO
      let ks := callsOf p H
      ks.length = 3 ∧
      step (byteRun (onlineUser p 0) ks.length [] (answersFor H ks))
        (fun _ _ => { pos := ⟨0, by decide⟩, prev := 0, root := 0, path := [] } : Script 3)
        fullProof [] { outside := fun _ => 0, scan := 0 } (value state) 0 = some (value z)) := by
  intro goodRow0 badTagRow0 shortRow0 fullProof
  have hv_good : validRecord 0#u8 (bytes goodRow0.val) := by
    unfold validRecord goodRow0 tagHeader tagged le32 bytes byte
    decide
  have hparse_good := parse_tagged 0#u8 (by decide) goodRow0
  rw [ite_eq_left hv_good] at hparse_good
  obtain ⟨d0, hd0, hdrop0⟩ := hparse_good
  have hparse_badTag := parse_tagged 0#u8 (by decide) badTagRow0
  have hnv_badTag : ¬ validRecord 0#u8 (bytes badTagRow0.val) := by
    unfold validRecord badTagRow0 tagHeader tagged le32 bytes byte; decide
  rw [ite_eq_right hnv_badTag] at hparse_badTag
  have hparse_short := parse_tagged 0#u8 (by decide) shortRow0
  have hnv_short : ¬ validRecord 0#u8 (bytes shortRow0.val) := by
    unfold validRecord shortRow0 tagHeader tagged le32 bytes byte; decide
  rw [ite_eq_right hnv_short] at hparse_short
  have hnw_short : ¬ wordsOK (bytes shortWide539.val) 540 := by
    intro hw; have hl := hw.1; rw [bytes_length, shortWide539, mkSlice_val, List.length_replicate] at hl; omega
  have hnw_bad : ¬ wordsOK (bytes badWide540.val) 540 := by
    intro hw
    have h0 := hw.2 0 (by decide)
    have hbytes : bytes badWide540.val = [255, 255, 255, 127] ++ List.replicate 536 0 := by
      rw [badWide540, mkSlice_val, bytes, List.map_append, List.map_replicate]; rfl
    rw [hbytes] at h0
    exact not_word_lt_p_of_p_bytes _ h0
  have hlen8024 : body8024.val.length = 8024 := by rw [body8024, mkSlice_val, List.length_replicate]
  have hwire : bytes body8024.val = slice fullProof 16 8024 := by
    rw [bytes, body8024, mkSlice_val, List.map_replicate, slice]
    dsimp only [fullProof]
    rw [List.drop_replicate, List.take_replicate]
    rfl
  have hi0 : 16 + (32#usize).val = recordOffset (0#u8).val := by decide
  obtain ⟨v, hget, hv_eq⟩ := fetch_record fullProof 0#u8 (by decide) body8024 hlen8024 hwire 32#usize hi0
  have hv_bytes : bytes v.val = List.replicate 5 0 := by
    rw [hv_eq, rowRecord, slice]
    dsimp only [fullProof]
    rw [List.drop_replicate, List.take_replicate]
    rfl
  have hv_valid : validRecord 0#u8 (bytes v.val) := by
    rw [hv_bytes]; unfold validRecord tagHeader tagged le32 byte; decide
  have hvp := parse_tagged 0#u8 (by decide) v
  rw [ite_eq_left hv_valid] at hvp
  obtain ⟨data, hparse_v, _⟩ := hvp
  have hvlen : v.val.length = 5 + (tagged 0#u8).2.val := by simpa [bytes] using hv_valid.1
  obtain ⟨t, _, _, hview⟩ := row_calls H 0#u8 (by decide) body8024 32#usize s state Quintic.ZERO v data
    hvlen hget hparse_v
  have htail : tailValue 0#u8 (rowEnd 0#u8 32#usize) data Quintic.ZERO
      (H (suffix (H (taggedKey 0#u8 state v)) 2)) t =
      Result.ok (.Ok (rowEnd 0#u8 32#usize, H (suffix (H (taggedKey 0#u8 state v)) 2), t, Quintic.ZERO)) := by
    unfold tailValue; simp
  have hlive := read_row0_terminates H h s state v data (by simpa [tagged] using hvlen) hget hparse_v
  have hread_run : f5w24_verify.read_row sha 0#u8 body8024 32#usize s state Quintic.ZERO =
      Result.ok (.Ok (rowEnd 0#u8 32#usize, H (suffix (H (taggedKey 0#u8 state v)) 2), t, Quintic.ZERO)) := by
    rw [← Observed.back_read_row]
    exact (recover_row H h _ _ hlive _ (fun n => by rw [hview n, htail])).2
  have hstep := read_row_step H h fullProof [] 0#u8 (by decide) body8024 32#usize s state Quintic.ZERO
    (rowEnd 0#u8 32#usize) (H (suffix (H (taggedKey 0#u8 state v)) 2)) t Quintic.ZERO
    hlen8024 hwire hi0 hread_run { outside := fun _ => 0, scan := 0 }
    (fun _ _ => { pos := ⟨0, by decide⟩, prev := 0, root := 0, path := [] }) rfl
  exact ⟨⟨d0, hd0, by simp [goodRow0, Array.val_to_slice, Array.repeat_val] at hdrop0; exact hdrop0⟩,
    hparse_badTag, hparse_short,
    wide_invalid shortWide539 Quintic.ZERO Quintic.ZERO hnw_short,
    wide_invalid badWide540 Quintic.ZERO Quintic.ZERO hnw_bad,
    ⟨_, _, _, _, hread_run, hstep⟩⟩

private def validZeroProof : Slice U8 :=
  mkSlice ([65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8] ++ List.replicate 65363 0#u8)
    (by rw [List.length_append, List.length_replicate]; exact usize_max_ge_65372)

private def shortProof65371 : Slice U8 :=
  mkSlice (List.replicate 65371 0#u8)
    (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

private def badVersionProof : Slice U8 :=
  mkSlice ([65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 1#u8] ++ List.replicate 65363 0#u8)
    (by rw [List.length_append, List.length_replicate]; exact usize_max_ge_65372)

private def badPadProof : Slice U8 :=
  mkSlice ([65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8, 1#u8] ++ List.replicate 65362 0#u8)
    (by rw [List.length_append, List.length_replicate]; exact usize_max_ge_65372)

private def badWordProof : Slice U8 :=
  mkSlice (([65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8] ++ List.replicate 8031 0#u8) ++
      ([255#u8, 255#u8, 255#u8, 127#u8] ++ List.replicate 57328 0#u8))
    (by rw [List.length_append, List.length_append, List.length_append,
            List.length_replicate, List.length_replicate]; exact usize_max_ge_65372)

private theorem validZeroProof_wireChecks : wireChecks (bytes validZeroProof.val) := by
  have hlen : (bytes validZeroProof.val).length = 65372 := by
    rw [bytes_length, validZeroProof, mkSlice_val, List.length_append, List.length_replicate]
    rfl
  have hhead : (bytes validZeroProof.val).take 16 =
      "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
    have hrep : List.replicate 65363 (0#u8) = List.replicate 7 (0#u8) ++ List.replicate 65356 (0#u8) := by
      rw [← List.replicate_add]
    have hhdr : List.map byte [65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8] =
        [65, 83, 80, 73, 83, 53, 66, 71, 2] := rfl
    have hzero : byte 0#u8 = 0 := rfl
    have hmap : bytes validZeroProof.val =
        ([65, 83, 80, 73, 83, 53, 66, 71, 2] ++ List.replicate 7 0) ++ List.replicate 65356 0 := by
      rw [validZeroProof, mkSlice_val, hrep, bytes, List.map_append, List.map_append,
        hhdr, List.map_replicate, List.map_replicate, hzero, ← List.append_assoc]
    rw [hmap, List.take_append_of_le_length (by decide)]
    decide
  have hzero_drop (k : ℕ) (hk : 9 ≤ k) : (bytes validZeroProof.val).drop k =
      List.replicate (65372 - k) 0 := by
    have hhdr : List.map byte [65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8] =
        [65, 83, 80, 73, 83, 53, 66, 71, 2] := rfl
    have hzero : byte 0#u8 = 0 := rfl
    have hmap : bytes validZeroProof.val =
        [65, 83, 80, 73, 83, 53, 66, 71, 2] ++ List.replicate 65363 0 := by
      rw [validZeroProof, mkSlice_val, bytes, List.map_append, hhdr, List.map_replicate, hzero]
    have h9 : ([65, 83, 80, 73, 83, 53, 66, 71, 2] : Bytes).length = 9 := rfl
    rw [hmap, List.drop_append, List.drop_eq_nil_of_le (by rw [h9]; exact hk), List.nil_append,
      h9, List.drop_replicate]
    exact congrArg (fun m => List.replicate m (0 : UInt8)) (by omega)
  have hzero_words (off n : ℕ) (ho : 9 ≤ off) (hb : off + n ≤ 65372) :
      wordsOK (slice (bytes validZeroProof.val) off n) n := by
    have hs : slice (bytes validZeroProof.val) off n = List.replicate n 0 := by
      rw [slice, hzero_drop off ho, List.take_replicate, Nat.min_eq_left (by omega)]
    rw [hs]
    refine ⟨List.length_replicate, fun i hi => ?_⟩
    simp only [Payload.word, List.getElem?_replicate,
      show 4 * i < n by omega, show 4 * i + 1 < n by omega,
      show 4 * i + 2 < n by omega, show 4 * i + 3 < n by omega, ↓reduceIte, Option.getD_some, p]
    decide
  refine ⟨⟨hlen, hhead, fun i hi => ⟨hzero_words _ 672 (by omega) (by omega),
    hzero_words _ 160 (by omega) (by omega)⟩⟩,
    hzero_words 8040 2080 (by omega) (by omega),
    hzero_words 10152 2800 (by omega) (by omega)⟩

/-- Non-vacuity of `wireChecks`/`wire_pass` on `validZeroProof`, plus `reject_format`
(`Result.ok (.Err .Parse)` with zero hash calls) on five malformed proof shapes:
short length, wrong magic, wrong version, non-zero header padding, and one non-canonical
word (`= p`) inside a scanned region. -/
theorem canonical_scan_and_verifier_format_probe
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (s : SolanaDigest) (H : Bytes → Block) :
    (parse_shape_f5 validZeroProof = Result.ok (.Ok ()) ∧
     canonical_scan_f5 validZeroProof = Result.ok (.Ok ())) ∧
    (verify_unobserved_with_slices sha pub slices shortProof65371 s = Result.ok (.Err .Parse) ∧
     callsOf (Observed.verify_unobserved_with_slices pub slices shortProof65371 s) H = []) ∧
    (verify_unobserved_with_slices sha pub slices zeroProof65372 s = Result.ok (.Err .Parse) ∧
     callsOf (Observed.verify_unobserved_with_slices pub slices zeroProof65372 s) H = []) ∧
    (verify_unobserved_with_slices sha pub slices badVersionProof s = Result.ok (.Err .Parse) ∧
     callsOf (Observed.verify_unobserved_with_slices pub slices badVersionProof s) H = []) ∧
    (verify_unobserved_with_slices sha pub slices badPadProof s = Result.ok (.Err .Parse) ∧
     callsOf (Observed.verify_unobserved_with_slices pub slices badPadProof s) H = []) ∧
    (verify_unobserved_with_slices sha pub slices badWordProof s = Result.ok (.Err .Parse) ∧
     callsOf (Observed.verify_unobserved_with_slices pub slices badWordProof s) H = []) := by
  have h1 : ¬ wireChecks (bytes shortProof65371.val) := by
    intro h; have hl := h.1.1; rw [bytes_length, shortProof65371, mkSlice_val, List.length_replicate] at hl; omega
  have h2 : ¬ wireChecks (bytes zeroProof65372.val) := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h.1.2.1
    rw [List.getElem?_take, ite_eq_left (by decide), bytes, zeroProof65372, mkSlice_val,
      List.map_replicate, List.getElem?_replicate, ite_eq_left (by decide)] at h0
    exact absurd h0 (by decide)
  have h3 : ¬ wireChecks (bytes badVersionProof.val) := by
    intro h
    have h8 := congrArg (fun l => l[8]?) h.1.2.1
    rw [List.getElem?_take, ite_eq_left (by decide), bytes, badVersionProof, mkSlice_val,
      List.map_append, List.getElem?_append_left (by decide)] at h8
    exact absurd h8 (by decide)
  have h4 : ¬ wireChecks (bytes badPadProof.val) := by
    intro h
    have h9 := congrArg (fun l => l[9]?) h.1.2.1
    rw [List.getElem?_take, ite_eq_left (by decide), bytes, badPadProof, mkSlice_val,
      List.map_append, List.getElem?_append_left (by decide)] at h9
    exact absurd h9 (by decide)
  have h5 : ¬ wireChecks (bytes badWordProof.val) := by
    intro h
    have hw := h.2.1.2 0 (by decide)
    have hdrop : (bytes badWordProof.val).drop 8040 =
        [255, 255, 255, 127] ++ List.replicate 57328 0 := by
      have hhdr : List.map byte [65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 66#u8, 71#u8, 2#u8] =
          [65, 83, 80, 73, 83, 53, 66, 71, 2] := rfl
      have hbad4 : List.map byte [255#u8, 255#u8, 255#u8, 127#u8] = [255, 255, 255, 127] := rfl
      have hzero : byte 0#u8 = 0 := rfl
      have hmap : bytes badWordProof.val =
          ([65, 83, 80, 73, 83, 53, 66, 71, 2] ++ List.replicate 8031 0) ++
          ([255, 255, 255, 127] ++ List.replicate 57328 0) := by
        rw [badWordProof, mkSlice_val, bytes, List.map_append, List.map_append, List.map_append,
          hhdr, hbad4, List.map_replicate, List.map_replicate, hzero]
      have hpre : ([65, 83, 80, 73, 83, 53, 66, 71, 2] ++ List.replicate 8031 (0 : UInt8)).length = 8040 := by
        rw [List.length_append, List.length_replicate]; rfl
      rw [hmap, List.drop_append, List.drop_eq_nil_of_le (by rw [hpre]), List.nil_append,
        hpre, Nat.sub_self, List.drop_zero]
    have hslice : slice (bytes badWordProof.val) 8040 2080 =
        [255, 255, 255, 127] ++ List.replicate 2076 0 := by
      rw [slice, hdrop, List.take_append]
      have h4l : ([255, 255, 255, 127] : Bytes).length = 4 := rfl
      rw [List.take_of_length_le (by rw [h4l]; decide), h4l, List.take_replicate]
      rfl
    rw [hslice] at hw
    exact not_word_lt_p_of_p_bytes _ hw
  exact ⟨(wire_pass validZeroProof).mpr validZeroProof_wireChecks,
    ⟨(reject_format pub slices shortProof65371 s h1).1, (reject_format pub slices shortProof65371 s h1).2 H⟩,
    ⟨(reject_format pub slices zeroProof65372 s h2).1, (reject_format pub slices zeroProof65372 s h2).2 H⟩,
    ⟨(reject_format pub slices badVersionProof s h3).1, (reject_format pub slices badVersionProof s h3).2 H⟩,
    ⟨(reject_format pub slices badPadProof s h4).1, (reject_format pub slices badPadProof s h4).2 H⟩,
    ⟨(reject_format pub slices badWordProof s h5).1, (reject_format pub slices badWordProof s h5).2 H⟩⟩

private def short2399 : Slice U8 :=
  mkSlice (List.replicate 2399 0#u8) (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

private def good2400 : Slice U8 :=
  mkSlice (List.replicate 2400 0#u8) (by rw [List.length_replicate]; have := usize_max_ge_65372; omega)

private def bad2400 : Slice U8 :=
  mkSlice ([255#u8, 255#u8, 255#u8, 127#u8] ++ List.replicate 2396 0#u8)
    (by rw [List.length_append, List.length_replicate]; have := usize_max_ge_65372; simp; omega)

private def rec27Good : Slice U8 :=
  mkSlice ([3#u8, 96#u8, 9#u8, 0#u8, 0#u8] ++ List.replicate 2400 0#u8)
    (by rw [List.length_append, List.length_replicate]; have := usize_max_ge_65372; simp; omega)

/-- Exercises `decode_f_slice` across all four outcomes:
(1) wrong length (`2399` bytes for `n = 120`) returns `Err .Semantic` with ZERO allocation hypothesis;
(2) valid canonical `2400` bytes returns `Err .Allocation` if `reserveF 120#usize` returns `Err e`;
(3) valid canonical `2400` bytes returns `Ok out` with `Decoded` if `reserveF 120#usize` succeeds;
(4) non-canonical `2400` bytes (`limb = p`) returns `Err .Semantic` if `reserveF 120#usize` succeeds;
(5) `LastRecord.last_record` is jointly non-vacuous on a valid 2,405-byte row 27. -/
theorem decode_f_slice_reservation_and_last_record_probe (state : Block) :
    decode_f_slice short2399 120#usize = Result.ok (.Err .Semantic) ∧
    (∀ (v : alloc.vec.Vec Quintic) (e : alloc.collections.TryReserveError),
      reserveF 120#usize = Result.ok (.Err e, v) →
      decode_f_slice good2400 120#usize = Result.ok (.Err .Allocation)) ∧
    (∀ (v : alloc.vec.Vec Quintic),
      reserveF 120#usize = Result.ok (.Ok (), v) →
      (∃ out, decode_f_slice good2400 120#usize = Result.ok (.Ok out) ∧ Decoded good2400 120 out) ∧
      decode_f_slice bad2400 120#usize = Result.ok (.Err .Semantic)) ∧
    (∀ (v : alloc.vec.Vec Quintic),
      reserveF 120#usize = Result.ok (.Ok (), v) →
      let x27 : Bytes := List.replicate (recordOffset 27) 0 ++ bytes rec27Good.val
      ∃ data out frame,
        parse_record_f5 27#u8 rec27Good = Result.ok (.Ok data) ∧
        decode_f_slice data (Usize.wrapping_mul 4#usize f5w24_format.COLS) = Result.ok (.Ok out) ∧
        Decoded data 120 out ∧
        frameBytes x27 [] 27 = some frame ∧
        row27 state rec27Good = octets (value state) ++ frame) := by
  have hfit : noWrapCount 120#usize := UScalar.hSize 2400#usize
  have hshort : short2399.val.length ≠ 20 * (120#usize).val := by
    rw [short2399, mkSlice_val, List.length_replicate]; decide
  have hlen_good : good2400.val.length = 20 * (120#usize).val := by
    rw [good2400, mkSlice_val, List.length_replicate]; rfl
  have hlen_bad : bad2400.val.length = 20 * (120#usize).val := by
    rw [bad2400, mkSlice_val, List.length_append, List.length_replicate]; rfl
  have hw_good : wordsOK (bytes good2400.val) (20 * (120#usize).val) := by
    have hrep : bytes good2400.val = List.replicate 2400 0 := by
      rw [bytes, good2400, mkSlice_val, List.map_replicate]; rfl
    rw [hrep]
    refine ⟨by rw [List.length_replicate]; rfl, fun i hi => ?_⟩
    simp only [UScalar.ofNatCore_val_eq] at hi
    simp only [Payload.word, List.getElem?_replicate,
      show 4 * i < 2400 by omega, show 4 * i + 1 < 2400 by omega,
      show 4 * i + 2 < 2400 by omega, show 4 * i + 3 < 2400 by omega, p]
    decide
  have hw_bad : ¬ wordsOK (bytes bad2400.val) (20 * (120#usize).val) := by
    intro hw
    have h0 := hw.2 0 (by decide)
    have hbytes : bytes bad2400.val = [255, 255, 255, 127] ++ List.replicate 2396 0 := by
      rw [bad2400, mkSlice_val, bytes, List.map_append, List.map_replicate]; rfl
    rw [hbytes] at h0
    exact not_word_lt_p_of_p_bytes _ h0
  refine ⟨decode_length_error short2399 120#usize hfit hshort,
    fun v e hres => decode_alloc_error good2400 120#usize hfit hlen_good v e hres,
    fun v hres => ?_, fun v hres => ?_⟩
  · obtain ⟨out, hrun, hdec⟩ := decode_reserved good2400 120#usize hfit hlen_good v hres
    rw [ite_eq_left hw_good] at hrun
    obtain ⟨_, hrun_bad, _⟩ := decode_reserved bad2400 120#usize hfit hlen_bad v hres
    rw [ite_eq_right hw_bad] at hrun_bad
    exact ⟨⟨out, hrun, hdec hw_good⟩, hrun_bad⟩
  · intro x27
    have hv27 : validRecord 27#u8 (bytes rec27Good.val) := by
      refine ⟨?_, ?_⟩
      · rw [bytes_length, rec27Good, mkSlice_val, List.length_append, List.length_replicate]; rfl
      · rw [bytes, rec27Good, mkSlice_val, List.map_append, List.take_append_of_le_length (by decide)]
        unfold tagHeader tagged le32 byte
        decide
    have hp27 := parse_tagged 27#u8 (by decide) rec27Good
    rw [ite_eq_left hv27] at hp27
    obtain ⟨data, hparse27, hdrop27⟩ := hp27
    have hdata_eq : data.val = good2400.val := by
      rw [hdrop27, rec27Good, good2400, mkSlice_val, mkSlice_val]
      have h5 : ([3#u8, 96#u8, 9#u8, 0#u8, 0#u8] : List U8).length = 5 := rfl
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [h5]), List.nil_append,
        h5, Nat.sub_self, List.drop_zero]
    have hdata_len : data.val.length = 20 * (120#usize).val := by rw [hdata_eq]; exact hlen_good
    have hdata_ok : wordsOK (bytes data.val) (20 * (120#usize).val) := by rw [hdata_eq]; exact hw_good
    obtain ⟨out, hrun27, _⟩ := decode_reserved data 120#usize hfit hdata_len v hres
    rw [ite_eq_left hdata_ok] at hrun27
    have hmul : Usize.wrapping_mul 4#usize f5w24_format.COLS = 120#usize := by
      rw [f5w24_format.COLS]; exact wrapping_product 4#usize 30#usize 120#usize rfl
    have hrec_eq : bytes rec27Good.val = rowRecord x27 27#u8 := by
      have hl : (bytes rec27Good.val).length = 5 + (tagged 27#u8).2.val := hv27.1
      rw [rowRecord, slice]
      dsimp only [x27]
      have hrl : (List.replicate (recordOffset 27) (0 : UInt8)).length = recordOffset 27 :=
        List.length_replicate
      have h27 : (27#u8).val = 27 := rfl
      rw [h27, List.drop_append, List.drop_eq_nil_of_le (by rw [hrl]), List.nil_append,
        hrl, Nat.sub_self, List.drop_zero, List.take_of_length_le hl.le]
    obtain ⟨_, hdec, frame, hfr, hkey⟩ := last_record x27 [] state rec27Good data out hrec_eq hparse27
      (by rw [hmul]; exact hrun27)
    exact ⟨data, out, frame, hparse27, by rw [hmul]; exact hrun27, hdec, hfr, hkey⟩

open scoped Classical in
/-- Non-vacuity of prepared arithmetic (`PrepBuild.built`, `prepared_mul`, `prepared_mul_add`),
`DecicScalars`, `PrepHorner.horner_wide` (`j = 27`), `Queries.queries` / `LineScan.query_lines`
(at `Line₁ = Fin (2^21)`), and `LibraryUse.simultaneous_library`. -/
theorem prepared_arithmetic_horner_and_queries_probe
    (H : Bytes → Block) (h : SHA H) (st : State) :
    let empty : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
    let xF : Quintic := five 1#u32 2#u32 3#u32 4#u32 5#u32
    let xG : Decic := { lo := xF, hi := Quintic.ZERO }
    let d27 := H (row27 st.state empty)
    let r27 := sample_ood_f_simul sha st.state empty st.hash
    (∃ b, aspis_core.field.quintic.Prepared.new xF = Result.ok b ∧ built b ∧
      (∃ z, aspis_core.field.quintic.Prepared.mul b xF = Result.ok z ∧ CanonF z ∧
        absF z = absF xF * absF xF) ∧
      (∃ z, aspis_core.field.quintic.Prepared.mul_add b xF xF = Result.ok z ∧ CanonF z ∧
        absF z = absF xF * absF xF + absF xF) ∧
      (∃ z, wide_round_f5_loop2 (Array.repeat 27#usize Quintic.ZERO) b xF 27#usize = Result.ok z ∧
        CanonF z ∧ absF z = hornerTail (Array.repeat 27#usize Quintic.ZERO) (absF xF) (absF xF) 26)) ∧
    (∃ z, Decic.add_f xG xF = Result.ok z ∧ CanonG z) ∧
    (∃ z, Decic.sub_f xG xF = Result.ok z ∧ CanonG z) ∧
    (∃ z, Decic.mul_m31 xG 7#u32 = Result.ok z ∧ CanonG z) ∧
    (∃ u v, ∃ last : Fin 8,
      TranscriptF5.queries sha st 34#u8 empty =
        Result.ok (queryResult u v, { st with state := afterBlocks H (last.val + 1) (H (absorbKey st 34#u8 empty)) }) ∧
      ∃ lines : Finset Line₁,
        Partial.scan 64 (Partial.unpack (fun j : Fin 8 =>
          some (value (H (suffix (afterBlocks H j.val (H (absorbKey st 34#u8 empty))) 1))))) ∅ = some lines ∧
        lines.card = v.val) ∧
    ((Miss H d27 0#u8 0 16 ∧ r27 = Result.ok none) ∨
     ∃ u a, First H d27 0#u8 0 a u ∧ ((Miss H d27 1#u8 0 16 ∧ r27 = Result.ok none) ∨
     ∃ v b, First H d27 1#u8 0 b v ∧ ((Miss H d27 2#u8 0 16 ∧ r27 = Result.ok none) ∨
     ∃ w c, First H d27 2#u8 0 c w ∧
       r27 = Result.ok (if Different u v w then some (triple u v w, H (stateKey d27 a b c)) else none)))) := by
  intro empty xF xG d27 r27
  have hcxF : CanonF xF := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold CanonM31 xF five limb p; decide)
  have hcz : CanonF Quintic.ZERO := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold CanonM31 Quintic.ZERO limb p; decide)
  have hcxG : CanonG xG := ⟨hcxF, hcz⟩
  obtain ⟨b, hb_eq, hb_val, hb_built⟩ := build_multiplier xF hcxF
  obtain ⟨zm, ezm, czm, rzm⟩ := prepared_mul b xF hb_built hcxF
  obtain ⟨zma, ezma, czma, rzma⟩ := prepared_mul_add b xF xF hb_built hcxF hcxF
  have hall0 : ∀ k, 0 < k → k < 27 → CanonF (wideCoeff (Array.repeat 27#usize Quintic.ZERO) k) := by
    intro k _ hk
    have hcoeff : wideCoeff (Array.repeat 27#usize Quintic.ZERO) k = Quintic.ZERO := by
      rw [wideCoeff, show (Array.repeat 27#usize Quintic.ZERO).val = List.replicate 27 Quintic.ZERO from
        Array.repeat_val _ _, List.getElem?_replicate, ite_eq_left hk]
      rfl
    rw [hcoeff]; exact hcz
  obtain ⟨zh, ezh, czh, rzh⟩ := horner_wide (Array.repeat 27#usize Quintic.ZERO) b xF 27#usize
    hall0 hb_built hcxF (by decide) (by decide)
  rw [hb_val] at rzm rzma rzh
  obtain ⟨za, eza, cza, _⟩ := add_f xG xF hcxG hcxF
  obtain ⟨zs, ezs, czs, _⟩ := sub_f xG xF hcxG hcxF
  obtain ⟨zsc, ezsc, czsc, _⟩ := scale_base_g xG 7#u32 hcxG (by unfold CanonM31 p; decide)
  obtain ⟨u, v, last, hqrun, _, _, hqlines⟩ :=
    query_lines H h st empty (by simp [empty, Array.val_to_slice, Array.repeat_val])
  obtain ⟨lines, hscan, _, hcard⟩ := hqlines
    (fun j : Fin 8 => some (value (H (suffix (afterBlocks H j.val (H (absorbKey st 34#u8 empty))) 1))))
    (fun _ _ => rfl)
  exact ⟨⟨b, hb_eq, hb_built, ⟨zm, ezm, czm, rzm⟩, ⟨zma, ezma, czma, rzma⟩, ⟨zh, ezh, czh, rzh⟩⟩,
    ⟨za, eza, cza⟩, ⟨zs, ezs, czs⟩, ⟨zsc, ezsc, czsc⟩, ⟨u, v, last, hqrun, lines, hscan, hcard⟩,
    simultaneous_library H h st.hash st.state empty⟩

#print axioms erasure_drops_discarded_trailing_call_probe
#print axioms erasure_reorders_calls_probe
#print axioms stateless_trailing_vs_observed_probe
#print axioms fresh_answers_fixed_H_and_repeat_probe
#print axioms library_instantiations_probe
#print axioms merkle_prepared_and_duplicate_probe
#print axioms merged_openings_hypothesis_nonvacuity_probe
#print axioms tagged_rows_and_wide_guard_probe
#print axioms canonical_scan_and_verifier_format_probe
#print axioms decode_f_slice_reservation_and_last_record_probe
#print axioms prepared_arithmetic_horner_and_queries_probe
end
end V2.Referee.Refine23
