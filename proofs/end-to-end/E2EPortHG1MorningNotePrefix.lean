import E2EPortHG1MorningMerklePrefix

/-! Track the completed permutations in the actual AS8D note sponge. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.NotePrefix

open Aeneas Aeneas.Std Aeneas.Std.Result ControlFlow AspisX2
open AspisE2E.PoolCostF AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.CheckpointPrefix.Retained
open AspisE2E.PortH.G1.CheckpointPlan (reportPermutation permutation_agrees permutation_total)
open AspisE2E.PortH.G1.MerklePrefix (reportLoop reportLoop_spec)

private abbrev Elem := aspis_core.field.M31
private abbrev Digest := Array Elem 8#usize
private abbrev Sponge := Array Elem 16#usize
private abbrev Chunks := core.slice.iter.Chunks Elem
private abbrev LoopState := Chunks × Sponge

/-- A charge-preserving lifted step may constrain a continuation only when it returns. -/
private theorem agrees_lift_reached {α β : Type} (r : Result α)
    {f : α → Prefix β} {g : α → CR β} {h : α → Result β} {budget : Nat}
    (tail : ∀ a, r = .ok a → Agrees budget (f a) (g a) (h a)) :
    Agrees budget (monadLift r >>= f) (monadLift r >>= g) (r >>= h) := by
  intro start report recorded
  change ((some (r, start)).bind fun (result, charge) => match result.match with
    | .ok a => f a charge
    | .vis (.fail err) _ => some (.fail err, charge)
    | .div => some (.div, charge)) = some report at recorded
  simp only [Option.bind_some] at recorded
  rcases result_trichotomy r with ⟨a, returned⟩ | ⟨err, failed⟩ | diverged
  · simp only [returned, Result.match.ok] at recorded
    obtain ⟨source, counted, limit⟩ := tail a returned start report recorded
    refine ⟨?_, ?_, limit⟩
    · rw [returned, bind_tc_ok, source]
    · rw [returned, lift_ok_bind, counted]
  · rw [failed] at recorded
    change some (.fail err, start) = some report at recorded
    cases recorded
    refine ⟨?_, ?_, by omega⟩
    · rw [failed, bind_tc_fail]
    · rw [failed, lift_fail_bind, outc_fail]
  · simp only [diverged, Result.match.div] at recorded
    cases recorded
    refine ⟨?_, ?_, by omega⟩
    · rw [diverged, bind_tc_div]
    · rw [diverged, lift_div_bind, outc_div]

private theorem agrees_mono {α : Type} {m : Prefix α} {c : CR α} {r : Result α}
    {used budget : Nat} (proof : Agrees used m c r) (le : used ≤ budget) :
    Agrees budget m c r := by
  intro start report same
  obtain ⟨source, counted, charge⟩ := proof start report same
  exact ⟨source, counted, by omega⟩

private def hashBody {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (p : LoopState) (permute : Sponge → M Sponge) : M (ControlFlow LoopState Sponge) := do
  let (o, iter1) ← core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next p.1
  match o with
  | none => pure (.done p.2)
  | some chunk =>
    let i ← core.slice.Slice.iter chunk
    let iter2 ←
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter Elem) i
    let state1 ← aspis_statement.poseidon2.hash_fields_loop0_loop0 iter2 p.2
    let state2 ← permute state1
    pure (.cont (iter1, state2))

private theorem hashBody_total (p : LoopState) : Total (hashBody p reportPermutation) := by
  unfold hashBody
  repeat' first
    | apply total_pure
    | apply total_lift
    | apply permutation_total
    | apply total_bind
    | dsimp only
    | split
    | intro _

private def remaining (view : FieldView2) (p : LoopState) : Nat :=
  ((view p.1).1.length + 7) / 8

private theorem hashBody_agrees (view : FieldView2) (proj : FieldProjection2 view)
    (p : LoopState) (h8 : (view p.1).2 = 8) :
    Agrees (min 1 (remaining view p)) (hashBody p reportPermutation)
      (C.aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2)
      (aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2) := by
  change Agrees (min 1 (remaining view p)) (hashBody p reportPermutation)
    (hashBody p C.aspis_statement.poseidon2.permute_optimized_untraced)
    (hashBody p aspis_statement.poseidon2.permute_optimized_untraced)
  unfold hashBody
  apply agrees_lift_reached
  rintro ⟨chunk, rest⟩ read
  cases chunk with
  | none => apply agrees_pure
  | some part =>
    obtain ⟨_, _, nonempty, _⟩ := proj.2 p.1 (some part) rest (by omega) read
    have len := List.length_pos_of_ne_nil nonempty
    have budget : min 1 (remaining view p) = 1 := by unfold remaining; omega
    rw [budget]
    repeat' first
      | apply agrees_pure
      | apply agrees_lift_bind
      | refine agrees_bind (u := 1) (v := 0) (permutation_agrees _) ?_ (by omega)
      | intro _

private def reportHashLoop (view : FieldView2) (iter : Chunks) (state : Sponge) : Prefix Sponge :=
  reportLoop (fun p => hashBody p reportPermutation) (remaining view) (iter, state)

private theorem hashLoop_spec (view : FieldView2) (proj : FieldProjection2 view)
    (iter : Chunks) (state : Sponge) (h8 : (view iter).2 = 8) (start : Nat) :
    ∃ report, reportHashLoop view iter state start = some report ∧
      aspis_statement.poseidon2.hash_fields_loop0 iter state = report.1 ∧
      C.aspis_statement.poseidon2.hash_fields_loop0 iter state start = outc report.1 report.2 ∧
      report.2 ≤ start + ((view iter).1.length + 7) / 8 := by
  refine reportLoop_spec (fun p => hashBody p reportPermutation)
    (fun p => C.aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2)
    (fun p => aspis_statement.poseidon2.hash_fields_loop0.body p.1 p.2)
    (remaining view) (fun p => (view p.1).2 = 8)
    hashBody_total (hashBody_agrees view proj) ?_ (iter, state) h8 start
  intro p next positive source
  obtain ⟨nonempty, dropped, sameRate⟩ :=
    AspisE2E.PoolCostF.hf0_body_real view proj p.1 p.2 (by omega) _ source next rfl
  refine ⟨sameRate.trans positive, ?_⟩
  have len := List.length_pos_of_ne_nil nonempty
  unfold remaining
  rw [dropped, List.length_drop, positive]
  omega

private theorem hashLoop_agrees (view : FieldView2) (proj : FieldProjection2 view)
    (iter : Chunks) (state : Sponge) (h8 : (view iter).2 = 8) :
    Agrees (((view iter).1.length + 7) / 8)
      (reportHashLoop view iter state)
      (C.aspis_statement.poseidon2.hash_fields_loop0 iter state)
      (aspis_statement.poseidon2.hash_fields_loop0 iter state) := by
  intro start report recorded
  obtain ⟨found, read, facts⟩ := hashLoop_spec view proj iter state h8 start
  exact (Option.some.inj (read.symm.trans recorded)) ▸ facts

private theorem hashLoop_total (view : FieldView2) (proj : FieldProjection2 view)
    (iter : Chunks) (state : Sponge) (h8 : (view iter).2 = 8) :
    Total (reportHashLoop view iter state) := by
  intro start
  obtain ⟨found, read, _⟩ := hashLoop_spec view proj iter state h8 start
  exact ⟨found, read⟩

private def hash {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (domain : Elem) (input : Slice Elem)
    (permute : Sponge → M Sponge) (absorb : Chunks → Sponge → M Sponge) : M Digest := do
  let state := Array.repeat 16#usize aspis_core.field.M31.ZERO
  let state1 ← Array.update state aspis_statement.poseidon2.RATE domain
  let i := Slice.len input
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ←
    lift (Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 1#usize)
  let (_, index_mut_back) ← Array.index_mut_usize state1 i2
  let b ← core.slice.Slice.is_empty input
  if b
  then
    let state2 := index_mut_back i1
    let state3 ← permute state2
    let m ← Array.index_usize state3 0#usize
    let m1 ← Array.index_usize state3 1#usize
    let m2 ← Array.index_usize state3 2#usize
    let m3 ← Array.index_usize state3 3#usize
    let m4 ← Array.index_usize state3 4#usize
    let m5 ← Array.index_usize state3 5#usize
    let m6 ← Array.index_usize state3 6#usize
    let m7 ← Array.index_usize state3 7#usize
    pure (Array.make 8#usize [ m, m1, m2, m3, m4, m5, m6, m7 ])
  else
    let iter ← core.slice.Slice.chunks input aspis_statement.poseidon2.RATE
    let a := index_mut_back i1
    let state2 ← absorb iter a
    let m ← Array.index_usize state2 0#usize
    let m1 ← Array.index_usize state2 1#usize
    let m2 ← Array.index_usize state2 2#usize
    let m3 ← Array.index_usize state2 3#usize
    let m4 ← Array.index_usize state2 4#usize
    let m5 ← Array.index_usize state2 5#usize
    let m6 ← Array.index_usize state2 6#usize
    let m7 ← Array.index_usize state2 7#usize
    pure (Array.make 8#usize [ m, m1, m2, m3, m4, m5, m6, m7 ])

private theorem rate : aspis_statement.poseidon2.RATE = 8#usize := by
  unfold aspis_statement.poseidon2.RATE
  rfl

private theorem chunks_reached (view : FieldView2) (proj : FieldProjection2 view)
    (input : Slice Elem) (iter : Chunks)
    (opened : core.slice.Slice.chunks input aspis_statement.poseidon2.RATE = .ok iter) :
    (view iter).1 = input.val ∧ (view iter).2 = 8 := by
  rw [rate] at opened
  have projected := proj.1 input 8#usize iter (by decide) opened
  rw [projected]
  exact ⟨rfl, rfl⟩

private def reportHash (view : FieldView2) (domain : Elem) (input : Slice Elem) : Prefix Digest :=
  hash domain input reportPermutation (reportHashLoop view)

private theorem hash_agrees (view : FieldView2) (proj : FieldProjection2 view)
    (domain : Elem) (input : Slice Elem) :
    Agrees (max 1 ((input.val.length + 7) / 8)) (reportHash view domain input)
      (C.aspis_statement.poseidon2.hash_fields domain input) (aspis_statement.poseidon2.hash_fields domain input) := by
  change Agrees (max 1 ((input.val.length + 7) / 8)) (reportHash view domain input)
    (hash domain input C.aspis_statement.poseidon2.permute_optimized_untraced
      C.aspis_statement.poseidon2.hash_fields_loop0)
    (hash domain input aspis_statement.poseidon2.permute_optimized_untraced
      aspis_statement.poseidon2.hash_fields_loop0)
  unfold reportHash hash
  apply agrees_lift_bind
  intro initial
  dsimp only
  apply agrees_lift_bind
  intro lengthWord
  apply agrees_lift_bind
  intro lengthPos
  apply agrees_lift_bind
  rintro ⟨ignored, restore⟩
  apply agrees_lift_bind
  intro empty
  cases empty
  · dsimp only
    apply agrees_lift_reached
    intro iterator opened
    obtain ⟨same, width⟩ := chunks_reached view proj input iterator opened
    refine agrees_bind (v := 0) (hashLoop_agrees view proj iterator (restore lengthWord) width) ?_ (by
      rw [same]; omega)
    repeat' first
      | apply agrees_pure
      | apply agrees_lift_bind
      | intro _
  · dsimp only
    refine agrees_bind (u := 1) (v := 0) (permutation_agrees (restore lengthWord)) ?_ (by omega)
    repeat' first
      | apply agrees_pure
      | apply agrees_lift_bind
      | intro _

private theorem total_lift_reached {α β : Type} (r : Result α) {f : α → Prefix β}
    (tail : ∀ a, r = .ok a → Total (f a)) :
    Total (monadLift r >>= f) := by
  intro start
  rcases result_trichotomy r with ⟨a, returned⟩ | ⟨err, failed⟩ | diverged
  · obtain ⟨found, read⟩ := tail a returned start
    refine ⟨found, ?_⟩
    rw [returned]
    exact read
  · rw [failed]
    exact ⟨(.fail err, start), rfl⟩
  · rw [diverged]
    exact ⟨(.div, start), rfl⟩

private theorem hash_total (view : FieldView2) (proj : FieldProjection2 view)
    (domain : Elem) (input : Slice Elem) : Total (reportHash view domain input) := by
  unfold reportHash hash
  refine total_bind (total_lift _) ?_
  intro initial
  dsimp only
  refine total_bind (total_lift _) ?_
  intro lengthWord
  refine total_bind (total_lift _) ?_
  intro lengthPos
  refine total_bind (total_lift _) ?_
  rintro ⟨ignored, restore⟩
  refine total_bind (total_lift _) ?_
  intro empty
  cases empty
  · dsimp only
    apply total_lift_reached
    intro iterator opened
    have width := (chunks_reached view proj input iterator opened).2
    refine total_bind (hashLoop_total view proj iterator (restore lengthWord) width) ?_
    repeat' first
      | apply total_pure
      | refine total_bind (total_lift _) ?_
      | intro _
  · dsimp only
    refine total_bind (permutation_total (restore lengthWord)) ?_
    repeat' first
      | apply total_pure
      | refine total_bind (total_lift _) ?_
      | intro _

private def note {M : Type → Type} [Monad M] [MonadLiftT Result M]
    (owner_key : Digest) (value : U32) (asset_id : Elem) (salt : Digest)
    (hash : Elem → Slice Elem → M Digest) : M Digest := do
  let input := alloc.vec.Vec.with_capacity Elem 18#usize
  let input1 ← aspis_statement.spend.append_digest input owner_key
  let input2 ← alloc.vec.Vec.push input1 value
  let input3 ← alloc.vec.Vec.push input2 asset_id
  let input4 ← aspis_statement.spend.append_digest input3 salt
  let s := alloc.vec.Vec.deref input4
  hash aspis_statement.spend.DOMAIN_NOTE s

def reportNote (view : FieldView2) (owner : Digest) (value : U32) (asset : Elem) (salt : Digest) :
    Prefix Digest :=
  note owner value asset salt (reportHash view)

open Aeneas.Std.WP AspisRefine.PoolHash1 AspisRefine.PoolHash2 in
private theorem append_values (input : alloc.vec.Vec Elem) (digest : Digest)
    (under : input.val.length ≤ 10) (output : alloc.vec.Vec Elem)
    (h : aspis_statement.spend.append_digest input digest = .ok output) :
    output.val = input.val ++ digest.val := by
  obtain ⟨found, read, shape⟩ := spec_result (append_digest_spec input digest under)
  exact (Result.ok_injective (read.symm.trans h)) ▸ shape

theorem reportNote_agrees (view : FieldView2) (proj : FieldProjection2 view)
    (owner : Digest) (value : U32) (asset : Elem) (salt : Digest) :
    Agrees 3 (reportNote view owner value asset salt)
      (C.aspis_statement.pool_v1.format.pool_v1_note_commitment owner value asset salt)
      (aspis_statement.pool_v1.format.pool_v1_note_commitment owner value asset salt) := by
  change Agrees 3 (reportNote view owner value asset salt)
    (note owner value asset salt C.aspis_statement.poseidon2.hash_fields)
    (note owner value asset salt aspis_statement.poseidon2.hash_fields)
  unfold reportNote note
  dsimp only
  apply agrees_lift_reached
  intro first ownerRead
  have ownerWords : owner.val.length = 8 := by simp
  have saltWords : salt.val.length = 8 := by simp
  have firstWords : first.val = owner.val := by
    simpa [alloc.vec.Vec.with_capacity] using
      append_values _ owner (by simp [alloc.vec.Vec.with_capacity]) first ownerRead
  apply agrees_lift_reached
  intro second valueRead
  have secondWords : second.val = owner.val ++ [value] := by
    rw [AspisE2E.PoolCostF.push_values'' valueRead, firstWords]
  apply agrees_lift_reached
  intro third assetRead
  have thirdWords : third.val = owner.val ++ [value, asset] := by
    rw [AspisE2E.PoolCostF.push_values'' assetRead, secondWords]
    simp
  have width : third.val.length ≤ 10 := by rw [thirdWords]; simp [ownerWords]
  apply agrees_lift_reached
  intro fourth saltRead
  have fourthWords := append_values third salt width fourth saltRead
  have inputSize : (alloc.vec.Vec.deref fourth).val.length = 18 := by
    simp [alloc.vec.Vec.deref, fourthWords, thirdWords, ownerWords, saltWords]
  exact agrees_mono (hash_agrees view proj _ _) (by rw [inputSize]; decide)

theorem reportNote_total (view : FieldView2) (proj : FieldProjection2 view)
    (owner : Digest) (value : U32) (asset : Elem) (salt : Digest) :
    Total (reportNote view owner value asset salt) := by
  unfold reportNote note
  dsimp only
  repeat' first
    | apply hash_total view proj
    | refine total_bind (total_lift _) ?_
    | intro _

#print axioms reportNote_agrees
#print axioms reportNote_total

#print axioms hashLoop_spec
#print axioms hash_agrees

end AspisE2E.PortH.G1.NotePrefix
