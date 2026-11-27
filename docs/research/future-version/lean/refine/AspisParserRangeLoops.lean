import AspisParserChunkLoops
import AspisParserScalar

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- A successful total WP exposes a returned value, not just its postcondition. -/
theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem range_next_some (r : core.ops.range.Range Usize)
    (h : r.start.val < r.end.val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepUsize r =
      .ok (some r.start, r') ∧ r'.start.val = r.start.val + 1 ∧ r'.end = r.end := by
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) r h
  obtain ⟨⟨o,r'⟩,hr,ho,hstart,hend⟩ := result_of_spec _ _ hs
  subst o
  exact ⟨r',hr,hstart,hend⟩

theorem range_next_none (r : core.ops.range.Range Usize)
    (h : r.end.val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (none,r) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) r h
  obtain ⟨⟨o,r'⟩,hr,ho,he⟩ := result_of_spec _ _ hs
  subst o
  subst r'
  exact hr

/-- Source opening loop acceptance, with no assumptions on the input bytes.
The range is width generic; every iteration's possible abort remains visible. -/
theorem canonical_scan_loop_accepts
    (r : core.ops.range.Range Usize) (proof : Slice U8) :
    verifier.candidate.canonical_scan_loop r proof = .ok (.Ok ()) ↔
      ∀ i : Usize, r.start.val ≤ i.val → i.val < r.end.val →
        (do let q ← verifier.candidate.opening proof i
            verifier.candidate.scan_opening q) = .ok (.Ok ()) := by
  by_cases h : r.start.val < r.end.val
  · obtain ⟨r',hn,hs,he⟩ := range_next_some r h
    have ih := canonical_scan_loop_accepts r' proof
    unfold verifier.candidate.canonical_scan_loop
    rw [loop.eq_1]
    simp only [verifier.candidate.canonical_scan_loop.body, hn, bind_ok]
    cases hq : verifier.candidate.opening proof r.start with
    | vis e k => simp [hq]; exact ⟨r.start, by omega, h, by simp [hq]⟩
    | div => simp [hq]; exact ⟨r.start, by omega, h, by simp [hq]⟩
    | ret q =>
      cases hx : verifier.candidate.scan_opening q with
      | vis e k => simp [hq, hx]; exact ⟨r.start, by omega, h, by simp [hq,hx]⟩
      | div => simp [hq, hx]; exact ⟨r.start, by omega, h, by simp [hq,hx]⟩
      | ret v =>
        cases v with
        | Err e =>
          simp [hq,hx,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
          exact ⟨r.start, by omega, h, by simp [hq,hx]⟩
        | Ok u =>
          cases u
          simp [hq,hx,core.result.Result.Insts.CoreOpsTry.branch]
          change verifier.candidate.canonical_scan_loop r' proof = .ok (.Ok ()) ↔ _
          rw [ih]
          constructor
          · intro ha i hi hb
            by_cases hi0 : i = r.start
            · subst i; simp [hq,hx]
            · apply ha i
              · have : i.val ≠ r.start.val := fun hh => hi0 (UScalar.val_eq_imp _ _ hh)
                omega
              · simpa [he] using hb
          · intro ha i hi hb
            apply ha i (by omega)
            simpa [he] using hb
  · unfold verifier.candidate.canonical_scan_loop
    rw [loop.eq_1]
    rw [show verifier.candidate.canonical_scan_loop.body proof r = .ok (.done (.Ok ())) by
      simp [verifier.candidate.canonical_scan_loop.body, range_next_none r (by omega)]]
    simp only [bind_ok]
    simp
    intro i hi hb
    omega
termination_by r.end.val - r.start.val
decreasing_by simp_all; omega

/-- The exact emitted base-limb read, separated from its loop control. -/
def baseLimbRead (q : Slice U8) (s l : Usize) : Result (Option aspis_core.field.M31) := do
  let i ← lift (Usize.wrapping_mul s 120#usize)
  let i1 ← lift (Usize.wrapping_mul l 4#usize)
  let i2 ← lift (Usize.wrapping_add i i1)
  let i3 ← lift (Usize.wrapping_mul s 120#usize)
  let i4 ← lift (Usize.wrapping_mul l 4#usize)
  let i5 ← lift (Usize.wrapping_add i3 i4)
  let i6 ← lift (Usize.wrapping_add i5 4#usize)
  let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    q { start := i2, «end» := i6 }
  let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s1
  let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  aspis_core.field.M31.from_le_bytes a

private theorem base_body_factor (q : Slice U8) (s : Usize)
    (r : core.ops.range.Range Usize) :
    verifier.candidate.scan_slot_base_loop.body q s r =
      (do let (o,r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
          match o with
          | none => .ok (.done (.Ok ()))
          | some l => do
            let v ← baseLimbRead q s l
            match v with
            | none => .ok (.done (.Err verifier.Error.Parse))
            | some _ => .ok (.cont r')) := by
  simp only [verifier.candidate.scan_slot_base_loop.body, baseLimbRead, Aeneas.Std.bind_assoc]
  rfl

theorem scan_slot_base_loop_accepts (r : core.ops.range.Range Usize)
    (q : Slice U8) (s : Usize) :
    verifier.candidate.scan_slot_base_loop r q s = .ok (.Ok ()) ↔
      ∀ l : Usize, r.start.val ≤ l.val → l.val < r.end.val →
        ∃ x, baseLimbRead q s l = .ok (some x) := by
  by_cases h : r.start.val < r.end.val
  · obtain ⟨r',hn,hs,he⟩ := range_next_some r h
    have ih := scan_slot_base_loop_accepts r' q s
    unfold verifier.candidate.scan_slot_base_loop
    rw [loop.eq_1]
    rw [base_body_factor, hn]
    simp only [bind_ok]
    cases hx : baseLimbRead q s r.start with
    | vis e k =>
      simp [hx]
      exact ⟨r.start, by omega, h, by simp [hx]⟩
    | div =>
      simp [hx]
      exact ⟨r.start, by omega, h, by simp [hx]⟩
    | ret v =>
      cases v with
      | none =>
        simp [hx]
        exact ⟨r.start, by omega, h, by simp [hx]⟩
      | some x =>
        simp [hx]
        change verifier.candidate.scan_slot_base_loop r' q s = .ok (.Ok ()) ↔ _
        rw [ih]
        constructor
        · intro ha l hl hb
          by_cases hl0 : l = r.start
          · subst l; exact ⟨x,hx⟩
          · apply ha l
            · have : l.val ≠ r.start.val := fun hh => hl0 (UScalar.val_eq_imp _ _ hh)
              omega
            · simpa [he] using hb
        · intro ha l hl hb
          apply ha l (by omega)
          simpa [he] using hb
  · unfold verifier.candidate.scan_slot_base_loop
    rw [loop.eq_1]
    simp [base_body_factor, range_next_none r (by omega)]
    intro l hl hb
    omega
termination_by r.end.val - r.start.val
decreasing_by simp_all; omega

#print axioms scan_slot_base_loop_accepts
#print axioms result_of_spec
#print axioms range_next_some
#print axioms range_next_none
#print axioms canonical_scan_loop_accepts
#print axioms base_body_factor
end AspisRefine.Parser
