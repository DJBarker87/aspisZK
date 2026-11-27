import AspisParserCanonicalJoin

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable

/-- The emitted derived equality compares the four stored limbs. -/
theorem qm31_ne_result (a b : aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = .ok (decide (a ≠ b)) := by
  rcases a with ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩
  rcases b with ⟨⟨e,f⟩,⟨g,h⟩⟩
  by_cases h0 : a0 = e <;> by_cases h1 : a1 = f <;>
    by_cases h2 : a2 = g <;> by_cases h3 : a3 = h <;>
    simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
      aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]

/-- Exact accepted-run invariant of Prefix.parse's per-value validator.
Arbitrary chunk lists and remainder are covered, including erroring decoders. -/
theorem validate_record_fields_loop_accepts (cs : List (Slice U8))
    (rem : Slice U8) (k : Usize) (row : U8)
    (bound : k.val + cs.length < 2 ^ UScalarTy.Usize.numBits) :
    r1_wire.validate_record_fields_loop ⟨⟨cs,rem⟩,k⟩ row = .ok (.Ok ()) ↔
      ∀ c ∈ cs, ∃ x,
        aspis_core.field.wide_exact.WideExact.from_le_bytes c = .ok (some x) ∧
        x.c1 = aspis_core.field.QM31.ZERO := by
  induction cs generalizing k with
  | nil =>
    unfold r1_wire.validate_record_fields_loop
    rw [loop.eq_1]
    simp [r1_wire.validate_record_fields_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorChunksExact.next]
  | cons c cs ih =>
    let k1 : Usize := Usize.ofNatCore (k.val+1) (by change k.val+1 < 2 ^ System.Platform.numBits; simp at bound; omega)
    have hk1 : k1.val = k.val+1 := by simp [k1]
    have hn : (k + 1#usize : Result Usize) = .ok k1 :=
      usize_add_result _ _ _ (by simp [hk1])
    have hstep : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8) ⟨⟨c::cs,rem⟩,k⟩ =
        .ok (some (k,c), ⟨⟨cs,rem⟩,k1⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next, hn]
    have hi := ih k1 (by simp only [List.length_cons, UScalarTy.Usize_numBits_eq] at bound ⊢; rw [hk1]; omega)
    unfold r1_wire.validate_record_fields_loop
    rw [loop.eq_1]
    cases hr : aspis_core.field.wide_exact.WideExact.from_le_bytes c with
    | vis e f =>
      have hb : r1_wire.validate_record_fields_loop.body row ⟨⟨c::cs,rem⟩,k⟩ =
          .vis e (fun z => Aeneas.Std.bind (f z) (fun o => match o with
            | none => .ok (.done (.Err (r1_wire.Error.NonCanonical row k)))
            | some v => do
                let q ← aspis_core.field.wide_exact.WideExact.impl.c1 v
                let b ← core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q aspis_core.field.QM31.ZERO
                if b then .ok (.done (.Err (r1_wire.Error.NonCanonical row k)))
                else .ok (.cont ⟨⟨cs,rem⟩,k1⟩))) := by
        simp [r1_wire.validate_record_fields_loop.body,hstep,hr]
        congr 1
      rw [hb]
      simp [hr]
    | div =>
      have hb : r1_wire.validate_record_fields_loop.body row ⟨⟨c::cs,rem⟩,k⟩ = .div := by
        simp [r1_wire.validate_record_fields_loop.body,hstep,hr]
      rw [hb]
      simp [hr]
    | ret o =>
      cases o with
      | none =>
        have hb : r1_wire.validate_record_fields_loop.body row ⟨⟨c::cs,rem⟩,k⟩ =
            .ok (.done (.Err (r1_wire.Error.NonCanonical row k))) := by
          simp [r1_wire.validate_record_fields_loop.body,hstep,hr]
        rw [hb]
        simp [hr]
      | some x =>
        by_cases hz : x.c1 = aspis_core.field.QM31.ZERO
        · have hb : r1_wire.validate_record_fields_loop.body row ⟨⟨c::cs,rem⟩,k⟩ =
              .ok (.cont ⟨⟨cs,rem⟩,k1⟩) := by
            simp [r1_wire.validate_record_fields_loop.body,hstep,hr,
              aspis_core.field.wide_exact.WideExact.impl.c1,qm31_ne_result,hz]
          rw [hb]
          simp only [bind_ok]
          change r1_wire.validate_record_fields_loop ⟨⟨cs,rem⟩,k1⟩ row = .ok (.Ok ()) ↔ _
          rw [hi]
          simp [hr,hz]
        · have hb : r1_wire.validate_record_fields_loop.body row ⟨⟨c::cs,rem⟩,k⟩ =
              .ok (.done (.Err (r1_wire.Error.NonCanonical row k))) := by
            simp [r1_wire.validate_record_fields_loop.body,hstep,hr,
              aspis_core.field.wide_exact.WideExact.impl.c1,qm31_ne_result,hz]
          rw [hb]
          simp [hr,hz]

#print axioms qm31_ne_result
#print axioms validate_record_fields_loop_accepts
end AspisRefine.Parser
