import AspisWideLimbsRefine

namespace AspisRefine
local instance canonEDec (x : AspisX1.aspis_core.field.wide_exact.WideExact) : Decidable (CanonE x) := by
  unfold CanonE CanonQM31 CanonCM31 CanonM31
  infer_instance

open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Every typed eight-element array has the explicit shape used by the decoder theorem. -/
theorem array_eight_representation {α : Type} (v : Array α 8#usize) :
    ∃ a b c d e f g h : α, v = Array.make 8#usize [a,b,c,d,e,f,g,h] := by
  have hn : v.val.length = 8 := v.property
  generalize hl : v.val = l at hn
  cases l with
  | nil => simp at hn
  | cons a l =>
    cases l with
    | nil => simp at hn
    | cons b l =>
      cases l with
      | nil => simp at hn
      | cons c l =>
        cases l with
        | nil => simp at hn
        | cons d l =>
          cases l with
          | nil => simp at hn
          | cons e l =>
            cases l with
            | nil => simp at hn
            | cons f l =>
              cases l with
              | nil => simp at hn
              | cons g l =>
                cases l with
                | nil => simp at hn
                | cons h l =>
                  cases l with
                  | nil =>
                    refine ⟨a,b,c,d,e,f,g,h,?_⟩
                    apply (Array.eq_iff _ _).mpr
                    simpa using hl
                  | cons z l => simp at hn

/-- Whole typed-array domain: exactly canonical inputs decode, all others
return ok none. This adds no slice-length or platform-word hypothesis. -/
theorem wide_from_limbs_total (limbs : Array U32 8#usize) :
    ∃ x : aspis_core.field.wide_exact.WideExact,
      limbs = Array.make 8#usize [x.c0.c0.a,x.c0.c0.b,x.c0.c1.a,x.c0.c1.b,
        x.c1.c0.a,x.c1.c0.b,x.c1.c1.a,x.c1.c1.b] ∧
      aspis_core.field.wide_exact.WideExact.from_limbs limbs =
        Result.ok (if CanonE x then some x else none) := by
  obtain ⟨a,b,c,d,e,f,g,h,he⟩ := array_eight_representation limbs
  subst limbs
  refine ⟨⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩,rfl,?_⟩
  have hc (x : U32) : x < aspis_core.field.P ↔ CanonM31 x := by
    change x.val < aspis_core.field.P.val ↔ x.val < P
    rw [emitted_P_val]
  have he := wide_from_limbs_exact a b c d e f g h
  simpa only [CanonE,CanonQM31,CanonCM31,← hc,and_assoc] using he

/-- The returned limb array is canonical and preserves all eight model coordinates. -/
theorem wide_to_limbs_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonE x) :
    ∃ limbs, aspis_core.field.wide_exact.WideExact.to_limbs x = Result.ok limbs ∧
      (∀ a ∈ limbs.val, CanonM31 a) ∧
      limbs.val.map absM31 =
        [(absE x).re.re.re,(absE x).re.re.im,(absE x).re.im.re,(absE x).re.im.im,
         (absE x).im.re.re,(absE x).im.re.im,(absE x).im.im.re,(absE x).im.im.im] := by
  refine ⟨_, wide_to_limbs_exact x, ?_, ?_⟩
  · intro a ha
    simp [Array.make] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hx.1.1.1
    · exact hx.1.1.2
    · exact hx.1.2.1
    · exact hx.1.2.2
    · exact hx.2.1.1
    · exact hx.2.1.2
    · exact hx.2.2.1
    · exact hx.2.2.2
  · rfl

#print axioms array_eight_representation
#print axioms wide_from_limbs_total
#print axioms wide_to_limbs_refines
end AspisRefine
