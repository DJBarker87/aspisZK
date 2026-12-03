import V1PublicView
noncomputable section
namespace ManySpend.PublicSampler
open PTOP.ComposeTerminal31P PTOP.ComposeStaged32P
set_option autoImplicit false

/-- The control gate can refuse or terminate, but cannot create a publication. -/
theorem lateControl_not_published {PC C Pi : Type} (e : Environment32 PC)
    (g : Gates32 C) (pc : PC) (c : C) (p : Pi) :
    lateControl32 e g pc c ≠ some (.inr (some p)) := by
  unfold lateControl32
  split_ifs <;> simp

/-- Every publication output comes from the supplied publisher. No successful
sampling or gate acceptance is assumed; those are inferred from the output. -/
theorem render_published {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) (p : Pi)
    (h : render32 e g publish pc c r sampled = .inr (some p)) :
    ∃ y, publish y r = p := by
  cases he : e.prelude pc with
  | some tag => simp [render32,he] at h
  | none =>
    cases hs : sampled with
    | none => simp [render32,he,hs] at h
    | some y =>
      cases hl : lateControl32 e g pc c with
      | some out =>
        have eq : out = .inr (some p) := by
          simpa only [render32,he,hs,Option.elim_none,Option.elim_some,hl,Option.getD_some] using h
        exact False.elim (lateControl_not_published e g pc c p (hl.trans (congrArg some eq)))
      | none =>
        cases y with
        | none => simp [render32,he,hs,hl] at h
        | some y =>
          exact ⟨y,by simpa only [render32,he,hs,hl,Option.elim_none,Option.elim_some,
            Option.getD_none,Sum.inr.injEq,Option.some.injEq] using h⟩

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.lateControl_not_published
#print axioms ManySpend.PublicSampler.render_published
