import V1PublicView

noncomputable section
namespace ManySpend.PublicSampler
open PVSim.Causal PTOP.ComposeTerminal31P PTOP.ComposeStaged32P
set_option autoImplicit false

/-- Total allocation excludes the only late terminal branches of render32.
All challenge gates remain arbitrary, including permanent refusal. -/
theorem render_terminal_iff {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (sampled : Option (Option Y))
    (weights : e.weights pc = true) (evaluation : e.evaluation pc = true)
    (tag : Terminal21) :
    render32 e g publish pc c r sampled = .inl tag ↔ e.prelude pc = some tag := by
  cases he : e.prelude pc with
  | some t => simp only [render32,he,Option.elim_some,Sum.inl.injEq,Option.some.injEq]
  | none =>
    cases sampled with
    | none => simp [render32,he]
    | some y =>
      cases y <;>
        simp only [render32,he,Option.elim_none,Option.elim_some,lateControl32,weights,evaluation,
          Bool.not_true,Bool.false_eq_true,ite_false] <;>
        split_ifs <;> simp

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.render_terminal_iff
