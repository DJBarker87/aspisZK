import CompilerRowWire27cc
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

set_option hygiene false in
macro "bn " x:ident hx:ident : tactic => `(tactic| obtain ⟨$x:ident, $hx:ident, h⟩ := I1.bind_returns _ _ _ h)
set_option hygiene false in
macro "ba" : tactic => `(tactic| obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h)
set_option hygiene false in
macro "tryc " x:ident v:ident : tactic => `(tactic|
  (obtain ⟨_cf, _hcf, h⟩ := I1.bind_returns _ _ _ h
   rcases $x:ident with $v:ident | _e
   on_goal 2 =>
     (exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at _hcf
      have _e2 := Result.ok_injective _hcf
      subst _e2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        bind_ok, bind_tc_ok] at h)
   simp only [core.result.Result.Insts.CoreOpsTry.branch] at _hcf
   have _e2 := Result.ok_injective _hcf
   subst _e2
   try dsimp only at h))
set_option hygiene false in
macro "bt " x:ident hx:ident v:ident : tactic => `(tactic| (bn $x $hx; tryc $x $v))
set_option hygiene false in
macro "bt2 " x:ident hx:ident v:ident : tactic =>
  `(tactic| (obtain ⟨⟨$x:ident, _⟩, $hx:ident, h⟩ := I1.bind_returns _ _ _ h; tryc $x $v))
set_option hygiene false in
macro "bt3 " x:ident hx:ident v:ident : tactic =>
  `(tactic| (obtain ⟨⟨$x:ident, _, _⟩, $hx:ident, h⟩ := I1.bind_returns _ _ _ h; tryc $x $v))


/-- A returned `Ok` of the emitted `SemanticTranscript::semantic` is a canonical `QM31` (it is `qm31_sample` of a block). -/
theorem semantic_ok_canon27 {H : Type} (dg : aspis_core.digest.Digest32 H) (self : r1_wire.SemanticTranscript H)
    (row : U8) (framed : Slice U8) (q : aspis_core.field.QM31) (self' : r1_wire.SemanticTranscript H)
    (h : r1_wire.SemanticTranscript.semantic dg self row framed = ok (core.result.Result.Ok q, self')) :
    CanonQM31 q := by
  unfold r1_wire.SemanticTranscript.semantic at h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨⟨r, self1⟩, hs, h⟩ := I1.bind_returns _ _ _ h
    tryc r val
    obtain ⟨q', hq', h⟩ := I1.bind_returns _ _ _ h
    have e := Result.ok_injective h
    have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
    subst e1
    exact qm31_sample_canon27 val _ hq'

theorem semantic_scalar_canon27 {H : Type} (dg : aspis_core.digest.Digest32 H) (bytes : alloc.vec.Vec U8)
    (tr : r1_wire.SemanticTranscript H) (row : U8) (payload : Slice U8) (q : aspis_core.field.QM31)
    (bytes' : alloc.vec.Vec U8) (tr' : r1_wire.SemanticTranscript H)
    (h : host_semantic.semantic_scalar dg bytes tr row payload = ok (core.result.Result.Ok q, bytes', tr')) :
    CanonQM31 q := by
  unfold host_semantic.semantic_scalar at h
  bn r hr
  tryc r val
  obtain ⟨⟨r1, tr1⟩, hs1, h⟩ := I1.bind_returns _ _ _ h
  tryc r1 val1
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
  subst e1
  exact semantic_ok_canon27 dg _ _ _ _ _ hs1

#print axioms semantic_ok_canon27
#print axioms semantic_scalar_canon27
end I3
