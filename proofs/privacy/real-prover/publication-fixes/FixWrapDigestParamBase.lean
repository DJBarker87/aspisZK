import Aeneas
import ProverAspis.Types
import ProverAspis.Funs

/-!
# FixWrapDigestParamBase — Monad/Loop Congruence & `Digest32` Structure Lifts

Pure generic helpers for proving unconditional `Digest32` parametricity on
`ProverAspis.prover.prove_masked_attempt_timed_with_digest`. Zero axioms, zero sorry.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.FixWrap

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result ControlFlow ProverAspis

/-! ## 1. `mapRes` Monad Helpers -/

def mapRes {α β : Type} (f : α → β) (r : Result α) : Result β :=
  Aeneas.Std.bind r (fun a => Result.ok (f a))

@[simp] theorem mapRes_ok {α β : Type} (f : α → β) (a : α) :
    mapRes f (Result.ok a) = Result.ok (f a) :=
  Aeneas.Std.bind_ok a (fun x => Result.ok (f x))

@[simp] theorem mapRes_fail {α β : Type} (f : α → β) (e : Error) :
    mapRes f (Result.fail e) = Result.fail e :=
  Aeneas.Std.bind_fail e (fun x => Result.ok (f x))

@[simp] theorem mapRes_div {α β : Type} (f : α → β) :
    mapRes f Result.div = Result.div :=
  Aeneas.Std.bind_div (fun x => Result.ok (f x))

@[simp] theorem mapRes_vis {α β : Type} (f : α → β) (e k) :
    mapRes f (Result.vis e k) = Result.vis e (fun o => mapRes f (k o)) :=
  Aeneas.Std.bind_vis e k (fun x => Result.ok (f x))

@[simp] theorem mapRes_id {α : Type} (r : Result α) :
    mapRes id r = r :=
  Aeneas.Std.bind_pure r

@[simp] theorem mapRes_id' {α : Type} (r : Result α) :
    mapRes (fun x => x) r = r :=
  Aeneas.Std.bind_pure r

theorem mapRes_comp {α β γ : Type} (g : β → γ) (f : α → β) (r : Result α) :
    mapRes g (mapRes f r) = mapRes (fun a => g (f a)) r := by
  unfold mapRes
  rw [Aeneas.Std.bind_assoc]
  congr 1; funext a
  exact Aeneas.Std.bind_ok (f a) _

theorem mapRes_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapRes f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun a => mapRes f (k a)) :=
  Aeneas.Std.bind_assoc r k (fun b => Result.ok (f b))

theorem bind_mapRes {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    Aeneas.Std.bind (mapRes f r) k = Aeneas.Std.bind r (fun a => k (f a)) := by
  unfold mapRes
  rw [Aeneas.Std.bind_assoc]
  congr 1; funext a
  exact Aeneas.Std.bind_ok (f a) k

theorem mapRes_bind_tc {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapRes f (r >>= k) = r >>= (fun a => mapRes f (k a)) := by
  rw [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_tc_eq]
  exact mapRes_bind f r k

theorem bind_tc_mapRes {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    (mapRes f r >>= k) = r >>= (fun a => k (f a)) := by
  rw [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_tc_eq]
  exact bind_mapRes f r k

theorem mapRes_mono {α β : Type} (f : α → β) {r₁ r₂ : Result α}
    (h : Lean.Order.PartialOrder.rel r₁ r₂) :
    Lean.Order.PartialOrder.rel (mapRes f r₁) (mapRes f r₂) :=
  Aeneas.Std.bind_mono (fun x => x) (fun _ a => Result.ok (f a))
    (fun _ _ hxy => hxy)
    (fun _ => fun _ _ _ => Lean.Order.PartialOrder.rel_refl)
    r₁ r₂ h

theorem bind_mono_k {α β : Type} (r : Result α) {k₁ k₂ : α → Result β}
    (hk : ∀ a, Lean.Order.PartialOrder.rel (k₁ a) (k₂ a)) :
    Lean.Order.PartialOrder.rel (Aeneas.Std.bind r k₁) (Aeneas.Std.bind r k₂) :=
  Aeneas.Std.bind_mono (fun (_ : α → Result β) => r) (fun (f : α → Result β) a => f a)
    (fun _ _ _ => Lean.Order.PartialOrder.rel_refl)
    (fun _ _ h => h) k₁ k₂ hk

/-! ## 2. Flat-Domain Characterization of `Result` & `loop` Congruence -/

section FlatResult
unseal Result

private theorem result_le_iff {α : Type} (r₁ r₂ : Result α) :
    Lean.Order.PartialOrder.rel r₁ r₂ ↔ r₁ = Result.div ∨ r₁ = r₂ := by
  have hu := ITree.le_unfold (E := RustEffect) (R := α) r₁ r₂
  change Lean.Order.PartialOrder.rel (α := ITree RustEffect α) r₁ r₂ ↔ _
  rw [hu]
  constructor
  · rintro (hdiv | ⟨a, h1, h2⟩ | ⟨e, k1, k2, h1, h2, _⟩)
    · exact Or.inl hdiv
    · exact Or.inr (h1.trans h2.symm)
    · right
      have hk : k1 = k2 := by
        funext o
        cases e with
        | fail _ => cases o
      rw [h1, h2, hk]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · cases r₁ using Result.cases with
      | div => exact Or.inl rfl
      | ret a => exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
      | vis e k => exact Or.inr (Or.inr ⟨e, k, k, rfl, rfl, fun _ => Lean.Order.PartialOrder.rel_refl⟩)

private theorem result_cases3 {α : Type} (r : Result α) :
    r = Result.div ∨ (∃ a, r = Result.ok a) ∨ (∃ e, r = Result.fail e) := by
  cases r using Result.cases with
  | div => exact Or.inl rfl
  | ret a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | vis e k =>
    cases e with
    | fail err =>
      right; right; refine ⟨err, ?_⟩
      have hk : k = PEmpty.elim := by funext o; cases o
      rw [Result.fail_eq_vis, hk]

end FlatResult

theorem eq_mapRes_of_le {α β : Type} (fb : α → β) (gb : β → α)
    (L : Result β) (R : Result α)
    (h1 : Lean.Order.PartialOrder.rel L (mapRes fb R))
    (h2 : Lean.Order.PartialOrder.rel R (mapRes gb L)) :
    L = mapRes fb R := by
  rw [result_le_iff] at h1 h2
  rcases h1 with hLdiv | hEq
  · rw [hLdiv] at h2 ⊢
    rw [mapRes_div] at h2
    rcases h2 with hRdiv | hRdiv
    · rw [hRdiv, mapRes_div]
    · rw [hRdiv, mapRes_div]
  · exact hEq

def mapCF {α₁ α₂ β₁ β₂ : Type} (fa : α₁ → α₂) (fb : β₁ → β₂) :
    ControlFlow α₁ β₁ → ControlFlow α₂ β₂
  | .cont a => .cont (fa a)
  | .done b => .done (fb b)

theorem admissible_rel_right {α β : Type} [Lean.Order.CCPO β]
    (g : α → β) :
    Lean.Order.admissible (fun f : α → β => ∀ x, Lean.Order.PartialOrder.rel (f x) (g x)) := by
  intro c hc hle
  exact (Lean.Order.CCPO.csup_spec hc g).mpr (fun f hf => hle f hf)

theorem admissible_rel_comp {α₁ α₂ β : Type} [Lean.Order.CCPO β]
    (fa : α₂ → α₁) (g : α₂ → β) :
    Lean.Order.admissible (fun f : α₁ → β => ∀ x0, Lean.Order.PartialOrder.rel (f (fa x0)) (g x0)) := by
  apply Lean.Order.admissible_pi
  intro x0
  apply Lean.Order.admissible_apply (fun (_ : α₁) (r : β) => Lean.Order.PartialOrder.rel r (g x0)) (fa x0)
  intro c hc hle
  exact (Lean.Order.CCPO.csup_spec hc (g x0)).mpr (fun r hr => hle r hr)

theorem loop_map_congr {α₁ α₂ β₁ β₂ : Type}
    (body₁ : α₁ → Result (ControlFlow α₁ β₁))
    (body₂ : α₂ → Result (ControlFlow α₂ β₂))
    (fa : α₂ → α₁) (fb : β₂ → β₁) (gb : β₁ → β₂)
    (hinv : ∀ b, gb (fb b) = b)
    (hstep : ∀ x, body₁ (fa x) = mapRes (mapCF fa fb) (body₂ x))
    (x : α₂) :
    loop body₁ (fa x) = mapRes fb (loop body₂ x) := by
  apply eq_mapRes_of_le fb gb
  · have h1 : ∀ x0, Lean.Order.PartialOrder.rel (loop body₁ (fa x0)) (mapRes fb (loop body₂ x0)) := by
      refine loop.fixpoint_induct body₁
        (motive := fun f => ∀ x0, Lean.Order.PartialOrder.rel (f (fa x0)) (mapRes fb (loop body₂ x0)))
        (admissible_rel_comp fa (fun x0 => mapRes fb (loop body₂ x0))) ?_
      intro f ih x0
      dsimp only
      rw [hstep x0, bind_mapRes]
      conv_rhs => rw [loop]
      rw [mapRes_bind]
      apply bind_mono_k (body₂ x0)
      intro r
      cases r with
      | cont y => exact ih y
      | done z => simp [mapCF, mapRes_ok]; exact Lean.Order.PartialOrder.rel_refl
    exact h1 x
  · have h2 : ∀ x0, Lean.Order.PartialOrder.rel (loop body₂ x0) (mapRes gb (loop body₁ (fa x0))) := by
      refine loop.fixpoint_induct body₂
        (motive := fun g => ∀ x0, Lean.Order.PartialOrder.rel (g x0) (mapRes gb (loop body₁ (fa x0))))
        (admissible_rel_right (fun x0 => mapRes gb (loop body₁ (fa x0)))) ?_
      intro g ih x0
      dsimp only
      conv_rhs => rw [loop, hstep x0, bind_mapRes, mapRes_bind]
      apply bind_mono_k (body₂ x0)
      intro r
      cases r with
      | cont y => exact ih y
      | done z => simp [mapCF, mapRes_ok, hinv]; exact Lean.Order.PartialOrder.rel_refl
    exact h2 x

theorem loop_eq_congr {α β : Type}
    (body₁ body₂ : α → Result (ControlFlow α β))
    (hstep : ∀ x, body₁ x = body₂ x) (x : α) :
    loop body₁ x = loop body₂ x := by
  have hb : body₁ = body₂ := funext hstep
  rw [hb]

/-! ## 3. `Digest32` Structure Lifts (`Unit → H`) -/

def liftProf21 {H : Type} (h : H)
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander H :=
  { hash := h, seed := s.seed, counter := s.counter, block := s.block, word := s.word }

def forgetProf21 {H : Type}
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander H) :
    aspis_prover.state_only_entropy.Profile21SourceExpander Unit :=
  { hash := (), seed := s.seed, counter := s.counter, block := s.block, word := s.word }

@[simp] theorem forgetProf21_lift {H : Type} (h : H) (s) :
    forgetProf21 (liftProf21 h s) = s := by cases s; rfl

def liftSeedExp {H : Type} (h : H)
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander H :=
  { hash := h, seed := s.seed, counter := s.counter, block := s.block, word := s.word }

def forgetSeedExp {H : Type}
    (s : aspis_prover.state_only_hiding.SeedExpander H) :
    aspis_prover.state_only_hiding.SeedExpander Unit :=
  { hash := (), seed := s.seed, counter := s.counter, block := s.block, word := s.word }

@[simp] theorem forgetSeedExp_lift {H : Type} (h : H) (s) :
    forgetSeedExp (liftSeedExp h s) = s := by cases s; rfl

def liftTranscript {H : Type} (h : H) (s : transcript.Transcript Unit) :
    transcript.Transcript H :=
  { state := s.state, hash := h }

def forgetTranscript {H : Type} (s : transcript.Transcript H) :
    transcript.Transcript Unit :=
  { state := s.state, hash := () }

@[simp] theorem forgetTranscript_lift {H : Type} (h : H) (s) :
    forgetTranscript (liftTranscript h s) = s := by cases s; rfl

def liftSemTranscript {H : Type} (h : H) (s : r1_wire.SemanticTranscript Unit) :
    r1_wire.SemanticTranscript H :=
  { state := s.state, hash := h, next_row := s.next_row }

def forgetSemTranscript {H : Type} (s : r1_wire.SemanticTranscript H) :
    r1_wire.SemanticTranscript Unit :=
  { state := s.state, hash := (), next_row := s.next_row }

@[simp] theorem forgetSemTranscript_lift {H : Type} (h : H) (s) :
    forgetSemTranscript (liftSemTranscript h s) = s := by cases s; rfl

def liftBackend {H : Type} (h : H) (s : prover.Backend Unit) : prover.Backend H :=
  { hash := h, variant := s.variant, domain := s.domain, messages := s.messages,
    c1 := s.c1, c2 := s.c2, c1_salts := s.c1_salts, c2_salts := s.c2_salts }

def forgetBackend {H : Type} (s : prover.Backend H) : prover.Backend Unit :=
  { hash := (), variant := s.variant, domain := s.domain, messages := s.messages,
    c1 := s.c1, c2 := s.c2, c1_salts := s.c1_salts, c2_salts := s.c2_salts }

@[simp] theorem forgetBackend_lift {H : Type} (h : H) (s) :
    forgetBackend (liftBackend h s) = s := by cases s; rfl

def liftBuiltSem {H : Type} (h : H) (s : host_semantic.BuiltSemantics Unit) :
    host_semantic.BuiltSemantics H :=
  { bytes := s.bytes, transcript := liftSemTranscript h s.transcript,
    challenges := s.challenges, alpha := s.alpha, state_before_z0 := s.state_before_z0,
    roots := s.roots, columns := s.columns, z := s.z }

def forgetBuiltSem {H : Type} (s : host_semantic.BuiltSemantics H) :
    host_semantic.BuiltSemantics Unit :=
  { bytes := s.bytes, transcript := forgetSemTranscript s.transcript,
    challenges := s.challenges, alpha := s.alpha, state_before_z0 := s.state_before_z0,
    roots := s.roots, columns := s.columns, z := s.z }

@[simp] theorem forgetBuiltSem_lift {H : Type} (h : H) (s) :
    forgetBuiltSem (liftBuiltSem h s) = s := by cases s; simp [liftBuiltSem, forgetBuiltSem]

end PTOP.R2L.FixWrap
