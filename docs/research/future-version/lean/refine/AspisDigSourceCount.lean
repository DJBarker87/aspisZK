import AspisDigCallCount
import AspisDigQueriesSource
import AspisDigSemantic

/-! Budgets for the existing bind-by-bind emitted transcript reifications.
No successful-sampler or accepted-proof hypothesis is used. These are local
source-helper costs, not a cost theorem for verify_hooked. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CallCount
open Aeneas Aeneas.Std AspisX1

theorem within_mono {A : Type} (p : DigCode A) (n m : Nat)
    (h : n ≤ m) (hp : Within n p) : Within m p := by
  induction p generalizing n m with
  | done a => simp only [Within]
  | fail e => simp only [Within]
  | div => simp only [Within]
  | call ps next ih =>
    cases n with
    | zero => exact False.elim hp
    | succ n =>
      cases m with
      | zero => omega
      | succ m => exact fun b => ih b n m (by omega) (hp b)

theorem within_bind {A B : Type} (p : DigCode A) (f : A → DigCode B)
    (n m : Nat) (hp : Within n p) (hf : ∀ a, Within m (f a)) :
    Within (n+m) (p.bind f) := by
  induction p generalizing n with
  | done a => exact within_mono _ m (n+m) (by omega) (hf a)
  | fail e => simp only [DigCode.bind, Within]
  | div => simp only [DigCode.bind, Within]
  | call ps next ih =>
    cases n with
    | zero => exact False.elim hp
    | succ n =>
      rw [Nat.succ_add]
      change ∀ b, Within (n+m) ((next b).bind f)
      exact fun b => ih b n (hp b)

theorem within_ofResult {A : Type} (r : Result A) : Within 0 (DigCode.ofResult r) := by
  unfold DigCode.ofResult
  cases r.match with
  | ok a => trivial
  | div => simp only [Within]
  | vis i k => cases i; trivial

/-- The source byte methods have budgets 1,3,0,1 respectively. -/
theorem byte_method_budgets (self : Transcript.T) (row : U8) (payload : Slice U8)
    (state : DigestBytes) (variant : Transcript.Variant) :
    Within 1 (Transcript.absorb self row payload) ∧
    Within 3 (Transcript.block self row payload) ∧
    Within 0 (Transcript.resume state) ∧
    Within 1 (Transcript.start state variant) := by
  simp only [Transcript.absorb, Transcript.block, Transcript.resume, Transcript.start,
    DigCode.bind, Within]
  exact ⟨fun _ => trivial, fun _ _ _ => trivial, trivial, fun _ => trivial⟩

/-- Includes sampler failure or abort after the three hashes. -/
theorem scalar_budgets (self : Transcript.T) (row : U8) (payload : Slice U8)
    (nonzero : Bool) :
    Within 3 (Transcript.scalar_k self row payload) ∧
    Within 3 (Transcript.scalar self row payload nonzero) := by
  have hb : Within 3 (Transcript.block self row payload) :=
    (byte_method_budgets self row payload self.state .S1).2.1
  constructor
  · exact within_bind _ _ 3 0 hb (fun _ => within_ofResult _)
  · exact within_bind _ _ 3 0 hb (fun _ => within_ofResult _)

/-- Uses an equality of call syntax, queries_eq_chain, rather than a value
or query-membership equation. Includes bounded-draw rejection after the calls. -/
theorem queries_budget (self : Transcript.T) (row : U8) (payload : Slice U8) :
    Within 17 (Transcript.queries self row payload) := by
  rw [Transcript.queries_eq_chain]
  simp only [Transcript.queriesChain, Transcript.absorb, DigCode.bind, Within]
  intros
  exact within_ofResult _

/-- An out-of-order semantic row spends zero; an in-order row spends three. -/
theorem semantic_budget (self : SemanticTranscript.T) (row : U8) (framed : Slice U8) :
    Within 3 (SemanticTranscript.sample_block_validated self row framed) := by
  unfold SemanticTranscript.sample_block_validated
  split
  · trivial
  · exact fun _ _ _ => trivial

/-- Unconditional local trace bounds, for arbitrary bytes and oracle answers. -/
theorem source_sampler_counts (H : Oracle) (self : Transcript.T) (row : U8)
    (payload : Slice U8) (nonzero : Bool) :
    (DigCode.trace H (Transcript.scalar_k self row payload)).length ≤ 3 ∧
    (DigCode.trace H (Transcript.scalar self row payload nonzero)).length ≤ 3 ∧
    (DigCode.trace H (Transcript.queries self row payload)).length ≤ 17 := by
  exact ⟨within_trace _ _ (scalar_budgets self row payload nonzero).1 H,
    within_trace _ _ (scalar_budgets self row payload nonzero).2 H,
    within_trace _ _ (queries_budget self row payload) H⟩

#print axioms within_mono
#print axioms within_bind
#print axioms within_ofResult
#print axioms byte_method_budgets
#print axioms scalar_budgets
#print axioms queries_budget
#print axioms semantic_budget
#print axioms source_sampler_counts
end AspisRefine.CallCount
