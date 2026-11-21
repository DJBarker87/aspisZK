import AspisRR102ReservedSampling

/-! Round 195, item 1 (generic part): the lazy mean of a FAMILY of programs.
`lazyMean_family_bound`: for a finite uniform index `τ`, programs `p τ`, tables
`tab τ` and scores `s τ`, if for EVERY complete oracle `H` the mean over `τ` of
the score of the complete evaluation is at most `ε`, then the mean over `τ` of
the lazy means is at most `ε`. This is the swap of the tape mean and the lazy
oracle for programs that depend on the tape (round 123's `mean_lazy_comm` is for
tape-independent programs). It is proved from a finite-address exact oracle law
(`lazy_exact_finite`): every program reads finitely many addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- The addresses a program can ask on any path. -/
def addrs : Program I A O → Finset I
  | .done _ => ∅
  | .ask i next => insert i (Finset.univ.biUnion fun a => addrs (next a))

/-- A finite oracle, read as a total oracle by a default answer off `F`. -/
def ext (F : Finset I) (d : A) (w : F → A) : I → A :=
  fun i => if h : i ∈ F then w ⟨i, h⟩ else d

theorem ext_update (F : Finset I) (d : A) (w : F → A) (c : F) (a : A) :
    ext F d (Function.update w c a) = Function.update (ext F d w) c.1 a := by
  funext j
  by_cases hj : j = c.1
  · subst hj
    simp only [ext, dif_pos c.2, Function.update_self]
  · simp only [ext, Function.update_of_ne hj]
    by_cases hF : j ∈ F
    · rw [dif_pos hF, dif_pos hF]
      have ne : (⟨j, hF⟩ : F) ≠ c := fun e => hj (congrArg Subtype.val e)
      rw [Function.update_of_ne ne]
    · rw [dif_neg hF, dif_neg hF]

theorem ext_at (F : Finset I) (d : A) (w : F → A) (c : F) : ext F d w c.1 = w c := by
  simp only [ext, dif_pos c.2]

/-- Exact oracle law on a finite address set: the lazy mean is the mean over the
finite oracle on `F` of the complete evaluation, for any table. -/
theorem lazy_exact_finite (F : Finset I) (d : A) (p : Program I A O)
    (sub : addrs p ⊆ F) (tab : Table I A) (f : View I A O → ℚ) :
    lazyMean p tab f = mean (fun w : F → A => f (eval (complete tab (ext F d w)) p)) := by
  induction p generalizing tab f with
  | done o =>
      change f ([], o) = mean (fun _ : F → A => f ([], o))
      exact (mean_const _).symm
  | ask i next ih =>
      have hi : i ∈ F := sub (by simp [addrs])
      have hnext : ∀ a, addrs (next a) ⊆ F := fun a x hx =>
        sub (by
          simp only [addrs, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact Or.inr ⟨a, hx⟩)
      cases ht : tab i with
      | some a =>
          rw [lazy_cached i next tab a ht, ih a (hnext a) tab _]
          apply mean_congr
          intro w
          simp only [eval, complete_cached tab (ext F d w) i a ht]
      | none =>
          rw [lazyMean, ht]
          have step : ∀ w : F → A,
              f (eval (complete tab (ext F d w)) (Program.ask i next)) =
                (fun w' : F → A => f ((i, w' ⟨i, hi⟩) ::
                  (eval (complete tab (ext F d w')) (next (w' ⟨i, hi⟩))).1,
                  (eval (complete tab (ext F d w')) (next (w' ⟨i, hi⟩))).2)) w := by
            intro w
            have e : complete tab (ext F d w) i = w ⟨i, hi⟩ := by
              rw [complete_missing tab _ i ht]; exact ext_at F d w ⟨i, hi⟩
            simp only [eval, e]
          rw [mean_congr step]
          rw [resample_cell (I := F) (A := A) ⟨i, hi⟩]
          apply mean_congr
          intro a
          rw [ih a (hnext a) (put tab i a) _]
          apply mean_congr
          intro w
          simp only [Function.update_self]
          rw [ext_update, ← complete_resample tab _ i a ht]

/-- Tape mean versus lazy oracle for a family of programs. -/
theorem lazyMean_family_bound {T : Type} [Fintype T] [Nonempty T]
    (p : T → Program I A O) (tab : T → Table I A) (s : T → View I A O → ℚ) (ε : ℚ)
    (hb : ∀ H : I → A, mean (fun τ => s τ (eval (complete (tab τ) H) (p τ))) ≤ ε) :
    mean (fun τ => lazyMean (p τ) (tab τ) (s τ)) ≤ ε := by
  let F : Finset I := Finset.univ.biUnion (fun τ => addrs (p τ))
  have sub : ∀ τ, addrs (p τ) ⊆ F := fun τ x hx => by
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨τ, hx⟩
  let d : A := Classical.arbitrary A
  have rewr : ∀ τ, lazyMean (p τ) (tab τ) (s τ) =
      mean (fun w : F → A => s τ (eval (complete (tab τ) (ext F d w)) (p τ))) :=
    fun τ => lazy_exact_finite F d (p τ) (sub τ) (tab τ) (s τ)
  rw [mean_congr rewr, mean_comm]
  calc mean (fun w : F → A => mean (fun τ =>
        s τ (eval (complete (tab τ) (ext F d w)) (p τ)))) ≤ mean (fun _ : F → A => ε) :=
      FS.mean_mono (fun w => hb (ext F d w))
    _ = ε := mean_const _

#print axioms lazy_exact_finite
#print axioms lazyMean_family_bound
end AspisRR.Round195
end
