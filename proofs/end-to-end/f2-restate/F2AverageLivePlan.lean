import F2AverageLivePublic

/-! Public discrepancy is confined to an absent issued pair. On the
chronological projection every slot view is the canonical trace mask. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open Classical F2Night F2Morning Native HonestCall ManySpend.FiniteLaw
open Aeneas.Std PTOP.R2L F2Fac WitnessHardnessN1
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFinalM2 (tableLawExp)
attribute [local irreducible] scheduleTraceKey

variable {I : Type} (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (H : I → List U8 → DeliveryDigest)
    (ctrl : Policy) (choose : Propose) (n : Nat) (hist : List Receipt) (raw : I → Tape n)
    (r : ∀ i, Fin (sched i).length → Receipt) (fb : Fin (2^20) → PreparedWalletPlan)

def plans (u : Fin (2^20)) (i : I) :=
  rebound (H i) (sched i) (hn i) (r i) (scheduleTraceKey sched hn i u) (fb u)

def missing (i : I) := ∃ j : Fin (sched i).length,
  ((sched i)[j],r i j) ∉ output (H i) ctrl choose n hist (raw i)

theorem charge (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
    I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    Phi.mass (Provider.bad sched hn (plans sched hn H r fb)) ≤
      Phi.mass (missing sched H ctrl choose n hist raw r) := by
  apply AspisRR.RealDelivered.mass_mono_support
  rintro i hi ⟨u,hu⟩
  by_contra h
  exact rebound_exact (H i) _ (hn i) (r i) _ (fb u)
    (walk ctrl choose n hist (List.ofFn (raw i))).1
    (fun j => Classical.byContradiction fun he => h ⟨j,he⟩) (hc i hi) hu

theorem ready_charge {Err : Type} (prep : HonestCall.Law (Except Err I))
    (weight : ℚ) (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      weight * tableLawExp Phi g) :
    prep.mass (onReady (missing sched H ctrl choose n hist raw r)) =
      weight * Phi.mass (missing sched H ctrl choose n hist raw r) := by
  let P := missing sched H ctrl choose n hist raw r
  have ha := admit_mass Phi prep weight hReady (onReady P)
  have hz : prep.mass (abortPart (onReady P)) = 0 := by
    apply AspisRR.RealHidden.mass_zero
    intro out h
    cases out <;> exact h
  rw [ha,hz,zero_add]
  rfl

def canonical (u : Fin (2^20)) (i : I) : PreparedWalletPlan :=
  ⟨traceMaskSalts (sched i),mask (sched i) (hn i)
    (traceMaskIndex (sched i) (scheduleTraceKey sched hn i u))⟩

theorem chronological :
    let v := fun i => output (H i) ctrl choose n hist (raw i)
    let cs := fun i => rows (v i)
    let rr := fun i => tag (v i)
    Phi.mass (missing cs H ctrl choose n hist raw rr) = 0 ∧
    ∀ hn' : ∀ i, 0 < (cs i).length,
      plans cs hn' H rr fb = canonical cs hn' ∧
      ∀ (u : Fin (2^20)) {A : Type} (extra : I → A),
        KeyUniformIndep Phi (fun i => scheduleTraceKey cs hn' i u)
            (fun i => (plans cs hn' H rr fb u i,extra i)) ↔
          KeyUniformIndep Phi (fun i => scheduleTraceKey cs hn' i u)
            (fun i => (canonical cs hn' u i,extra i)) := by
  intro v cs rr
  constructor
  · apply AspisRR.RealHidden.mass_zero
    rintro i ⟨j,h⟩
    exact h (paired (v i) j)
  intro hn'
  have eq : plans cs hn' H rr fb = canonical cs hn' := by
    funext u i
    exact rebound_eq _ _ _ _ _ _ (walk ctrl choose n hist (List.ofFn (raw i))).1 (paired (v i))
  exact ⟨eq,by rw [eq]; intros; rfl⟩

#print axioms charge
#print axioms ready_charge
#print axioms chronological
end AspisE2E.F2Average.Live
