import F2AverageProviderSeal
import F2AverageProviderFinal

/-! Compare against the whole already generated receipt log. Membership
is sufficient for replay of public bytes. It need not identify the source
invocation that originally encrypted those bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Provider
open Classical F2Night F2Morning Native Aeneas.Std PTOP.R2L HonestCall
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFinalM2 (tableLawExp)
open F2Keyed ManySpend.FiniteLaw

def covered (H : List U8 → DeliveryDigest) (c : CompiledPayment) (log : List Receipt) :=
  ∃ j : Nat, attached H c log[j]?

theorem covered_iff (H : List U8 → DeliveryDigest) (c : CompiledPayment) (log : List Receipt) :
    covered H c log ↔ ∃ r ∈ log, attached H c (some r) := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨r,_,_,he,_⟩ := h.2.2
    exact ⟨r,List.mem_of_getElem? he,he ▸ h⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    exact ⟨j,by rw [hj]; exact h⟩

def position (H : List U8 → DeliveryDigest) (c : CompiledPayment) (log : List Receipt) :=
  if h : covered H c log then Classical.choose h else 0

variable {I : Type} (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (H : I → List U8 → DeliveryDigest)
    (ctrl : Policy) (n : Nat) (hist : List Receipt) (raw : I → Tape n)

def bank (i : I) (j : Fin (sched i).length) : Record (sched i)[j] :=
  let c := (sched i)[j]
  let log := receipts (controller ctrl) n hist (raw i)
  chooseRecord c (replay (H i) log[position (H i) c log]?)

def gap (i : I) := ∃ j : Fin (sched i).length, ¬ covered (H i) (sched i)[j]
    (receipts (controller ctrl) n hist (raw i))

theorem log_bound :
    Phi.mass (failed sched (bank sched H ctrl n hist raw)) ≤
      Phi.mass (gap sched H ctrl n hist raw) := by
  apply AspisRR.RealDelivered.mass_mono_support
  rintro i _ ⟨j,hj⟩
  refine ⟨j,fun h => ?_⟩
  let log := receipts (controller ctrl) n hist (raw i)
  have he : attached (H i) (sched i)[j] log[position (H i) (sched i)[j] log]? := by
    rw [position,dite_eq_left h]
    exact Classical.choose_spec h
  exact replay_good (H i) (sched i)[j] ctrl n hist (raw i) _ he hj

theorem before_admission {Err : Type} (prep : HonestCall.Law (Except Err I))
    (weight : ℚ) (hw : 0 ≤ weight)
    (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      weight * tableLawExp Phi g)
    (fb : Fin (2^20) → PreparedWalletPlan)
    (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    let rs := bank sched H ctrl n hist raw
    let test : Except Err I → Prop := fun out => match out with
      | .ok i => gap sched H ctrl n hist raw i
      | .error _ => False
    weight * Phi.mass (bad sched hn (candidate sched hn rs fb)) ≤ prep.mass test := by
  intro rs test
  have ha := admit_mass Phi prep weight hReady test
  have hz : prep.mass (abortPart test) = 0 := by
    apply AspisRR.RealHidden.mass_zero
    intro out h
    cases out <;> exact h
  rw [ha,hz,zero_add]
  exact mul_le_mul_of_nonneg_left ((candidate_bound Phi sched hn rs fb hc).trans
    (log_bound Phi sched H ctrl n hist raw)) hw

#print axioms covered_iff
#print axioms log_bound
#print axioms before_admission
end AspisE2E.F2Average.Provider
