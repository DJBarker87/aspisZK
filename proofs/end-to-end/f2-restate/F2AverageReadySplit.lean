import F2AverageReadyMass

/-! Separate linked missing rows, missing rows outside the native trace,
and the remaining recipe failures. No independence of these events. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Morning F2Night Routing WitnessHardnessN1 HonestCall ManySpend.FiniteLaw
open ManySpend.Multi (CompiledPayment)
open PTOP.T1AssemblyPivot (indicator)
open Aeneas.Std

theorem exact_split {Ω : Type} (L : Law Ω) (E B M K D : Ω → Prop)
    (h : ∀ w, M w → B w) (hk : ∀ w, K w → M w ∧ D w) :
    L.mass (fun w => E w ∧ B w) =
      L.mass D - L.mass (fun w => D w ∧ ¬ (E w ∧ K w)) +
      L.mass (fun w => E w ∧ M w ∧ ¬ K w) +
      L.mass (fun w => E w ∧ B w ∧ ¬ M w) := by
  have eq := balance L E B M K h
  have ek := balance L E K K D (fun _ a => a)
  have z1 : L.mass (fun w => E w ∧ K w ∧ ¬ D w) = 0 :=
    AspisRR.RealHidden.mass_zero _ _ (fun w he => he.2.2 (hk w he.2.1).2)
  have z2 : L.mass (fun w => E w ∧ K w ∧ ¬ K w) = 0 :=
    AspisRR.RealHidden.mass_zero _ _ (fun w he => he.2.2 he.2.1)
  have ez : L.mass K - L.mass (fun w => K w ∧ ¬ (E w ∧ M w)) =
      L.mass (fun w => E w ∧ K w) := by
    rw [sub_eq_iff_eq_add]
    simp only [mass_expectation,← expectation_add]
    apply congrArg (expectation L)
    funext w
    by_cases e : K w
    · by_cases f : E w <;> simp [indicator,e,f,(hk w e).1]
    · simp [indicator,e]
  rw [ez,ek,z1,z2,add_zero,add_zero] at eq
  exact eq

variable (cs : List CompiledPayment) (hn : 0 < cs.length)
    (rows : Fin cs.length → ScheduleRecipe) (H : List U8 → DeliveryDigest)
    (k : Key) (salts : List Key) (rs : List Receipt)

def matchedFailure := ∃ j, (delivery H k (rows j)).2 = none ∧
  ∃ r ∈ rs, linked k (rows j) r

theorem matched_failure (c : Policy) (n : Nat) (hist : List Receipt) (x : Tape n)
    (h : matchedFailure cs rows H k (receipts (controller c) n hist x)) :
    prepared cs hn rows H k salts = none ∧ refused c n hist x := by
  obtain ⟨j,hj,hl⟩ := h
  exact ⟨(failed_iff cs hn rows H k salts).mpr ⟨j,hj⟩,
    linked_refusal H k (rows j) c n hist x hj hl⟩

theorem unmatched_failure (h : prepared cs hn rows H k salts = none)
    (hm : ¬ matchedFailure cs rows H k rs) :
    ∃ j, (delivery H k (rows j)).2 = none ∧ ∀ r ∈ rs, ¬ linked k (rows j) r := by
  obtain ⟨j,hj⟩ := (failed_iff cs hn rows H k salts).mp h
  exact ⟨j,hj,fun r hr he => hm ⟨j,hj,r,hr,he⟩⟩

#print axioms exact_split
#print axioms matched_failure
#print axioms unmatched_failure
end AspisE2E.F2Average.Native
