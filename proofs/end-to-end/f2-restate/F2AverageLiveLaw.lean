import F2AverageLiveIssue

/-! The failure mass for an arbitrary supplied schedule. Charge a
missing association or a high pair slot once on the outer draw. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open Classical F2Morning F2Night Native HonestCall ManySpend.FiniteLaw
open Aeneas.Std PTOP.R2L
open ManySpend.Multi (CompiledPayment)
open ManySpend.RrFinalM2 (tableLawExp)

def rows (v : List Issued) := v.map Prod.fst

def tag (v : List Issued) (j : Fin (rows v).length) : Receipt :=
  v[j.val]'(by simpa only [rows,List.length_map] using j.isLt) |>.2

theorem paired (v : List Issued) (j : Fin (rows v).length) :
    ((rows v)[j],tag v j) ∈ v := by
  rcases j with ⟨i,hi⟩
  unfold rows at hi
  change ((v.map Prod.fst)[i]'hi, v[i]'(by simpa only [List.length_map] using hi) |>.2) ∈ v
  rw [List.getElem_map]
  exact List.getElem_mem (l := v) (n := i) (by simpa only [List.length_map] using hi)

variable {I : Type} (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (H : I → List U8 → DeliveryDigest)
    (ctrl : Policy) (choose : Propose) (n : Nat) (hist : List Receipt) (raw : I → Tape n)
    (r : ∀ i, Fin (sched i).length → Receipt)

def records (i : I) (j : Fin (sched i).length) : Provider.Record (sched i)[j] :=
  Provider.chooseRecord _ (Provider.replay (H i) (some (r i j)))

def lost (i : I) := ∃ j : Fin (sched i).length,
  ((sched i)[j],r i j) ∉ output (H i) ctrl choose n hist (raw i) ∨ high (sched i)[j]

theorem faults (i : I) (hf : Provider.failed sched (records sched H r) i) :
    lost sched H ctrl choose n hist raw r i := by
  obtain ⟨j,hj⟩ := hf
  refine ⟨j,or_iff_not_imp_left.mpr fun h => ?_⟩
  by_contra hi
  exact good (H i) ctrl choose n hist (raw i) _ _ (not_not.mp h) hi hj

theorem actual_output :
    let v := fun i => output (H i) ctrl choose n hist (raw i)
    let cs := fun i => rows (v i)
    let rr := fun i => tag (v i)
    Phi.mass (Provider.failed cs (records cs H rr)) ≤
      Phi.mass (fun i => ∃ c ∈ cs i, high c) := by
  intro v cs rr
  apply AspisRR.RealDelivered.mass_mono_support
  intro i _ hf
  obtain ⟨j,h⟩ := faults cs H ctrl choose n hist raw rr i hf
  exact ⟨_,List.getElem_mem j.isLt,h.resolve_left (fun he => he (paired (v i) j))⟩

def onReady {Err : Type} (P : I → Prop) : Except Err I → Prop
  | .error _ => False
  | .ok i => P i

theorem admission {Err : Type} (prep : HonestCall.Law (Except Err I))
    (weight : ℚ) (hw : 0 ≤ weight)
    (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      weight * tableLawExp Phi g)
    (fb : Fin (2^20) → PreparedWalletPlan)
    (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    let rs := records sched H r
    let P := lost sched H ctrl choose n hist raw r
    weight * Phi.mass (Provider.bad sched hn (Provider.candidate sched hn rs fb)) ≤
      weight * Phi.mass (Provider.failed sched rs) ∧
    weight * Phi.mass (Provider.failed sched rs) ≤ prep.mass (onReady P) := by
  intro rs P
  have ha := admit_mass Phi prep weight hReady (onReady P)
  have hz : prep.mass (abortPart (onReady P)) = 0 := by
    apply AspisRR.RealHidden.mass_zero
    intro out h
    cases out <;> exact h
  rw [ha,hz,zero_add]
  exact ⟨mul_le_mul_of_nonneg_left (Provider.candidate_bound Phi sched hn rs fb hc) hw,
    mul_le_mul_of_nonneg_left (AspisRR.RealDelivered.mass_mono_support Phi _ _
      (fun i _ => faults sched H ctrl choose n hist raw r i)) hw⟩

#print axioms paired
#print axioms faults
#print axioms actual_output
#print axioms admission
end AspisE2E.F2Average.Live
