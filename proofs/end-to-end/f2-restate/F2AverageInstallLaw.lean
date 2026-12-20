import F2AverageLiveFinal

/-! The canonical builder at the actual joint law, with no receipt or
recipe predicate. On chronological outputs the very same auxiliary
function is obtained directly from the issued pairs. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open Classical F2Night F2Morning Native HonestCall ManySpend
open F2Fac F2Law F2Keyed F2WitnessIdeal F2Reduction WitnessHardnessN1
open ManySpend.Multi (CompiledPayment compiledRows)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.SpendRelation (Wspend)
open AspisRRFastDec
open Aeneas.Std PTOP.R2L
attribute [local irreducible] scheduleTraceKey drawLaw Finset.univ

variable {I A J : Type} (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (u : Fin (2^20)) (extra : I → A)

def view (i : I) := (canonical sched hn u i,extra i)

theorem supported (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
    I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled)
    (adv : WalletBuilderAux dom b.calls A → Inter Query AspisRR.Public J)
    (ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))) :
    let L := F2Keyed.Law.sigmaD Phi (drawLaw sched rest b dom pi coins)
    let key := fun i => scheduleTraceKey sched hn i u
    let aux := walletBuilderAux sched dom b.calls (view sched hn u extra)
    let D := (preparedWalletBuilder (fun a => a.1.1) adv ext).rd
    (KeyUniformIndep L (fun w => key w.1) aux ↔
      KeyUniformIndep Phi key (view sched hn u extra)) ∧
    (∀ a pk nf F, IdealKeyRecovery.qs F (D.pre a pk nf) = []) ∧
    (∀ w ∈ L.weights.map Prod.fst, answer (routed (sched w.1) (hn w.1)) =
      D.ans (aux w) (D.table (aux w) (key w.1))) := by
  intro L key aux D
  refine ⟨drawLaw_walletView_unif_iff Phi sched rest b dom pi coins key _,fun _ _ _ _ => rfl,?_⟩
  intro w hw
  have hi := (joint_support Phi (drawLaw sched rest b dom pi coins) w hw).1
  exact congrArg answer (traceMask_scheduleTrace_render sched hn w.1 u (hc w.1 hi)).symm

theorem no_discrepancy (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
    I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    let L := F2Keyed.Law.sigmaD Phi (drawLaw sched rest b dom pi coins)
    let B := Provider.bad sched hn (canonical sched hn)
    Phi.mass B = 0 ∧ L.mass (fun w => B w.1) = 0 := by
  intro L B
  have hz : Phi.mass B = 0 := by
    apply Eq.trans (HonestCall.Rev2.mass_congr_support Phi B (fun _ => False) ?_)
    · exact AspisRR.RealHidden.mass_zero _ _ (fun _ h => h)
    rintro i hi
    refine ⟨?_,False.elim⟩
    rintro ⟨j,h⟩
    exact (Routing.mismatch_iff _ _ _ _).mp h
      (congrArg answer (traceMask_scheduleTrace_render sched hn i j (hc i hi)).symm)
  exact ⟨hz,(sigmaD_tape_mass Phi (drawLaw sched rest b dom pi coins) B).trans hz⟩

theorem native_draw (H : I → List U8 → DeliveryDigest)
    (ctrl : Policy) (choose : Propose) (n : Nat) (hist : List Receipt) (raw : I → Tape n)
    (fb : Fin (2^20) → PreparedWalletPlan) :
    let v := fun i => output (H i) ctrl choose n hist (raw i)
    let cs := fun i => rows (v i)
    let rr := fun i => tag (v i)
    ∀ (pos : ∀ i, 0 < (cs i).length)
      (tail : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (cs i))))
      (_hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (cs i).length,
        I3.CompileReturn32 (cs i)[j].payment (cs i)[j].compiled),
    let L := F2Keyed.Law.sigmaD Phi (drawLaw cs tail b dom pi coins)
    let p := plans cs pos H rr fb
    let a := walletBuilderAux cs dom b.calls (fun i => (p u i,extra i))
    a = walletBuilderAux cs dom b.calls (view cs pos u extra) ∧
      L.mass (fun w => Provider.bad cs pos p w.1) = 0 := by
  intro v cs rr pos tail hc L p a
  have eq : p = canonical cs pos := ((chronological Phi H ctrl choose n hist raw fb).2 pos).1
  unfold a
  rw [eq]
  exact ⟨rfl,(no_discrepancy Phi cs pos tail b dom pi coins hc).2⟩

#print axioms supported
#print axioms no_discrepancy
#print axioms native_draw
end AspisE2E.F2Average.Live
