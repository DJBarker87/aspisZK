import F2AverageRowWindow

/-! Charge the stopped terms together to the original outer law. The
discount keeps every schedule with harmless table differences. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical Aeneas.Std HonestCall ManySpend
open ManySpend.Multi (CompiledPayment compiledRows)
open F2Fac F2Morning F2Law F2Keyed F2WitnessIdeal F2Reduction WitnessHardnessN1
open F2Night (ScheduleRecipe DeliveryDigest)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.SpendRelation (Wspend)
open AspisRRFastDec
attribute [local irreducible] Finset.univ drawLaw scheduleTraceKey Routing.excess cutLoss

open AspisE2E.F2Average.Native

open ManySpend.FiniteLaw
open PTOP.T1AssemblyPivot (indicator)

theorem discount {Ω : Type} (L : HonestCall.Law Ω) (P Q : Ω → Prop)
    (h : ∀ w, P w → Q w) :
    L.mass P + L.mass (fun w => Q w ∧ ¬ P w) = L.mass Q := by
  simp only [mass_expectation,← expectation_add]
  apply congrArg (expectation L)
  funext w
  by_cases hp : P w
  · simp [indicator,hp,h w hp]
  · simp [indicator,hp]

theorem wallet_window {I : Type} (A J : Fin (2^20) → Type)
    (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (salts : Fin (2^20) → I → List Key) (extra : ∀ u, I → A u)
    (fallback : Fin (2^20) → PreparedWalletPlan)
    (rows : Fin (2^20) → ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest)
    (fill : HonestCall.Law RawFillCell) (c : Policy) (n : Nat)
    (hist : List Receipt) (raw : I → Native.Tape n)
    (adv : ∀ u, WalletBuilderAux dom b.calls (A u) → Tree (J u))
    (ext : ∀ u, J u × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))) :
    let Ω := Σ i, TapeDraw sched i
    let L := F2Keyed.Law.sigmaD Phi (drawLaw sched rest b dom pi coins)
    let key := fun w : Ω => scheduleTraceKey sched hn w.1
    let tbl := fun w : Ω => routed (sched w.1) (hn w.1)
    let view := fun u => prepareWalletTapeView sched hn (rows u) H
      (fun i => scheduleTraceKey sched hn i u) (salts u) (extra u) (fallback u)
    let aux := fun u => walletBuilderAux sched dom b.calls (view u)
    let D := fun u => (preparedWalletBuilder (fun a => a.1.1) (adv u) (ext u)).rd
    ∀ (obs : Ω → Observation) (R : Ω → Prop) (QA m d : Nat)
      (_hOuter : ∀ u, KeyUniformIndep Phi (fun i => scheduleTraceKey sched hn i u) (view u))
      (_hReal : ∀ u, ∀ w ∈ L.weights.map Prod.fst, (obs w).cands =
        (D u).realCands (aux u w) (answer (tbl w))),
      let _Z := cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA
      let E := Routing.excess L key aux D tbl obs R QA (fun _ _ => Routing.reject) m d
      let focus := fun (w : Ω) (u : Fin (2^20)) => firstKey (obs w).cands = key w u ∧
        let S := (D u).ans (aux u w) ((D u).table (aux u w) (key w u))
        ∃ q, Sum.inr (q,S q) ∈ path S (adv u (aux u w)) ∧
          failedAt (sched w.1) (hn w.1) (rows u w.1) (H w.1) (key w u)
            (salts u w.1) (fallback u) q
      let B := fun w => ∃ u, focus w u
      let M := fun w : Ω => ∃ u, focus w u ∧
        prepared (sched w.1) (hn w.1) (rows u w.1) (H w.1) (key w u) (salts u w.1) = none
      let K := fun w : Ω => ∃ u, focus w u ∧
        matchedFailure (sched w.1) (rows u w.1) (H w.1) (key w u)
          (receipts (controller c) n hist (raw w.1))
      let X := fun w : Ω => refused c n hist (raw w.1)
      let unused := L.mass (fun w => X w ∧ ¬ (E w ∧ K w))
      let unmatched := L.mass (fun w => E w ∧ M w ∧ ¬ K w)
      let ready := L.mass (fun w => E w ∧ B w ∧ ¬ M w)
      let loss := 1 - (entropyCampaignLaw fill 2 (controller c) n hist).mass clean +
        Native.delta Phi fill c n hist raw - unused + unmatched + ready

      let bad := fun i => ∃ u, mismatch (sched i) (hn i) ((view u i).1)
        (scheduleTraceKey sched hn i u)
      loss + L.mass (fun w => bad w.1 ∧ ¬ E w) = Phi.mass bad ∧
      loss ≤ Phi.mass bad := by
  intro Ω L key tbl view aux D obs R QA m d hOuter hReal Z E focus B M K X unused unmatched ready loss bad
  have hw := wallet_stopped A J Phi sched hn rest b dom pi coins salts extra fallback rows H
    fill c n hist raw adv ext obs R QA m d hOuter hReal
  have hj := wallet_charge A J Phi sched hn rest b dom pi coins salts extra fallback rows H
    adv ext obs R QA m d hOuter hReal
  have hl : L.mass E = loss := by
    refine Eq.trans ?_ hw.1
    apply HonestCall.Rev2.mass_congr_support
    intro w _
    refine ⟨fun he => ⟨he,hj.2.2.1 w ?_⟩,And.left⟩
    change E w at he
    unfold E Routing.excess at he
    exact he.1
  have hb (w : Ω) (he : E w) : bad w.1 := by
    change E w at he
    unfold E Routing.excess at he
    have hz := he.1
    unfold cutLoss at hz
    obtain ⟨_,_,u,_,_,q,_,_,hq,_⟩ := hz
    exact ⟨u,(mismatch_iff _ _ _ _).mpr (fun heq => hq (congrFun heq q))⟩
  have ht : L.mass (fun w => bad w.1) = Phi.mass bad :=
    sigmaD_tape_mass Phi (drawLaw sched rest b dom pi coins) bad
  rw [← hl,← ht]
  exact ⟨discount L E _ hb,AspisRR.RealDelivered.mass_mono_support L _ _ (fun w _ => hb w)⟩

#print axioms discount
#print axioms wallet_window
end AspisE2E.F2Average.Routing
