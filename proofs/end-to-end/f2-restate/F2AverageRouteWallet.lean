import F2AverageRouteRecipe

/-! Specialize the divergence charge to the prepared wallet view on the
actual joint law. Only a reached row with a positive reply on at least
one side can incur the local preparation or recipe loss. -/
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

theorem wallet_charge {I : Type} (A J : Fin (2^20) → Type)
    (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length)
    (rest : ∀ i, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (b : HonestCall.Budget) (dom : Finset Bytes) (pi : Equiv.Perm State) (coins : Bank.Coins)
    (salts : Fin (2^20) → I → List Key) (extra : ∀ u, I → A u)
    (fallback : Fin (2^20) → PreparedWalletPlan)
    (rows : Fin (2^20) → ∀ i, Fin (sched i).length → ScheduleRecipe)
    (H : I → List U8 → DeliveryDigest)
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
      let Z := cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA
      let E := Routing.excess L key aux D tbl obs R QA (fun _ _ => Routing.reject) m d
      let B := fun w : Ω => ∃ u, firstKey (obs w).cands = key w u ∧
        let S := (D u).ans (aux u w) ((D u).table (aux u w) (key w u))
        ∃ q, Sum.inr (q,S q) ∈ path S (adv u (aux u w)) ∧
          failedAt (sched w.1) (hn w.1) (rows u w.1) (H w.1) (key w u)
            (salts u w.1) (fallback u) q
      (∀ u, KeyUniformIndep L (fun w => key w u) (aux u)) ∧
      (∀ u a pk nfs F, IdealKeyRecovery.qs F ((D u).pre a pk nfs) = []) ∧
      (∀ w, Z w → B w) ∧
      L.mass Z ≤ ((2^20:Nat):ℚ)*((leaves m d:ℚ)/p8) + L.mass (fun w => E w ∧ B w) := by
  intro Ω L key tbl view aux D obs R QA m d hOuter hReal Z E B
  have hu (u : Fin (2^20)) : KeyUniformIndep L (fun w => key w u) (aux u) :=
    (drawLaw_walletView_unif_iff Phi sched rest b dom pi coins
      (fun i => scheduleTraceKey sched hn i u) (view u)).mpr (hOuter u)
  have hb (w : Ω) (h : Z w) : B w := by
    unfold Z cutLoss at h
    obtain ⟨_,_,u,he,l,q,t,v,hq,_,hs,_⟩ := h
    refine ⟨u,he,q,?_,failed_of_diff _ _ _ _ _ _ _ _ hq⟩
    exact hs.symm ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
  refine ⟨hu,fun _ _ _ _ _ => rfl,hb,?_⟩
  apply (routed_charge L key aux D tbl obs R QA (fun _ _ => Routing.reject) m d hReal hu).trans
  apply add_le_add le_rfl
  apply AspisRR.RealDelivered.mass_mono_support
  intro w _ he
  have hz : Z w := by
    unfold Routing.excess at he
    exact he.1
  exact ⟨he,hb w hz⟩

#print axioms wallet_charge
end AspisE2E.F2Average.Routing
