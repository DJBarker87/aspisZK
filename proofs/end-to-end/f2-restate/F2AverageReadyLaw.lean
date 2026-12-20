import F2AverageReadySplit

/-! The exact excess term of wallet_charge on the original draw law.
The supplied raw projection is not assumed to be product distributed
or to explain every delivery. Both discrepancies stay visible. -/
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

theorem wallet_stopped {I : Type} (A J : Fin (2^20) → Type)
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
      let Z := cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA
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
      L.mass (fun w => E w ∧ B w) = loss ∧
      L.mass Z ≤ ((2^20:Nat):ℚ)*((leaves m d:ℚ)/p8) + loss ∧
      (∀ w, M w → ¬ K w → ∃ u, focus w u ∧ ∃ j,
        (Routing.delivery (H w.1) (key w u) (rows u w.1 j)).2 = none ∧
        ∀ r ∈ receipts (controller c) n hist (raw w.1), ¬ linked (key w u) (rows u w.1 j) r) ∧
      (∀ w, B w → ¬ M w → ∃ u, focus w u ∧
        let S := (D u).ans (aux u w) ((D u).table (aux u w) (key w u))
        ∃ q, Sum.inr (q,S q) ∈ path S (adv u (aux u w)) ∧
          ¬ validAt (sched w.1) (hn w.1) (rows u w.1) (H w.1) (key w u)
            (salts u w.1) q.2.note) := by
  intro Ω L key tbl view aux D obs R QA m d hOuter hReal Z E focus B M K X unused unmatched ready loss
  have eq : L.mass (fun w => E w ∧ B w) = loss := by
    have hm (w : Ω) (h : M w) : B w := by
      obtain ⟨u,hf,_⟩ := h
      exact ⟨u,hf⟩
    have hk (w : Ω) (h : K w) : M w ∧ X w := by
      obtain ⟨u,hf,hl⟩ := h
      obtain ⟨hp,hr⟩ := matched_failure _ (hn w.1) (rows u w.1) (H w.1) (key w u)
        (salts u w.1) c n hist (raw w.1) hl
      exact ⟨⟨u,hf,hp⟩,hr⟩
    rw [exact_split L E B M K X hm hk]
    have ex : L.mass X = _ := sigma_refusal Phi fill c n hist raw
      (drawLaw sched rest b dom pi coins)
    rw [ex]
  have hw := wallet_charge A J Phi sched hn rest b dom pi coins salts extra fallback rows H
    adv ext obs R QA m d hOuter hReal
  refine ⟨eq,hw.2.2.2.trans (add_le_add le_rfl eq.le),?_,?_⟩
  · rintro w ⟨u,hf,hm⟩ hk
    exact ⟨u,hf,unmatched_failure _ _ _ _ _ _ _ hm (fun h => hk ⟨u,hf,h⟩)⟩
  · rintro w ⟨u,hf⟩ hm
    refine ⟨u,hf,?_⟩
    obtain ⟨he,q,hq,hbad⟩ := hf
    exact ⟨q,hq,hbad.1.resolve_left (fun h => hm ⟨u,⟨he,q,hq,hbad⟩,h⟩)⟩

#print axioms wallet_stopped
end AspisE2E.F2Average.Routing
