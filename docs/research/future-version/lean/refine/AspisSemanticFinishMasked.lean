import AspisSemanticTerminalWide
import AspisSemanticFinishMaskSelection
import AspisSemanticVerifiedCarried
import AspisDigSemanticRoundsValues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.SemSource.terminalValue R0P.Mask.maskValue
  semanticPublic arrayAt absQM31
/-- Accepted finish arithmetic at its actual carried claim and extra arrays.
Canonical input domains are local reader obligations, not an endpoint premise. -/
theorem verify_finish_masked_model
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (H : Oracle) (pub : Semantic.EmittedPublic) (p : r1_wire.Prefix) (t : T)
    (c : aspis_core.state_only_prefix.r0.Challenges) (sem : r1_semantic.Verified Unit)
    (sp : SemanticPublic) (hp : r0.Public.semantic pub=.ok sp)
    (cc : ∀ r j, CanonQM31 (arrayAt (arrayAt sem.claims r) j))
    (ce : ∀ j, CanonQM31 (arrayAt sem.extra j))
    (ct : CanonQM31 c.theta) (cmu : CanonQM31 c.mu) (ceta : CanonQM31 c.eta)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j))
    (ca : CanonM31 sp.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 c.lambda c.chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 c.lambda) (absQM31 c.chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t c=.ok (.Ok sem)) :
    ∃ running t1,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,sem.alpha,t1)) ∧
      maskEmbed (absQM31 running)=
        R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 c.lambda)) (maskEmbed (absQM31 c.chi))
          (maskEmbed (absQM31 c.theta)) (maskEmbed (absQM31 c.mu)) (maskEmbed (absQM31 c.eta))
          (fun j => maskEmbed (absQM31 (arrayAt c.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j))) := by
  obtain ⟨running,alpha,t1,claims,terminal,a,m,row0,g,mask,vr,extra,etaT,sum,eg,masked,
    hr,hcl,ht,ha,hm,hrow,hg,hmask,hvr,he,hmul,hadd,hidx,hmasked,eqn⟩ :=
    verify_finish_arithmetic_source H pub p t c sem h
  obtain ⟨running',alpha',t1',claims',vr',extra',vr26,before,z0,z1,raw,c2,
    hr',hcl',hvr',he',_,_,_,_,ec,ee,_,_,ealpha,_,_⟩ := verify_finish_carried_fields H pub p t c sem h
  have ecl : claims'=claims := core.result.Result.Ok.inj (Result.ok_injective (hcl'.symm.trans hcl))
  have ec : sem.claims=claims := ec.trans ecl
  have evr : vr'=vr := core.result.Result.Ok.inj (Result.ok_injective (hvr'.symm.trans hvr))
  rw [evr] at he'
  have ex : extra'=extra := core.result.Result.Ok.inj (Result.ok_injective (he'.symm.trans he))
  have ee : sem.extra=extra := ee.trans ex
  have ers := core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hr))
  have eal : alpha'=alpha := (Prod.mk.inj (Prod.mk.inj ers).2).1
  rw [eal] at ealpha
  have cc' : ∀ r j, CanonQM31 (arrayAt (arrayAt claims r) j) := by
    rw [← ec]
    exact cc
  have ce' : ∀ j, CanonQM31 (arrayAt extra j) := by rw [← ee]; exact ce
  have cp : ∀ j, CanonQM31 (arrayAt alpha j) :=
    by simpa only [Relation.arrayAt,Semantic.arrayAt] using (semantic_rounds_values H p t t1 running alpha hr).1
  obtain ⟨cterm,eterm⟩ := terminal_qm31_wide_refines ContractMap ContractClone sp claims alpha c
    cc' cp ct ca cw SemBFact_public_digest_packed SemBFact_evaluate_with_selectors pub hp czc cmu terminal ht
  obtain ⟨a',ha',ea⟩ := finish_openings_read H claims
  have eaa : a'=a := Result.ok_injective (ha'.symm.trans ha)
  subst a'
  obtain ⟨m',hm',em⟩ := finish_mask_read H claims
  have emm : m'=m := Result.ok_injective (hm'.symm.trans hm)
  subst m'
  have e0 : row0=arrayAt claims ⟨0,by scalar_tac⟩ :=
    Result.ok_injective (hrow.symm.trans (array_index_at claims 0#usize (by scalar_tac)))
  subst row0
  have egv : g=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨27,by scalar_tac⟩ :=
    Result.ok_injective (hg.symm.trans (array_index_at _ 27#usize (by scalar_tac)))
  obtain ⟨mask',hmask',cmask,emask⟩ := state_only_selected_mask_value_refines a m g alpha
    (by intro j; rw [ea]; exact cc' _ _) (by intro j; rw [em]; exact cc' _ _)
    (by rw [egv]; exact cc' _ _) cp
  have emaskv : mask'=mask := Result.ok_injective (hmask'.symm.trans hmask)
  subst mask'
  obtain ⟨etaT',het,cet,eet⟩ := qm31_mul_refines c.eta terminal ceta cterm
  have eeta : etaT'=etaT := Result.ok_injective (het.symm.trans hmul)
  subst etaT'
  obtain ⟨sum',hsum,csum,esum⟩ := qm31_add_refines mask etaT cmask cet
  have esumv : sum'=sum := Result.ok_injective (hsum.symm.trans hadd)
  subst sum'
  have eeg : eg=arrayAt extra ⟨28,by scalar_tac⟩ :=
    Result.ok_injective (hidx.symm.trans (array_index_at extra 28#usize (by scalar_tac)))
  have ceg : CanonQM31 eg := by rw [eeg]; exact ce' _
  obtain ⟨masked',hmasked',cmasked,emasked⟩ := qm31_add_refines sum eg csum ceg
  have emaskedv : masked'=masked := Result.ok_injective (hmasked'.symm.trans hmasked)
  subst masked'
  refine ⟨running,t1,?_,?_⟩
  · rw [ealpha]
    exact hr
  · rw [ec,ee,ealpha]
    rw [eqn,emasked,esum,eet,map_add,map_add,map_mul,eterm,eeg]
    rw [emask]
    simp_rw [ea,em]
    rw [egv]
    unfold R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
    simp only [show (0 : Fin 3)=⟨0,by omega⟩ from rfl,
      show (27 : Fin 29)=⟨27,by omega⟩ from rfl,
      show (28 : Fin 29)=⟨28,by omega⟩ from rfl,Fin.castLE]
    ring

#print axioms verify_finish_masked_model
end AspisRefine.SemanticTranscript
end
