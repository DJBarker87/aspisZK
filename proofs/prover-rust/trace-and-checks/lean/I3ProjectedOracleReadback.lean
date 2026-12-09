import I3PoseidonLowWeightsReadback
import I3PreparedMapReadback
import I3ProjectedFourGroups
import I3ProjectedModelJoin
import I3ProjectedPoseidonDegree26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem projected_poseidon_oracle_polynomial (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors) (out : FourQ)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q) (cl : ∀ q ∈ selectors.local.val, CanonQM31 q)
    (cb : CanonQM31 selectors.block)
    (p ps px low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ i, i < 16 → (p i).eval x=absQM31 openings.z[i]!)
    (es : ∀ i, i < 16 → (ps i).eval x=absQM31 openings.succ_z[i]!)
    (ex : ∀ i, i < 16 → (px i).eval x=absQM31 openings.xor12_z[i]!)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 selectors.local[i]!)
    (eb : block.eval x=absQM31 selectors.block)
    (success : aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected openings selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ g : Fin 4,
      absQM31 out[g.val]! = (projectedPoseidonPolynomial p ps px low block g.val).eval x := by
  unfold aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected at success
  obtain ⟨leadingLow,hleadingLow,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fq0,fr0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fs0,fa0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fq1,fr1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fs1,fa1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fq2,fr2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨fs2,fa2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq0,ir0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is0,ia0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq1,ir1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is1,ia1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq2,ir2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is2,ia2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq3,ir3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is3,ia3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq4,ir4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is4,ia4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq5,ir5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is5,ia5,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iq6,ir6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨is6,ia6,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨leading,hleading,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨full,hfull,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨internal,hinternal,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pw0,hpw0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pw1,hpw1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨pw2,hpw2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨preparedBlock,hpreparedBlock,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨clead,elead⟩ := selector_index_polynomial selectors.local cl low x el 0#usize (by decide) leadingLow hleadingLow
  obtain ⟨cf,ef⟩ := poseidon_full_low_polynomial selectors.local cl low x el fq0 fq1 fq2 fs0 fs1 fs2 fr0 fa0 fr1 fa1 fr2 fa2
  obtain ⟨ci,ei⟩ := poseidon_internal_low_polynomial selectors.local cl low x el iq0 iq1 iq2 iq3 iq4 iq5 iq6 is0 is1 is2 is3 is4 is5 is6 ir0 ia0 ir1 ia1 ir2 ia2 ir3 ia3 ir4 ia4 ir5 ia5 ir6 ia6
  obtain ⟨cLeading,eLeading⟩ := leading_pair_packed_polynomial platform openings leading cz cx p px x ez ex hleading
  obtain ⟨cFull,eFull⟩ := interpolated_full_pair_packed_polynomial platform openings.z selectors.local full cz cl p low x ez el hfull
  obtain ⟨cInternal,eInternal⟩ := interpolated_internal_pair_polynomial platform openings.z selectors.local internal cz cl p low x ez el hinternal
  have cw : ∀ q ∈ (Array.make 3#usize [leadingLow,fs2,is6]).val, CanonQM31 q := by
    intro q hq
    simp only [Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have ew : ∀ k : Fin 3, absQM31 (Array.make 3#usize [leadingLow,fs2,is6])[k.val]! = (poseidonLowWeights low k.val).eval x := by
    intro k
    fin_cases k
    · simpa [Array.getElem!_Nat_eq,poseidonLowWeights] using elead
    · simpa [Array.getElem!_Nat_eq] using ef
    · simpa [Array.getElem!_Nat_eq] using ei
  let preparedWeights : ThreePrepared := Array.make 3#usize [pw0,pw1,pw2]
  have hpreparedWeights : ∀ k : Fin 3, aspis_core.field.PreparedQm31Multiplier.new (Array.make 3#usize [leadingLow,fs2,is6])[k.val]! = ok preparedWeights[k.val]! := by
    intro k
    fin_cases k
    · simpa [preparedWeights, Array.getElem!_Nat_eq] using hpw0
    · simpa [preparedWeights, Array.getElem!_Nat_eq] using hpw1
    · simpa [preparedWeights, Array.getElem!_Nat_eq] using hpw2
  have prep := prepared_map_polynomial (Array.make 3#usize [leadingLow,fs2,is6]) preparedWeights cw (poseidonLowWeights low) x ew hpreparedWeights
  have pb := returned_total (prepare_qm31 selectors.block cb) hpreparedBlock
  rw [←eb] at pb
  have result := projected_generic_four_groups platform openings internal leading full preparedWeights preparedBlock
    cInternal cs cLeading cFull ps
    (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0)) (internalConstantPolynomial low 1))
    (leadingPairPackedPolynomial p px) (interpolatedFullPackedPolynomial p low) (poseidonLowWeights low) block x
    es (fun i hi => (eInternal ⟨i,hi⟩).symm) (fun g => (eLeading g).symm) (fun g => (eFull g).symm)
    prep pb out success
  refine ⟨result.1,?_⟩
  intro g
  exact (result.2 g).trans (congrArg (fun q : Polynomial QM31Exact => q.eval x)
    (projected_residual_join p ps px low block g.val))

#print axioms projected_poseidon_oracle_polynomial
end I3
