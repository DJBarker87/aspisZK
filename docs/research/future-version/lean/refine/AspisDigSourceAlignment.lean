import AspisDigPackedValues
import AspisDigPreparedScalarFields
import AspisDigMatchingValues
import AspisDigPreparedAlignment

/-! The exact seven-field DIG obligation consumed by the landed WTS join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open Relation
attribute [local irreducible] causalState causalBlock

theorem source_preparedAlignment
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) :
    ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hn : verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g))
    (hq : queries (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i)
    (v : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (typedRows parsed q
      (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40))) = some v),
    (∀ j, CanonQM31 (arrayAt p.semantic_alpha j)) ∧
    (∀ k, CanonQM31 (arrayAt p.z k).x ∧ CanonQM31 (arrayAt p.z k).y) ∧
    (∀ j, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.semantic_alpha j)) =
      SelectedOpeningFunctionals.alpha (v.semantic.map Prod.snd) j) ∧
    (∀ k, algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).x) = (v.circlePoints k).val.1 ∧
      algebraMap QM31Exact WideExact (absQM31 (arrayAt p.z k).y) = (v.circlePoints k).val.2) ∧
    absE (arrayAt p.alpha ⟨0,by scalar_tac⟩) = i.data.alpha0 ∧
    absE (arrayAt p.alpha ⟨1,by scalar_tac⟩) = i.data.alpha1 ∧
    absE p.kappa = i.data.kappa := by
  intro D X pub proof H mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi v hview
  obtain ⟨_,pa,pz,_,_⟩ := weights_prepared_native_inputs H sem source.1 _ g p hn
  obtain ⟨ca,va,cz,z0,z1⟩ := packed_semantic_values ContractNe ContractUnwrap H pub mpub
    proof source sem hpub hsource hverify
  rw [ha] at va z0 z1
  have read := (input_fields _ _ _ _ hi).2
  rw [typedRows_take33] at hview read
  obtain ⟨sv,v25,v26,vcirc⟩ := opening_view_values _ v hview
  have hb := parsed_row_bounds _ _ hp
  have challenge := readRows_challenge D X mpub (codecModelBytes proof) parsed H q hb
  have e25 : v.challenge25 = SelectedChallengeMap.sigma 25
      (causalBlock H mpub (codecModelBytes proof) parsed 25) :=
    Option.some.inj (v25.symm.trans (challenge 25 (by omega) (by omega)))
  have e26 : v.challenge26 = SelectedChallengeMap.sigma 26
      (causalBlock H mpub (codecModelBytes proof) parsed 26) :=
    Option.some.inj (v26.symm.trans (challenge 26 (by omega) (by omega)))
  have v0 : v.circlePoints ⟨0,by omega⟩ = R0P.SemSource.circleSample0
      (causalBlock H mpub (codecModelBytes proof) parsed 25) := by
    rw [vcirc,e25]
    simp only [ite_true]
    exact SelectedChallengeMap.first_circle_view _
  have v1 : v.circlePoints ⟨1,by omega⟩ = R0P.SemSource.circleSample1
      (causalBlock H mpub (codecModelBytes proof) parsed 26) := by
    rw [vcirc,e26]
    simp only [show ¬ (1 : Nat) = 0 by omega,ite_false]
    exact SelectedChallengeMap.second_circle_view _
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pa]
    exact ca
  · rw [pz]
    exact cz
  · intro j
    have hj : j.val < 10 := j.isLt
    have hc := challenge (15+j.val) (by omega) (by omega)
    rw [SelectedChallengeMap.semantic_row _ (by omega)] at hc
    have hc' : LiteralChallengeRead.ordinaryAt
        ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) (15+j.val) =
        some (R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed (15+j.val))) := by
      simpa only [LiteralChallengeRead.ordinaryAt,List.getElem?_take,
        if_pos (by omega : 15+j.val < 25)] using hc
    have vv := semantic_read_challenge 0 _ _ sv (15+j.val) _ hc'
    change algebraMap QM31Exact WideExact (absQM31 (arrayAt p.semantic_alpha j)) =
      (v.semantic.map Prod.snd).getD (15+j.val) 0
    rw [pa,va]
    exact vv.symm
  · intro k
    fin_cases k
    · have eq : CircleMap.widePoint (arrayAt p.z ⟨0,by scalar_tac⟩) =
          (v.circlePoints ⟨0,by omega⟩).val := by
        rw [pz,z0,v0]
      exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · have eq : CircleMap.widePoint (arrayAt p.z ⟨1,by scalar_tac⟩) =
          (v.circlePoints ⟨1,by omega⟩).val := by
        rw [pz,z1,v1]
      exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  all_goals
    obtain ⟨out,hs,pk,pa'⟩ := prepared_new_scalar_fields H sem source.1 _ g p hn
    obtain ⟨vk,va0,va1⟩ := prepared_samples_causal_values ContractNe D X H pub mpub
      proof source sem out hpub hsource hverify hs
    rw [ha] at vk va0 va1
    obtain ⟨dk,da0,da1⟩ := matching_read_scalars _ i.data read
    have ek : R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof) parsed 28) = i.data.kappa := by
      have hc := challenge 28 (by omega) (by omega)
      simp only [SelectedChallengeMap.sigma,show ¬ (28 : Nat) = 27 by omega,ite_false,ite_true] at hc
      exact Option.some.inj (hc.symm.trans dk)
    have ea0 : R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof) parsed 29) = i.data.alpha0 := by
      have hc := challenge 29 (by omega) (by omega)
      simp only [SelectedChallengeMap.sigma,show ¬ (29 : Nat) = 27 by omega,ite_false,
        show (29 : Nat) = 28 ∨ 29 = 29 ∨ 29 = 30 from Or.inr (Or.inl rfl),ite_true] at hc
      exact Option.some.inj (hc.symm.trans da0)
    have ea1 : R0C.ModuloField.ordinary (causalBlock H mpub (codecModelBytes proof) parsed 30) = i.data.alpha1 := by
      have hc := challenge 30 (by omega) (by omega)
      simp only [SelectedChallengeMap.sigma,show ¬ (30 : Nat) = 27 by omega,ite_false,
        show (30 : Nat) = 28 ∨ 30 = 29 ∨ 30 = 30 from Or.inr (Or.inr rfl),ite_true] at hc
      exact Option.some.inj (hc.symm.trans da1)
    first
    | exact (by rw [pa']; exact va0.trans ea0)
    | exact (by rw [pa']; exact va1.trans ea1)
    | exact (by rw [pk]; exact vk.trans ek)

#print axioms source_preparedAlignment
end AspisRefine.Messages
end
