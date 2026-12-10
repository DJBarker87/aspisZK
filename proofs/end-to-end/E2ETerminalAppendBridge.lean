import E2ETransitionLoopShape
import AspisBlitzRustConvW15Filter
import AspisSemanticPublicSerialization
import E2ELeafTreeCore
import E2EVerifierSoundness
import AspisSemanticPublicDomains

/-!
# E2ETerminalAppendBridge — verifier-side append facts for a terminal root (M-F1-6, fourth pass)

Composes, on the CURRENT pin (`AspisX1` before the HVZK `copy_residual` change):

* Stage 4: the verifier host pre-check `validate_transition` gives the capacity bound, the
  `next_pair_index + 1` check and the non-carry frontier shape (`E2ETransitionLoopShape`);
* Stage 5: the Pool/verifier-model compression and append-path bridge
  (`E2EPoseidonCompressBridge`);
* the extracted `SpendRelation.AppendBinding` of the decoded public statement.

The result, `append_ok_of_verifier`, is the predicate `AppendOK` of
`TerminalAppendVerified` (`E2ELeafTreeCore`) stated for the verifier's own live snapshot and
candidate afterstate.  It does NOT identify these with the Pool's `inputs.lane` and
`result.verified_afterstate`; that identification is the named residual obligation.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.TerminalAppend

open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine AspisRefine.Semantic AspisRefine.Payment.Codecs AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.PoseidonBridge

/-- `TerminalAppendVerified`, stated for an explicit previous incremental tree, output pair and
claimed afterstate components (so that it can be stated for the verifier's own objects). -/
def AppendOK (prev : IncrTree Digest12 20) (pair : Digest12)
    (afterIdx : Nat) (afterRoot : Digest12) (afterFrontier : Frontier12) : Prop :=
  let c := carryLevel 20 prev.nextIdx
  prev.nextIdx < 2 ^ 20 ∧
  CanonicalWords11 pair ∧
  afterIdx = prev.nextIdx + 1 ∧
  afterRoot = appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair 20 ∧
  (∀ hc : c < 20,
    frontierAt afterFrontier ⟨c, hc⟩ =
      appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair c) ∧
  (∀ level : Fin 20, level.val ≠ c →
    frontierAt afterFrontier level =
      if level.val < c ∨ bitAt prev.nextIdx level.val = false then
        emptyNode poolCompress poolEmptyLeaf level.val
      else
        prev.frontier level)

theorem terminalAppendVerified_iff_appendOK
    (lane : Lane12)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) :
    TerminalAppendVerified lane req afterstate ↔
      AppendOK (toIncrTree lane.tree) (terminalOutputPairDigest req)
        afterstate.next_pair_index.val afterstate.next_root afterstate.next_frontier :=
  Iff.rfl

/-! ## Stage 4: facts extracted from the verifier host pre-check `validate_transition` -/

section Transition

open AspisX1 AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisX1.aspis_statement.pool_v1.pair_tree_profile
open AspisBlitzRustConvW14

private theorem pair_capacity_eq_ta : POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  unfold POOL_V1_PAIR_CAPACITY POOL_V1_PAIR_TREE_DEPTH
  simp [HShiftLeft.hShiftLeft, ShiftLeft.shiftLeft, UScalar.shiftLeft, BitVec.shiftLeft]
  rfl

private theorem bne_false_eq_ta {α : Type} [BEq α] [LawfulBEq α] (a b : α)
    (h : ¬ (a != b) = true) : a = b := by
  by_contra hne
  exact h (bne_iff_ne.mpr hne)

theorem u64_checked_add_val_ta (a b r : U64) (h : U64.checked_add a b = some r) :
    r.val = a.val + b.val := by
  have hs := U64.checked_add_bv_spec a b
  rw [h] at hs
  have hlt := r.hSize
  simp only [UScalar.size, UScalarTy.numBits] at hlt
  omega

theorem validate_transition_next_index (sp : SemanticPublic)
    (h : validate_transition sp = .ok (.Ok ())) :
    sp.transition.candidate_afterstate.next_pair_index.val =
      sp.transition.live_snapshot.next_pair_index.val + 1 := by
  unfold validate_transition at h
  rw [pair_capacity_eq_ta] at h
  trace_success h
  all_goals
    subst_vars
    cases ‹Option U64› with
    | none => simp_all
    | some next =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at *
      obtain ⟨_, hsnd⟩ := ‹sp.transition.candidate_afterstate = _ ∧ _›
      subst hsnd
      have hl : U64.checked_add sp.transition.live_snapshot.next_pair_index 1#u64 = some next := by
        have := ‹lift (U64.checked_add sp.transition.live_snapshot.next_pair_index 1#u64) = Result.ok (some next)›
        simpa [lift] using this
      have hv1 := u64_checked_add_val_ta _ _ _ hl
      have heq := bne_false_eq_ta _ _ ‹¬ (next != sp.transition.candidate_afterstate.next_pair_index) = true›
      rw [← heq, hv1]
      have : (1#u64).val = 1 := by scalar_tac
      rw [this]

theorem shape_of_validate_transition (sp : SemanticPublic)
    (h : validate_transition sp = .ok (.Ok ())) :
    ∀ level : Fin 20, level.val ≠ carryLevel 20 sp.transition.live_snapshot.next_pair_index.val →
      frontierAt sp.transition.candidate_afterstate.next_frontier level =
        (if level.val < carryLevel 20 sp.transition.live_snapshot.next_pair_index.val ∨
            bitAt sp.transition.live_snapshot.next_pair_index.val level.val = false then
          emptyNode poolCompress poolEmptyLeaf level.val
        else frontierAt sp.transition.live_snapshot.frontier level) := by
  intro level hlev
  have hTC := AspisBlitzRustConvW15.transitionConsistent_of_validate_transition sp h
  obtain ⟨carry, hc, _, heq⟩ :=
    SemBFact_bounded_append_carry sp.transition.live_snapshot.next_pair_index
  have hloop := hTC.2.2 carry hc
  have hcl : carry.val = carryLevel 20 sp.transition.live_snapshot.next_pair_index.val := by
    rw [heq, carryLevel_eq_digestCarry]
  have hshape := AspisE2E.LoopShape.validate_transition_loop_shape_from_zero
    sp.transition.live_snapshot.frontier sp.transition.candidate_afterstate
    sp.transition.live_snapshot.next_pair_index carry hloop level.val
    (by have := level.isLt; scalar_tac) (by rw [hcl]; exact hlev)
  rw [hcl] at hshape
  exact hshape

end Transition

/-! ## Stage 5 assembly: `AppendBinding` of the decoded public statement gives `AppendOK` -/

theorem append_ok_of_binding
    (prev : IncrTree Digest12 20) (f : Frontier12) (hpf : prev.frontier = frontierAt f)
    (decoded : R0P.Public M31E) (root : Digest12) (nf : Frontier12) (pair : Digest12)
    (afterIdx : Nat)
    (hIdx : decoded.nextPairIndex = prev.nextIdx)
    (hFront : decoded.snapshotFrontier = absFrontier f)
    (hRoot : decoded.nextRoot = absDigest root)
    (hNF : decoded.nextFrontier = absFrontier nf)
    (hf : CanonicalNodes12 f) (hp : CanonicalWords11 pair) (hrc : CanonicalWords11 root)
    (hnc : CanonicalNodes12 nf)
    (hPair : AspisR1.SpendRelation.outputPair decoded = some (absDigest pair))
    (hAB : AspisR1.SpendRelation.AppendBinding decoded)
    (hn : prev.nextIdx < 2 ^ 20) (hC3 : afterIdx = prev.nextIdx + 1)
    (hShape : ∀ level : Fin 20, level.val ≠ carryLevel 20 prev.nextIdx →
      frontierAt nf level =
        (if level.val < carryLevel 20 prev.nextIdx ∨ bitAt prev.nextIdx level.val = false then
          emptyNode poolCompress poolEmptyLeaf level.val
        else prev.frontier level)) :
    AppendOK prev pair afterIdx root nf := by
  obtain ⟨pair', hpair', hroot', hcarry'⟩ := hAB
  rw [hPair] at hpair'
  have hpe : absDigest pair = pair' := Option.some.inj hpair'
  subst hpe
  have hpath := absDigest_appendPathPrefix_eq_pathPrefix prev.nextIdx decoded f pair hIdx hFront hf hp
  refine ⟨hn, hp, hC3, ?_, ?_, hShape⟩
  · apply absDigest_injective_of_canonical _ _ hrc
      (by rw [hpf]; exact appendPathPrefix_canonical prev.nextIdx f pair hf hp 20 le_rfl)
    rw [← hRoot, hroot', hpf, hpath 20 le_rfl]
  · intro hc
    have e : carryLevel 20 prev.nextIdx = R0P.digestCarry decoded.nextPairIndex := by
      rw [hIdx, carryLevel_eq_digestCarry]
    have hc' : R0P.digestCarry decoded.nextPairIndex < 20 := by rw [← e]; exact hc
    have h1 := hcarry' hc'
    have hfin : (⟨R0P.digestCarry decoded.nextPairIndex, hc'⟩ : Fin 20) =
        ⟨carryLevel 20 prev.nextIdx, hc⟩ := Fin.ext e.symm
    rw [hfin, hNF, ← e] at h1
    apply absDigest_injective_of_canonical _ _
      (hnc _ (List.getElem_mem _))
      (by rw [hpf]; exact appendPathPrefix_canonical prev.nextIdx f pair hf hp _ (by omega))
    rw [hpf, hpath _ (by omega)]
    exact h1

/-! ## Emitted public statements: `AppendOK` for the verifier's own live snapshot and afterstate -/

theorem canonicalNodes_of_canonArrays
    (f : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (h : ∀ i, ∀ x ∈ (arrayAt f i).val, CanonM31 x) : CanonicalNodes12 f := by
  intro node hnode
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnode
  have hi20 : i < (20#usize).val := by simpa [f.property] using hi
  intro x hx
  exact h ⟨i, hi20⟩ x hx

theorem canonicalWords_of_canonArray (a : Array aspis_core.field.M31 8#usize)
    (h : ∀ x ∈ a.val, CanonM31 x) : CanonicalWords11 a := fun x hx => h x hx

theorem append_ok_of_emitted_withdrawal
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic (.Withdrawal p t) = .ok (some mpub))
    (hd : AspisR1.SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hAB : AspisR1.SpendRelation.AppendBinding decoded)
    (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hsp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (.Withdrawal p t) = .ok sp)
    (hv : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition sp = .ok (.Ok ())) :
    AppendOK ⟨t.live_snapshot.next_pair_index.val, zeroDigest, frontierAt t.live_snapshot.frontier⟩
      (poolCompress p.change_commitment zeroDigest)
      t.candidate_afterstate.next_pair_index.val t.candidate_afterstate.next_root
      t.candidate_afterstate.next_frontier := by
  have hspt : sp.transition = t := by
    simp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public, bind_ok] at hsp
    cases Result.ok_injective hsp
    rfl
  subst hspt
  obtain ⟨out, hout, hbytes, _⟩ := SemanticTranscript.abstract_public_bytes (.Withdrawal p sp.transition) mpub hpub
  obtain ⟨hc, ht⟩ := public_withdrawal_canonical_from_success p sp.transition out hout
  obtain ⟨hdec, _⟩ := AspisE2E.Verifier.emitted_withdrawal_decoded_eq p sp.transition mpub decoded hpub hd
  have hTC := AspisBlitzRustConvW15.transitionConsistent_of_validate_transition sp hv
  have hcc : CanonicalWords11 p.change_commitment := canonicalWords_of_canonArray _ (fun x hx =>
    hc x (by simp [hx]))
  have hzc := zeroDigest_canonical
  have hp : CanonicalWords11 (poolCompress p.change_commitment zeroDigest) :=
    (poolCompress_spec _ _ hcc hzc).2
  refine append_ok_of_binding ⟨sp.transition.live_snapshot.next_pair_index.val, zeroDigest,
      frontierAt sp.transition.live_snapshot.frontier⟩ sp.transition.live_snapshot.frontier rfl
    decoded sp.transition.candidate_afterstate.next_root sp.transition.candidate_afterstate.next_frontier
    (poolCompress p.change_commitment zeroDigest) sp.transition.candidate_afterstate.next_pair_index.val
    ?_ ?_ ?_ ?_ (canonicalNodes_of_canonArrays _ ht.1) hp
    (canonicalWords_of_canonArray _ ht.2.1) (canonicalNodes_of_canonArrays _ ht.2.2) ?_ hAB ?_
    (validate_transition_next_index sp hv) ?_
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · have hv' : decoded.variant = .withdrawal := by rw [hdec]; rfl
    have hch : decoded.change = absDigest p.change_commitment := by rw [hdec]; rfl
    unfold AspisR1.SpendRelation.outputPair
    rw [hv', hch, absDigest_poolCompress_eq_nodeCompress _ _ hcc hzc, absDigest_zeroDigest]
  · have := hTC.2.1
    simpa using (by omega : sp.transition.live_snapshot.next_pair_index.val < 2 ^ 20)
  · exact shape_of_validate_transition sp hv

theorem append_ok_of_emitted_transfer
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic (.Transfer p t) = .ok (some mpub))
    (hd : AspisR1.SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hAB : AspisR1.SpendRelation.AppendBinding decoded)
    (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hsp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (.Transfer p t) = .ok sp)
    (hv : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition sp = .ok (.Ok ())) :
    AppendOK ⟨t.live_snapshot.next_pair_index.val, zeroDigest, frontierAt t.live_snapshot.frontier⟩
      (poolCompress p.recipient_commitment p.change_commitment)
      t.candidate_afterstate.next_pair_index.val t.candidate_afterstate.next_root
      t.candidate_afterstate.next_frontier := by
  have hspt : sp.transition = t := by
    simp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public] at hsp
    cases Result.ok_injective hsp
    rfl
  subst hspt
  obtain ⟨out, hout, hbytes, _⟩ := SemanticTranscript.abstract_public_bytes (.Transfer p sp.transition) mpub hpub
  obtain ⟨hc, ht⟩ := public_transfer_canonical_from_success p sp.transition out hout
  have hdec := AspisE2E.Verifier.emitted_transfer_decoded_eq p sp.transition mpub decoded hpub hd
  have hTC := AspisBlitzRustConvW15.transitionConsistent_of_validate_transition sp hv
  have hrec : CanonicalWords11 p.recipient_commitment := canonicalWords_of_canonArray _ (fun x hx =>
    hc x (by simp [hx]))
  have hcc : CanonicalWords11 p.change_commitment := canonicalWords_of_canonArray _ (fun x hx =>
    hc x (by simp [hx]))
  have hp : CanonicalWords11 (poolCompress p.recipient_commitment p.change_commitment) :=
    (poolCompress_spec _ _ hrec hcc).2
  refine append_ok_of_binding ⟨sp.transition.live_snapshot.next_pair_index.val, zeroDigest,
      frontierAt sp.transition.live_snapshot.frontier⟩ sp.transition.live_snapshot.frontier rfl
    decoded sp.transition.candidate_afterstate.next_root sp.transition.candidate_afterstate.next_frontier
    (poolCompress p.recipient_commitment p.change_commitment)
    sp.transition.candidate_afterstate.next_pair_index.val
    ?_ ?_ ?_ ?_ (canonicalNodes_of_canonArrays _ ht.1) hp
    (canonicalWords_of_canonArray _ ht.2.1) (canonicalNodes_of_canonArrays _ ht.2.2) ?_ hAB ?_
    (validate_transition_next_index sp hv) ?_
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · rw [hdec]; rfl
  · have hv' : decoded.variant = .privateTransfer := by rw [hdec]; rfl
    have hch : decoded.change = absDigest p.change_commitment := by rw [hdec]; rfl
    have hrc : decoded.recipient = some (absDigest p.recipient_commitment) := by rw [hdec]; rfl
    unfold AspisR1.SpendRelation.outputPair
    rw [hv', hrc, hch, absDigest_poolCompress_eq_nodeCompress _ _ hrec hcc]
    rfl
  · have := hTC.2.1
    simpa using (by omega : sp.transition.live_snapshot.next_pair_index.val < 2 ^ 20)
  · exact shape_of_validate_transition sp hv

#print axioms validate_transition_next_index
#print axioms shape_of_validate_transition
#print axioms append_ok_of_binding
#print axioms append_ok_of_emitted_withdrawal
#print axioms append_ok_of_emitted_transfer

end AspisE2E.TerminalAppend
end
