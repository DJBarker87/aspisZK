import AspisPrivacyCertificate63_70hn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33

/-- ONE matched chain read fixes the native physical indices of the ENTIRE
chain, across both later block entries. The local input is an actual matched
indexed read, not equality of complete traces or predecessor lengths. For a
nonzero induction step the original prefix supplies the step-zero instance.
The step-zero physical base, current addresses and nonselection remain separate. -/
theorem native_whole_chain_alignment70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (r : Fin 115) (priorIndex : Fin 28423216) (priorU priorV : (Occurrence33 × Bytes) × State)
    (priorU_added : (nativeHistory68 s0 store x u)[priorIndex.val]? = some priorU)
    (priorV_added : (nativeHistory68 s0 store x v)[priorIndex.val]? = some priorV)
    (labelU_added : priorU.1.1 = (k.val,transcriptCoordinateX r.val))
    (labelV_added : priorV.1.1 = (k.val,transcriptCoordinateX r.val)) :
    ∀ t : Fin 115, ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      (nativeHistory68 s0 store x v)[i.val]? = some b ∧
      a.1.1 = (k.val,transcriptCoordinateX t.val) ∧ b.1.1 = (k.val,transcriptCoordinateX t.val) := by
  obtain ⟨offsetU,slotsU⟩ := native_chain_fixed_offsets70 s0 store x u k pubU publishedU_added
  obtain ⟨offsetV,slotsV⟩ := native_chain_fixed_offsets70 s0 store x v k pubV publishedV_added
  obtain ⟨ar,arIndex,arLabel⟩ := slotsU r
  obtain ⟨br,brIndex,brLabel⟩ := slotsV r
  have indexU := chain_label_index_unique70 (fun a : (Occurrence33 × Bytes) × State => a.1.1)
    (nativeHistory68 s0 store x u)
    (eval_roles_nodup33 _ _ (guarded_range33 (withCoins50 s0 (jointCoins62 u)) store).2)
    priorIndex.val (offsetU+transcriptChainOffset70 r) priorU ar priorU_added arIndex (labelU_added.trans arLabel.symm)
  have indexV := chain_label_index_unique70 (fun a : (Occurrence33 × Bytes) × State => a.1.1)
    (nativeHistory68 s0 store x v)
    (eval_roles_nodup33 _ _ (guarded_range33 (withCoins50 s0 (jointCoins62 v)) store).2)
    priorIndex.val (offsetV+transcriptChainOffset70 r) priorV br priorV_added brIndex (labelV_added.trans brLabel.symm)
  have offsets : offsetU = offsetV := by omega
  intro t
  obtain ⟨a,ha,ca⟩ := slotsU t
  obtain ⟨b,hb,cb⟩ := slotsV t
  rw [← offsets] at hb
  have bound : offsetU+transcriptChainOffset70 t < 28423216 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)
  exact ⟨⟨offsetU+transcriptChainOffset70 t,bound⟩,a,b,ha,hb,ca,cb⟩

#print axioms native_whole_chain_alignment70
end PTOP.AspisPrivacyCertificate62
