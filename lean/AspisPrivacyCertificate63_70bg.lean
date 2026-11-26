import AspisPrivacyCertificate63_70bd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed AspisRR.Repaired
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- A hidden address has the original native read class. The statement
alternative is excluded by hiddenRead64 itself, without Good or stability. -/
theorem native_hidden_read_class70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (b : Bytes) (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) b) :
    publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true ∧
    ReadClass57 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) b := by
  obtain ⟨v,log_added⟩ := hidden_log_mem64 _ _ b hidden_added
  rw [sim_native_history68] at log_added
  obtain ⟨e,member_added,pair_added⟩ := List.mem_map.mp log_added
  have address_added : e.1.2 = b := congrArg Prod.fst pair_added
  have precheck_added := (labelled_guarded_read_attempt36s _ _ store e member_added).1
  have class_added := labelled_read_class57 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added c2width_added e member_added
  rcases class_added with shared_added | class_added
  · exact False.elim (hidden_added.1 (address_added.symm.trans shared_added))
  · exact ⟨precheck_added,by rwa [address_added] at class_added⟩

/-- The semantic start reconstructed from the published C1 root occurs in
the actual carried replay, so that address is never hidden. The original
ordered replay is supplied by sim_published_replay69. -/
theorem published_root_not_hidden70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (p : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (semanticStartAddress s0.publicInput p.roots.1) := by
  intro hidden_added
  have absent_added := hidden_added.2.2
  rw [sim_published_replay69 s0 store publish0 x u k p published_added] at absent_added
  let read := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let value := (GamePublication.mk p (transcriptAnswersX read)).answer10 0
  apply absent_added (semanticStartAddress s0.publicInput p.roots.1,value) _ rfl
  change (semanticStartAddress s0.publicInput p.roots.1,value) ∈ replayLogX _ _ _ _ _ _ _
  simp only [replayLogX,transcriptLogX,transcriptReads10,List.mem_append,List.mem_singleton,AspisRR.Repaired.frameAddress]
  tauto

#print axioms native_hidden_read_class70
#print axioms published_root_not_hidden70
end PTOP.AspisPrivacyCertificate62
