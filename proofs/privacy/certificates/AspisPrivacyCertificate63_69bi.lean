import AspisPrivacyCertificate63_69bf

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A material entry attaches the root-seed read to its original prelude.
The only ADDED fact is the existing native MaterialEntry35 structure. -/
theorem prelude_mask_member69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (entry_added : MaterialEntry35 H d pub) :
    maskFrame (PTOP.ComposeObligations26P.preludeContext26 H ⟨pub,d.variant⟩ entry_added.sec) entry_added.sec.root ∈
      (prelude ⟨pub,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder) d.available d.store).trace := by
  unfold prelude
  rw [entry_added.secrets]
  dsimp only
  have reservation_added := entry_added.reservation
  change reserve (answer H (.statement pub.pubBytes)) entry_added.sec.nonce d.store = some entry_added.nextStore at reservation_added
  rw [reservation_added]
  exact List.mem_append_right _ (material_mask_member69 H _ _ _ _ _)

/-- A reached material entry supplies an actual root origin at the entropy
fill chosen by the native sampler. The ADDED facts name entry and reach. -/
theorem reached_root_origin69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Fin 8) (target : Store)
    (reached_added : Reached35 H s 8 0 store k.val target)
    (entry_added : MaterialEntry35 H (attemptData7 (backbone21 s).data k.val target) s.publicInput) :
    ∃ i : Fin 16, CoinReadOrigin65 H s store
      (maskFrame (PTOP.ComposeObligations26P.preludeContext26 H ⟨s.publicInput,s.variant⟩ entry_added.sec)
        entry_added.sec.root).address entry_added.sec.root (k,.root i) := by
  obtain ⟨i,fill_added,_,_,_⟩ := getSecrets_exact_fill65 _ _ entry_added.sec entry_added.secrets
  refine ⟨i,CoinReadOrigin65.prelude ?_⟩
  refine ⟨target,entry_added.sec,_,.root,i,reached_added,entry_added.secrets,fill_added,?_,rfl,rfl,rfl,rfl⟩
  exact prelude_mask_member69 H _ _ entry_added

#print axioms prelude_mask_member69
#print axioms reached_root_origin69
end PTOP.AspisPrivacyCertificate62
