import AspisPrivacyCertificate63_70dk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- Accepted original material supplies both salt-block gates. -/
theorem material_salts_enabled70 (H : Hash) (enc : Encoder) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (raw : Ready)
    (accepted_added : (material H enc w ctx sec store).outcome = .Accepted raw) :
    (eval H (streamCode false (answer H (maskFrame ctx sec.root)) 21375 initial)).2.value.isSome &&
      (eval H (streamCode true (answer H (.dSeed (answer H (bindingFrame ctx))
        (answer H (sourceFrame ctx sec.root)))) 4096 initial)).2.value.isSome = true := by
  have streams_added := PTOP.ComposeArithmetic25P.material_accepted25 H enc w ctx sec store raw accepted_added
  have mask_added := streams_added.1
  have source_added := streams_added.2.1
  simp only [PTOP.ComposeArithmetic17P.maskSeedOf17] at mask_added
  simp only [PTOP.ComposeArithmetic17P.dSeedOf17] at source_added
  simp only [answer] at mask_added source_added
  simp only [streamCode_eval,answer,mask_added,source_added,Option.isSome_some,decide_true,Bool.and_true]

/-- The literal odd slot of either accepted original material salt block
has its actual salt-frame address and answer. -/
theorem material_salt_slot70 (H : Hash) (enc : Encoder) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (raw : Ready)
    (accepted_added : (material H enc w ctx sec store).outcome = .Accepted raw)
    (second : Bool) (i : Nat) (bound_added : i < 2^18) :
    (materialBlockReads36s H ctx sec (saltsBlock36s second))[2*i+1]? = some
      ((saltFrame H ctx sec.saltSeed (treeTag36s (saltsTree36s second)) i).address,
        answer H (saltFrame H ctx sec.saltSeed (treeTag36s (saltsTree36s second)) i)) := by
  have enabled_added := material_salts_enabled70 H enc w ctx sec store raw accepted_added
  have list_added := material_salts_list_at36s H ctx sec 21375 4096 second enabled_added
  change materialBlockReads36s H ctx sec (saltsBlock36s second) = _ at list_added
  rw [list_added,salts_native_slot36s H ctx sec.saltSeed _ (2*i+1) (by omega)]
  simp only [show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega,
    Nat.one_ne_zero,ite_false]

#print axioms material_salts_enabled70
#print axioms material_salt_slot70
end PTOP.AspisPrivacyCertificate62
