import AspisPrivacyCertificate63_70dm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

attribute [local irreducible] PTOP.ComposeFactor33P.material33
theorem c1_input_salt70 (a : Nat) (r : Ready) (i : Nat) :
    (PVSim.PreludeJoin.input a r).salt i = r.c1Salt i := by rfl

theorem c2_input_salt70 (a : Nat) (r : Ready) (hs : List Semantic.Q) (enc : Semantic.EncodeC2) (i : Nat) :
    (Semantic.c2Input a r hs enc).salt i = r.c2Salt i := by rfl

theorem labelled_prelude_identity70 {C D : Type} (s : CallInputs21 C D) (k : Nat) (target : Store) :
    labelledPrelude36s s k target =
      let d := attemptData7 (backbone21 s).data k target
      prelude33 k ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store := by rfl

#print axioms c1_input_salt70
#print axioms c2_input_salt70
#print axioms labelled_prelude_identity70
end PTOP.AspisPrivacyCertificate62
