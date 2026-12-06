import AspisPrivacyCertificate63_69j

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- A local native terminal fact transports to the simulator. Tape fit is
supplied internally from the already established native-log identity. -/
theorem native_terminal_sim69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (tag : Terminal21)
    (terminal_added : (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .terminal tag) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some (.inl tag) := by
  have fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
    (eval (nativeHash68 s0 store x u) (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1 at log_added
  rw [log_added] at fits_added
  exact sim_fits_terminal64 s0 store publish0 x u (nativeHash68 s0 store x u) tag fits_added terminal_added

/-- General terminal branch of output equality. Same class alone fixes the
terminal; no Good, inventory, cell, cache-pattern or tape-comparison premise. -/
theorem terminal_output_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (tag : Terminal21)
    (terminal_added : (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .terminal tag) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 := by
  have left_added := native_shape_class69 s0 store x u
  have right_added := native_shape_class69 s0 store x v
  rw [terminal_added] at left_added
  change Sum.inl tag = _ at left_added
  have terminal_right_added := (callShape_terminal69 _ tag).mp
    (right_added.trans ((congrArg (guardedShape69 s0) class_added).symm.trans left_added.symm))
  rw [native_terminal_sim69 s0 store publish0 x u tag terminal_added,
    native_terminal_sim69 s0 store publish0 x v tag terminal_right_added]

#print axioms native_terminal_sim69
#print axioms terminal_output_same_class69
end PTOP.AspisPrivacyCertificate62
