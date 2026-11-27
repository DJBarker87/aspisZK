import AspisPrivacyCertificate63_69bm
import AspisPrivacyCertificate63_69al

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- A reached material entry supplies its actual root-seed read in the
simulator log, including failed samplers. ADDED facts name precheck, reach
and material entry. -/
theorem reached_root_log69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput) :
    let f := maskFrame (PTOP.ComposeObligations26P.preludeContext26 (nativeHash68 s0 store x u)
      ⟨s0.publicInput,s0.variant⟩ entry_added.sec) entry_added.sec.root
    (f.address,nativeHash68 s0 store x u f.address) ∈
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 := by
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
    (eval (nativeHash68 s0 store x u) (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1 at log_added
  rw [log_added]
  have member_added := prelude_mask_member69 (nativeHash68 s0 store x u) _ _ entry_added
  have read_added := prelude_trace_read50 (nativeHash68 s0 store x u) _ _ _ member_added
  exact prelude_reached_reads35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
    store k.val target precheck_added reached_added _ read_added

#print axioms reached_root_log69
end PTOP.AspisPrivacyCertificate62
