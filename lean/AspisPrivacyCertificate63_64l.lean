import AspisPrivacyCertificate63g18
import ComposeFactor38P

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 emit62 nativeEmitX62

/-- Native-emission identification on any successful position-style recording.
ADDED run_added is the interpreter result; the oracle is reconstructed from
that same cache. No collision or new native-binding premise is introduced. -/
theorem run_emission_native64 {Addr C D Pi : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (draw : Nat → Occurrence33 → State)
    (sigma : ↥S → State) (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (pc : PC50) (n : Nat) (r : Res38 Addr CallResult21)
    (run_added : run38 S ad draw sigma n 0 (guarded33 (withCoins50 s0 pc) store)
      (fun _ => none) = some r) :
    emit62 (withCoins50 s0 pc) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out) =
      nativeEmitX62 (withCoins50 s0 pc) publish0 (hashOf38 S ad sigma r)
        (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  have native := realEmission63 s0 store publish0 pc (hashOf38 S ad sigma r)
  have evaluated := eval_hashOf38 S ad draw sigma n 0 (guarded33 (withCoins50 s0 pc) store)
    (fun _ => none) r (by intro a ha v hv; cases hv) run_added
  change emit62 (withCoins50 s0 pc) publish0
      (eval (nativeLabelHash36s (hashOf38 S ad sigma r)) (guarded33 (withCoins50 s0 pc) store)) =
    nativeEmitX62 (withCoins50 s0 pc) publish0 (hashOf38 S ad sigma r)
      (eval (nativeLabelHash36s (hashOf38 S ad sigma r)) (guarded33 (withCoins50 s0 pc) store)) at native
  rw [evaluated] at native
  exact native

/-- Extend a bounded position tape only to use the existing symbolic run join. -/
def extendPosition64 (n : Nat) (u : Fin n → State) : Nat → State :=
  fun i => if hi : i < n then u ⟨i,hi⟩ else zero

/-- Exact finite-tape/run join. ADDED run_added names the position execution. -/
theorem pos_run_extended64 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (n : Nat) (p : Code33 O) (u : Fin n → State) (r : Res38 Addr O)
    (run_added : posRun38 S ad sigma n p (fun _ => none) u = some r) :
    run38 S ad (fun i _ => extendPosition64 n u i) sigma n 0 p (fun _ => none) = some r := by
  rw [← pos_run38 S ad sigma (extendPosition64 n u)]
  have tape : (fun j : Fin n => extendPosition64 n u (0+j)) = u := by
    funext j
    simp [extendPosition64,j.isLt]
  rw [tape]
  exact run_added

/-- The same native-emission supplier for the finite position reader. -/
theorem pos_emission_native64 {Addr C D Pi : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) (pc : PC50)
    (n : Nat) (u : Fin n → State) (r : Res38 Addr CallResult21)
    (run_added : posRun38 S ad sigma n (guarded33 (withCoins50 s0 pc) store)
      (fun _ => none) u = some r) :
    emit62 (withCoins50 s0 pc) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out) =
      nativeEmitX62 (withCoins50 s0 pc) publish0 (hashOf38 S ad sigma r)
        (r.evs.map (fun e => (e.ra,e.val)),r.out) :=
  run_emission_native64 S ad (fun i _ => extendPosition64 n u i) sigma s0 store publish0 pc n r
    (pos_run_extended64 S ad sigma n _ u r run_added)

#print axioms run_emission_native64
#print axioms pos_run_extended64
#print axioms pos_emission_native64
end PTOP.AspisPrivacyCertificate62
