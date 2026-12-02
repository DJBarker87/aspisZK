import AspisPrivacyCertificate63_64x2
import AspisPrivacyCertificate63t6e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sim62

/-- Terminal native outcomes transport to the actual replay-carrying output.
ADDED hypotheses name deterministic tape fit and the native terminal tag. -/
theorem sim_fits_terminal64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (native : Hash) (tag : Terminal21)
    (fits_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (fun _ => none) 0
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (terminal_added : (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .terminal tag) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some (.inl tag) := by
  obtain ⟨r,run_added,raw⟩ := raw_position63 s0 store publish0 x u
  let s := withCoins50 s0 (jointCoins62 u)
  have plain := run_posRun58 (S57 s0 store) (enc57 s0 store) (AD57 s0 store)
    s0.publicInput.pubBytes (sharedHash62 s0 store x) (enc57_injective63 s0 store)
    (enc57_mem_S s0 store) (sharedContext (S57 s0 store) x)
    (fun b hb shared_added => shared_faithful63 s0 store x b shared_added)
    (tapeOf58 u) 28423216 0 (guarded33 s store) (fun _ => none) (fun _ => none) r
    (by rw [erase_honest38]; exact (source_cover35 s store).trans (sourceAddresses_sub57 s0 store (jointCoins62 u)))
    (fun _ _ => rfl) (Or.inl rfl) (by simpa only [Nat.zero_add,tape_joint63] using run_added)
  rw [erase_honest38] at plain
  have fit := memo_eval_fit64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    native (tapeOf58 u) (honestCallGuarded21 s store) (fun _ => none) 0 fits_added
  have out : (eval native (honestCallGuarded21 s store)).2 = r.out :=
    Option.some.inj (congrArg (fun z : List (Bytes × State) × Option CallResult21 => z.2) (fit.symm.trans plain))
  have terminal : r.out.outcome = .terminal tag := by rw [← out]; exact terminal_added
  rw [raw]
  simp only [emit62,terminal]

#print axioms sim_fits_terminal64
end PTOP.AspisPrivacyCertificate62
