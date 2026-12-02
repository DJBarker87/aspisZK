import AspisPrivacyCertificate63_69k

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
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

/-- The output determined by a terminal tag or a nonpublication outcome. -/
def nonpublishedView69 {Pi : Type} : CallOutcome21 → Observation31 (Pi × List (Bytes × State))
  | .terminal tag => .inl tag
  | _ => .inr none

/-- General nonpublication output identity at the actual source hash.
The ADDED antecedent is the displayed local native outcome fact. -/
theorem native_nonpublished_sim69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      some (nonpublishedView69 (eval (nativeHash68 s0 store x u)
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome) := by
  obtain ⟨r,run_added,raw_added⟩ := raw_position63 s0 store publish0 x u
  let s := withCoins50 s0 (jointCoins62 u)
  have plain_added := run_posRun58 (S57 s0 store) (enc57 s0 store) (AD57 s0 store)
    s0.publicInput.pubBytes (sharedHash62 s0 store x) (enc57_injective63 s0 store)
    (enc57_mem_S s0 store) (sharedContext (S57 s0 store) x)
    (fun b hb shared_added => shared_faithful63 s0 store x b shared_added)
    (tapeOf58 u) 28423216 0 (guarded33 s store) (fun _ => none) (fun _ => none) r
    (by rw [erase_honest38]; exact (source_cover35 s store).trans (sourceAddresses_sub57 s0 store (jointCoins62 u)))
    (fun _ _ => rfl) (Or.inl rfl) (by simpa only [Nat.zero_add,tape_joint63] using run_added)
  rw [erase_honest38] at plain_added
  have fits_added := sim_log_fits68 s0 store publish0 (sharedHash62 s0 store x) u
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
    (eval (nativeHash68 s0 store x u) (honestCallGuarded21 s store)).1 at log_added
  rw [log_added] at fits_added
  have fit_added := memo_eval_fit64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
    (nativeHash68 s0 store x u) (tapeOf58 u) (honestCallGuarded21 s store) (fun _ => none) 0 fits_added
  have out_added : (eval (nativeHash68 s0 store x u) (honestCallGuarded21 s store)).2 = r.out :=
    Option.some.inj (congrArg (fun z : List (Bytes × State) × Option CallResult21 => z.2)
      (fit_added.symm.trans plain_added))
  rw [out_added] at nonpublished_added ⊢
  rw [raw_added]
  cases outcome_added : r.out.outcome with
  | published k p => exact False.elim (nonpublished_added k p outcome_added)
  | exhausted => simp only [emit62,outcome_added,nonpublishedView69]
  | invalidPublic => simp only [emit62,outcome_added,nonpublishedView69]
  | invalidVariant => simp only [emit62,outcome_added,nonpublishedView69]
  | terminal tag => simp only [emit62,outcome_added,nonpublishedView69]

#print axioms native_nonpublished_sim69
end PTOP.AspisPrivacyCertificate62
