import CoverPreludeWordsCore

/-! Selected field masks are retained by a real byte-oracle prelude. This is
an execution construction, not merely an arbitrary labelled-answer path. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic18P
open PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P PTOP.ComposeInstance44P
open PTOP.ComposeFactor33P PTOP.LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode stream publicJoint jointOf23

/-- Entropy and a fresh nonce are sufficient to execute ANY successful pair
of received tapes, with precisely those retained words. -/
theorem selected_words_prelude (d : AttemptData) (x : AspisRR.Public)
    (sec : Secrets) (hsec : getSecrets d.coins d.available = .ok sec)
    (fresh : ¬ ∃ old ∈ d.store, old.2 = sec.nonce)
    (u : ReceivedTape18 42690 8192) (raw : RawWords18)
    (success : receivedPair18 zero zero 42690 8192 u = some raw) :
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d x)).2.outcome = .Accepted (finiteReady ready) ∧
      ready.maskWords = List.ofFn (fun i => (raw.1 i).val) ∧
      ready.dWords = List.ofFn (fun i => (raw.2 i).val) ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords := by
  let H := pairedTapeHash 42690 8192 u
  refine ⟨H,material_prelude_words d x H sec _ _ hsec fresh ?_⟩
  intro ctx ns
  exact pairedTapeHash_material u raw success (eraseEncoder d.encoder) d.witness ctx sec ns


end ManySpend.Cover
end
#print axioms ManySpend.Cover.selected_words_prelude
