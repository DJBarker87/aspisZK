import CoverPreludeCore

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

/-- Finite salt storage changes no field-source input. -/
theorem finiteReady_restrict21 (ready : Prelude.Ready) :
    restrictReady21 (finiteReady ready) = restrictReady21 ready := by
  cases ready with
  | mk payload c1 c2 ms ds => exact Eq.refl (⟨payload,ms,ds⟩ : Ready21)
#print axioms finiteReady_restrict21

/-- Generic word-retention core. Keep the oracle and lists abstract while
crossing the prelude wrappers, before substituting the long received lists. -/
theorem material_prelude_words (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets d.coins d.available = .ok sec)
    (fresh : ¬ ∃ old ∈ d.store, old.2 = sec.nonce)
    (material_success : ∀ ctx ns, ∃ ready : Prelude.Ready,
      (material H (eraseEncoder d.encoder) d.witness ctx sec ns).outcome = .Accepted ready ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords) :
    ∃ ready : Prelude.Ready,
      (eval H (preludeProgram14m d x)).2.outcome = .Accepted (finiteReady ready) ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = eraseEncoder d.encoder d.witness ⟨ready.maskWords⟩ ready.dWords := by
  let digest := answer H (.statement x.pubBytes)
  let ctx : Context := ⟨digest,answer H (.precommit x.pubBytes d.variant digest sec.nonce),sec.nonce⟩
  let ns := d.store ++ [(digest,sec.nonce)]
  obtain ⟨ready,hm,hms,hds,hpay⟩ := material_success ctx ns
  have accepted : (prelude ⟨x,d.variant⟩ d.witness d.coins H
      (eraseEncoder d.encoder) d.available d.store).outcome = .Accepted ready := by
    apply prelude_of_material H ⟨x,d.variant⟩ d.witness d.coins
      (eraseEncoder d.encoder) d.available d.store sec ready hsec fresh
    dsimp only
    dsimp only [ctx,ns,digest] at hm
    exact hm
  exact ⟨ready,eval_prelude_accepted d x H ready accepted,hms,hds,hpay⟩

end ManySpend.Cover
end
#print axioms ManySpend.Cover.material_prelude_words
