import CoverJointOracle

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

/-- Symbolic prelude core, with the oracle kept abstract through the
reservation and material wrappers. -/
theorem prelude_of_material (H : Hash) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (ready : Prelude.Ready)
    (hsec : getSecrets coins available = .ok sec)
    (fresh : ¬ ∃ old ∈ store, old.2 = sec.nonce)
    (hm : (material H enc w
      ⟨answer H (.statement st.pub.pubBytes),
        answer H (.precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce),sec.nonce⟩
      sec (store ++ [(answer H (.statement st.pub.pubBytes),sec.nonce)])).outcome = .Accepted ready) :
    (prelude st w coins H enc available store).outcome = .Accepted ready := by
  unfold prelude
  rw [hsec]
  dsimp only
  have hr : reserve (answer H (.statement st.pub.pubBytes)) sec.nonce store =
      some (store ++ [(answer H (.statement st.pub.pubBytes),sec.nonce)]) := by
    unfold reserve
    rw [if_neg fresh]
  rw [hr]
  exact hm

theorem eval_prelude_accepted (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (ready : Prelude.Ready)
    (ha : (prelude ⟨x,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
      d.available d.store).outcome = .Accepted ready) :
    (eval H (preludeProgram14m d x)).2.outcome = .Accepted (finiteReady ready) := by
  rw [preludeProgram14m,preludeCode_eval]
  simp only [finiteResult,finiteOutcome,ha]


end ManySpend.Cover
end
#print axioms ManySpend.Cover.prelude_of_material
#print axioms ManySpend.Cover.eval_prelude_accepted
