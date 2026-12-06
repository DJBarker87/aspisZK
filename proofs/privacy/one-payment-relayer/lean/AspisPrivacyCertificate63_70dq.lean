import AspisPrivacyCertificate63_70dp

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P PTOP.ComposeReadback49cP PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The reached original folded stage supplies its physical native
coordinates and readers, retaining the exact input, events, payloads and
salts together. No stability or Good premise is needed. -/
theorem native_stage_folded_salt_coordinates70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) pub) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State),
      stage_added.op.tree = foldedEvents6 s.publicInput H d 18 ∧
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) ∧
      (∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        (∃ i : Fin 28423216, (nativeHistory68 s0 store x u)[i.val]? = some
          (((k,.opening,10+2*2^18+(PModel.offset 18 l+idx)),nativeTreeAddress36s s.publicInput H d .folded l idx),
            PModel.foldRow s.publicInput (foldedHash6 H) d l idx)) ∧
        nativeReader62 (nativeHistory68 s0 store x u) k .opening (10+2*2^18+(PModel.offset 18 l+idx)) =
          PModel.foldRow s.publicInput (foldedHash6 H) d l idx) ∧
      ∀ idx, idx < 2^18 →
        (∃ i : Fin 28423216, (nativeHistory68 s0 store x u)[i.val]? = some
          (((k,.opening,10+(2*idx+1)),(saltFrame H ctx seed 0x72 idx).address),d.salt idx)) ∧
        nativeReader62 (nativeHistory68 s0 store x u) k .opening (10+(2*idx+1)) = d.salt idx := by
  dsimp only
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨d,word,ctx,seed,tree_added,payload_added,salt_added,coordinates_added,salt_slots_added⟩ :=
    stage_folded_salt_coordinates70 H s k target pub stage_added
  refine ⟨d,word,ctx,seed,tree_added,payload_added,salt_added,?_,?_⟩
  · intro l idx lb ib
    exact native_after_slot70 s0 store x u k target precheck_added reached_added .opening (Or.inr (Or.inr rfl))
      _ _ (coordinates_added l idx lb ib)
  · intro idx bound_added
    exact native_after_slot70 s0 store x u k target precheck_added reached_added .opening (Or.inr (Or.inr rfl))
      _ _ (salt_slots_added idx bound_added)

#print axioms native_stage_folded_salt_coordinates70
end PTOP.AspisPrivacyCertificate62
