import AspisPublicationPublicReplay
import HonestCallProgrammed

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeReplayX
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP
open HonestCall.Rev2
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Native publishing supplies guard and record alignment. No extra public
point, shape, width, distinctness, or probabilistic hypothesis is added. -/
theorem native_replay_no_public {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (k : Nat) (pub : PVSim.Causal.Publication)
    (published : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    ∀ e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k), ¬ PublicShape e.1 := by
  obtain ⟨precheck,_,_,_⟩ := native_published_stage63 s store H k pub published
  exact replay_not_public s.publicInput (Bool.and_eq_true_iff.mp precheck).2 _ _ _ _ _ _
    (native_records_aligned69 H s store k pub published)

/-- Unconditional native simulator fact, including bottom, failures and
collision tapes: NO programmed pair is a public point of ANY valid call. -/
theorem sim_patches_no_public {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ∀ e ∈ simPatches s0 store x u, ¬ PublicShape e.1 := by
  unfold simPatches
  rw [sim_native_emission69 s0 store id x u]
  dsimp only
  cases branch : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome <;>
    simp only [nativeEmitX62,branch,outputReads62]
  case published k pub =>
    split_ifs with hk
    · intro e he
      have member := ((patches_mem _ _ e).mp he).1
      exact native_replay_no_public (withCoins50 s0 (jointCoins62 u)) store
        (nativeHash68 s0 store x u) k pub branch e member
    · intro e he
      exact False.elim (List.not_mem_nil (((patches_mem _ _ e).mp he).1))
  all_goals
    intro e he
    exact False.elim (List.not_mem_nil (((patches_mem _ _ e).mp he).1))

/-- The cross-call form needed by the refined reuse event. Repeated requests
are permitted and no equality/distinctness condition on statements is used. -/
theorem sim_patches_disjoint_public_points {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (other : AspisRR.Public) (validOther : sourcePublicCheck other = true) :
    ∀ e ∈ simPatches s0 store x u, e.1 ≠ other.pubBytes := by
  intro e he eq
  apply sim_patches_no_public s0 store x u e he
  rw [eq]
  exact public_shape other validOther

/-- Shared/public points in any installed table with this invariant are
answered from the base oracle by the actual revision-2 effective function. -/
theorem effective_public (ps : List (Bytes × State × Nat)) (base : Bytes → State)
    (q : Bytes) (isPublic : PublicShape q)
    (invariant : ∀ e ∈ ps, ¬ PublicShape e.1) : effective ps base q = base q := by
  have absent : findPatch ps q = none := by
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      have neq : p.1 ≠ q := by
        intro eq
        apply invariant p (List.mem_cons_self)
        rw [eq]
        exact isPublic
      simp only [findPatch,if_neg neq]
      exact ih (fun e he => invariant e (List.mem_cons_of_mem _ he))
  simp only [effective,absent]

#print axioms native_replay_no_public
#print axioms sim_patches_no_public
#print axioms sim_patches_disjoint_public_points
#print axioms effective_public
end ManySpend2.AspisPublication
