import AspisPrivacyCertificate63_70c
import ComposeReplayXvs

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The native anchor is fixed by the shared table, on every joint point. -/
theorem native_anchor70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    nativeHash68 s0 store x u s0.publicInput.pubBytes = x (anchor57 s0 store) := by
  exact sourceHash_anchorX (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))

/-- Exact dependency reduction for the general publishing output. ADDED
publication equality and displayed reader equalities are local obligations,
not claimed native suppliers. Nonce and anchor agreement are supplied here. -/
theorem published_output_dependencies70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (k : Fin 8) (p q : Publication)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (left_published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p)
    (right_published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val q)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (publication_added : p = q)
    (readers_added : ∀ c ∈ replayCoordinates70 p,
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
      nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 := by
  subst q
  have nonce_added := published_nonce_overlap69 s0 store publish0 x u v k p
    class_added left_published_added overlap_added
  have replay_added := replayLog_dependencies70 s0.publicInput p s0.variant
    (x (anchor57 s0 store)) (v (.inr (k,.nonce)))
    (nativeReader62 (nativeHistory68 s0 store x u) k.val)
    (nativeReader62 (nativeHistory68 s0 store x v) k.val)
    (nativeReader62 (nativeHistory68 s0 store x u) k.val)
    (nativeReader62 (nativeHistory68 s0 store x v) k.val)
    (by
      intro i hi
      exact readers_added (transcriptCoordinateX i)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))))
    (fun c hc => readers_added c (List.mem_append_left _ (List.mem_append_right _ hc)))
    (readers_added (.precommit,0) (by simp [replayCoordinates70]))
    (readers_added (.sourceBinding,1) (by simp [replayCoordinates70]))
  rw [sim_published_replay69 s0 store publish0 x u k p left_published_added,
    sim_published_replay69 s0 store publish0 x v k p right_published_added,
    native_anchor70,native_anchor70,nonce_added,replay_added]

#print axioms native_anchor70
#print axioms published_output_dependencies70
end PTOP.AspisPrivacyCertificate62
