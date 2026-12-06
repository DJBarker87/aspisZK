import AspisPublicationNative

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeReplayX
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate39P
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- List representation of the native replay decoder's programmed pairs.
Exact duplicate pairs are coalesced. The shared anchor is never programmed.
Conflicting aliases require native oracle faithfulness, not overwriting. -/
def patches (anchor : Bytes) (rs : List (Bytes × State)) : List (Bytes × State) :=
  (rs.filter (fun e => decide (e.1 ≠ anchor))).eraseDups

/-- Oracle-relative exposure. This is deliberately not mis-typed as the
revision-2 pure exposed field: that final verifier-program join is owed. -/
def exposedAt (decode : Decoder) (H : Hash) (p : Publication) : List Bytes :=
  (replay decode H p).map Prod.fst

theorem patches_mem (anchor : Bytes) (rs : List (Bytes × State)) (e : Bytes × State) :
    e ∈ patches anchor rs ↔ e ∈ rs ∧ e.1 ≠ anchor := by
  simp only [patches,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]

theorem patches_no_anchor (anchor : Bytes) (rs : List (Bytes × State)) :
    ∀ e ∈ patches anchor rs, e.1 ≠ anchor := by
  intro e he
  exact ((patches_mem anchor rs e).mp he).2

/-- The native det62 is exactly the partial map represented by patches,
provided the replay is oracle-faithful. All consistency comes from H. -/
theorem patches_decoder (H : Hash) (anchor : Bytes) (rs : List (Bytes × State))
    (faithful : ∀ e ∈ rs, H e.1 = e.2) (a : Bytes) (b : State) :
    detOfLog39 (fun q => q = anchor) rs a = some b ↔ (a,b) ∈ patches anchor rs := by
  rw [detOfLog_mem62 (fun q => q = anchor) rs]
  · rw [patches_mem]
    tauto
  · intro e he f hf eq
    exact (faithful e he).symm.trans ((congrArg H eq).trans (faithful f hf))

theorem patches_contained (decode : Decoder) (H : Hash) (p : Publication)
    (rs : List (Bytes × State)) (recover : replay decode H p = rs) :
    ∀ e ∈ patches p.statement.pubBytes rs, e.1 ∈ exposedAt decode H p := by
  intro e he
  unfold exposedAt
  rw [recover]
  exact List.mem_map.mpr ⟨e,((patches_mem _ rs e).mp he).1,rfl⟩

def simPatches {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : List (Bytes × State) :=
  match (sim62 s0 store id (sharedHash62 s0 store x) u).2 with
  | none => []
  | some o => patches s0.publicInput.pubBytes (outputReads62 o)

/-- Patch containment for an actual successful Aspis simulator output.
No additional replay agreement, Good, or distinctness premise is assumed.
The only external refinement premise is the named parser round trip. -/
theorem sim_patches_contained {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8)
    (pub : PVSim.Causal.Publication) (decode : Decoder) (serialize : Serializer8)
    (parser : ParserRoundTrip decode serialize s0.variant)
    (published : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∀ e ∈ simPatches s0 store x u,
      e.1 ∈ exposedAt decode (nativeHash68 s0 store x u)
        (wire serialize s0.publicInput pub (u (.inr (k,.nonce)))) := by
  unfold simPatches
  rw [sim_published_replay69 s0 store id x u k pub published]
  dsimp only [outputReads62,id_eq]
  exact patches_contained decode (nativeHash68 s0 store x u) _ _
    (sim_recovery s0 store x u k pub decode serialize parser published)

theorem sim_patches_no_anchor {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ∀ e ∈ simPatches s0 store x u, e.1 ≠ s0.publicInput.pubBytes := by
  unfold simPatches
  split
  · simp only [List.not_mem_nil,false_implies,implies_true]
  · exact patches_no_anchor _ _

#print axioms patches_mem
#print axioms patches_no_anchor
#print axioms patches_decoder
#print axioms patches_contained
#print axioms sim_patches_contained
#print axioms sim_patches_no_anchor
end ManySpend2.AspisPublication
