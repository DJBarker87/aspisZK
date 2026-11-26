import AspisPrivacyCertificate62b

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeReplayX PTOP.ComposeFactor38P
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P
open PTOP.ComposeWidths35P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

section Run
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State}
  (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
  (k : Nat) (st : Store)
  (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
  (pub : Publication)
  (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (attemptData7 (backbone21 s).data k st) pub)

set_option hygiene false in
local notation "H" => sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
set_option quotPrecheck false in
set_option hygiene false in
local notation "L" => replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
  (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)
  (trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2)

include reached q

/-- Every carried answer equals the one run oracle at its address. No added premise. -/
theorem replay_answers62 : ∀ e ∈ L, H e.1 = e.2 := by
  intro e he
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member t G k st reached pub q e he
  have hh := hash_events38 s store sigma (fun _ ra => rhoT38 s store t ra) G.g G.hg ev hm
  rw [ha,hv] at hh
  exact hh

/-- Duplicate addresses in the carried list have equal answers. No added premise. -/
theorem replay_duplicates62 : ∀ e ∈ L, ∀ f ∈ L, e.1 = f.1 → e.2 = f.2 := by
  intro e he f hf ha
  have h1 := replay_answers62 t G k st reached pub q e he
  have h2 := replay_answers62 t G k st reached pub q f hf
  rw [ha] at h1
  exact h1.symm.trans h2

/-- Decoder lookup has exact pair membership on the collision-free run. -/
theorem replay_decoder_iff62 (S : Bytes → Prop) (a : Bytes) (b : State) :
    detOfLog39 S L a = some b ↔ ¬S a ∧ (a,b) ∈ L :=
  detOfLog_mem62 S L (replay_duplicates62 t G k st reached pub q) a b

/-- Carried pairs are reads of the original call; no replay query charge is
removed here. This containment alone is not a game-Hit transport. -/
theorem replay_cached62 : ∀ e ∈ L, G.g.cache (enc38 s store e.1) = some e.2 := by
  intro e he
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member t G k st reached pub q e he
  have hc := cache_events38 (sourceShared35 s store) (enc38 s store)
    (fun _ ra => rhoT38 s store t ra) sigma 28427056 0 (guarded33 s store)
    (fun _ => none) G.g (by intro a ha b hb; cases hb) G.hg ev hm
  have had := evs_addr38 (sourceShared35 s store) (enc38 s store)
    (fun _ ra => rhoT38 s store t ra) sigma 28427056 0 (guarded33 s store)
    (fun _ => none) G.g G.hg ev hm
  rw [had,ha,hv] at hc
  exact hc

end Run
#print axioms replay_answers62
#print axioms replay_duplicates62
#print axioms replay_decoder_iff62
#print axioms replay_cached62
end PTOP.AspisPrivacyCertificate62
