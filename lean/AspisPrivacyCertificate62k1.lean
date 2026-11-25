import AspisPrivacyCertificate62k0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeReplayX PTOP.ComposeFactor38P
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P
open PTOP.ComposeWidths35P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Oracle-relative reconstruction in the X ordering, using the carried
transcript answers and the public opening data. -/
def reconstructReads62 (H : Hash) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (answers : List State) : List (Bytes × State) :=
  transcriptReads10 x ⟨p,answers⟩ ++ leafReads10 x ⟨p,answers⟩ ++
    replayLog39 H x (pubPaths62 p) ++ headReads51 H x variant pv nonce

/-- ADDED named premise `faithful_added` supplies all original candidate
answers; it is discharged by the concrete trace theorem below. -/
theorem reconstruct_eqX62 (H : Hash) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc : PTOP.ComposeChallenge40P.Reader40)
    (tr : Block33 → Nat → State)
    (faithful_added : ∀ e ∈ replayLogX x p variant pv nonce tc tr, H e.1 = e.2) :
    reconstructReads62 H x p variant pv nonce (transcriptAnswersX tc) =
      replayLogX x p variant pv nonce tc tr := by
  have hf := forest_replay62 x H tr p (fun e he => faithful_added e (by
    simp only [replayLogX,List.mem_append]; tauto))
  have hh := head_replay62 x H variant pv nonce tr (fun e he => faithful_added e (by
    simp only [replayLogX,List.mem_append]; tauto))
  simp only [reconstructReads62,replayLogX,transcriptLogX,hf,hh]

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

/-- The original internal trace's pure oracle answers every X replay pair.
This is concrete containment, with no added replay-readback premise. -/
theorem replay_trace_answers62 : ∀ e ∈ L,
    traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val))) e.1 = e.2 := by
  intro e he
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member t G k st reached pub q e he
  have hr := traceHash_run62 G ev hm
  rw [ha,hv] at hr
  exact hr

/-- The X replay list is reconstructed from the original internal trace
oracle; only its transcript answer list is supplied separately here. -/
theorem reconstruct_trace_eq62 :
    reconstructReads62 (traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val))))
      s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (transcriptAnswersX (tcReader40 (guarded33 s store)
        (t ⟨k%8,Nat.mod_lt _ (by omega)⟩).1)) = L :=
  reconstruct_eqX62 _ _ _ _ _ _ _ _ (replay_trace_answers62 t G k st reached pub q)

/-- Every reconstructed pair is literally a read of the original call.
No observer charge is removed without this list inclusion. -/
theorem reconstruct_trace_sub62 : ∀ e ∈
    reconstructReads62 (traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val))))
      s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (transcriptAnswersX (tcReader40 (guarded33 s store)
        (t ⟨k%8,Nat.mod_lt _ (by omega)⟩).1)),
    e ∈ G.g.evs.map (fun ev => (ev.ra.2,ev.val)) := by
  rw [reconstruct_trace_eq62 t G k st reached pub q]
  intro e he
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member t G k st reached pub q e he
  exact List.mem_map.mpr ⟨ev,hm,Prod.ext ha hv⟩

end Run
#print axioms reconstruct_eqX62
#print axioms replay_trace_answers62
#print axioms reconstruct_trace_eq62
#print axioms reconstruct_trace_sub62
end PTOP.AspisPrivacyCertificate62
