import AspisPrivacyCertificate62e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.ComposeReplayX PTOP.ComposeFactor38P
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P
open PTOP.ComposeWidths35P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Put an arbitrary role draw into the existing slice carrier. -/
def slices62 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (rho : Occurrence33 → State) : Fin 8 → Slice38 s store :=
  role_split33 (guarded33 s store) (fun r => rho (r.1.val,r.2.val))

theorem slices_on_roles62 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (rho : Occurrence33 → State) (r : Occurrence33) (hr : r ∈ roles33 (guarded33 s store)) :
    rhoT38 s store (slices62 s store rho) r = rho r := by
  have hb := roles_property33 (guarded33 s store) _ (guarded_range33 s store).1 r hr
  simp only [rhoT38,slices62,_root_.Equiv.symm_apply_apply]
  simp only [fullEncode33,indexEncode33,dif_pos (index_mem33 _ r hr),Nat.mod_eq_of_lt hb.2]

/-- The same global run, with its draw expressed in slices. No added premise. -/
def reslicedGlob62 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) : Glob38 s store sigma (rhoT38 s store (slices62 s store rho)) where
  g := G.g
  hg := by
    have agree := all_mono33 (guarded33 s store) (roles_all33 (guarded33 s store))
      (fun r hr => slices_on_roles62 s store rho r hr)
    exact (run_congr38 (sourceShared35 s store) (enc38 s store) sigma id
      (rhoT38 s store (slices62 s store rho)) rho 28427056 0 (guarded33 s store) (fun _ => none) agree).trans G.hg
  guard := G.guard
  precheck := G.precheck
  c2width := G.c2width
  safe := G.safe

section Run
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
  (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
  (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
  (pub : Publication)
  (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (attemptData7 (backbone21 s).data k st) pub)
include reached q

/-- The forward-cache conclusion on an arbitrary collision-free role run,
without a slice-draw restriction. No added lane hypothesis. -/
theorem replay_forward62 (S : Bytes → Prop) (a : Bytes) (b : State)
    (decoded :
      let t := slices62 s store rho
      let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
      detOfLog39 S (replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes)
        (s.data k).coins.1 (tcReader40 (guarded33 s store) (t ⟨k%8,Nat.mod_lt _ (by omega)⟩).1)
        (trAt50 s store (t ⟨k%8,Nat.mod_lt _ (by omega)⟩).2.2)) a = some b) :
    ¬S a ∧ a ∈ sourceAddresses35 s store ∧ G.g.cache (enc38 s store a) = some b := by
  have hd := detOfLog_some39 decoded
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member (slices62 s store rho) (reslicedGlob62 G)
    k st reached pub q (a,b) hd.2
  have hmem := cover38 s store sigma (fun _ ra => rho ra) G.g G.hg ev hm
  rw [ha] at hmem
  exact ⟨hd.1,hmem,replay_cached62 (slices62 s store rho) (reslicedGlob62 G)
    k st reached pub q (a,b) hd.2⟩
end Run

#print axioms slices_on_roles62
#print axioms reslicedGlob62
#print axioms replay_forward62
end PTOP.AspisPrivacyCertificate62
