import AspisRR155Witness

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem step_save_preserves (x : Public) (s : Acc) (e : Event) (l : Leaf)
    (saved : l.saved ∈ s.tr) : l.saved ∈ (PVSim.Round23.step x s e).tr := by
  cases e with
  | save m => exact List.mem_append_left _ saved
  | «prefix» a d b => exact (Round69.reads_save _ _ l).mpr saved
  | query f v p c o => exact (Round69.reads_save _ _ l).mpr saved
  | opening m =>
    cases hit : s.table m.address <;>
      simp [PVSim.Round23.step,hit,Round69.read_save,saved]

theorem events_save_preserves (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (saved : l.saved ∈ s.tr) : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr := by
  induction es generalizing s with
  | nil => exact saved
  | cons e es ih => exact ih _ (step_save_preserves x s e l saved)

theorem event_save_present (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (saved : .save l ∈ es) : l.saved ∈ (es.foldl (PVSim.Round23.step x) s).tr := by
  induction es generalizing s with
  | nil => cases saved
  | cons e es ih =>
    rcases List.mem_cons.mp saved with eq | mem
    · subst e
      exact events_save_preserves x _ es l (List.mem_append_right _ List.mem_cons_self)
    · exact ih _ mem

theorem saved_trace (x : Public) (h : History) (r : SRun) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : l.saved ∈ Round47.trace x h (Round47.replay x h r) := by
  obtain ⟨v,p,c,o,mem⟩ := saved
  apply event_save_present x ⟨h.table,[],[],[],false⟩ r.erase.events l
  exact List.mem_flatMap.mpr ⟨.commit t l v p c o,mem,by simp [SEvent.erase]⟩

theorem singleton_saving (x : Public) (h : History) (r : SRun) (after : List (Bytes × State))
    (t : Tree) (l : Leaf) (saved : Round49.Saved r t l) :
    Round71.k [⟨x,h,Round47.replay x h r,after⟩] 1 l.instanceId = 1 := by
  have sv := saved_trace x h r t l saved
  have one : Round71.savingCalls [⟨x,h,Round47.replay x h r,after⟩] 1 l.instanceId = {0} := by
    ext i
    simp only [Round71.savingCalls,Round42.savingCalls,Finset.mem_filter,Finset.mem_range,
      List.length_singleton,min_self,Finset.mem_singleton]
    constructor
    · rintro ⟨hi,_⟩; omega
    · intro eq; subst i
      refine ⟨by omega,l.root,l.position,l.label,?_⟩
      simpa only [Round71.traceAt,List.getElem?_cons_zero,Leaf.saved] using sv
  simp only [Round71.k,one,Finset.card_singleton]

/-- The genuine saving-call count is one on the completed inventory.
This statement deliberately does not assert that a selector returns it. -/
theorem actual_saving_count (base : Leaf) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round71.k (run H (campaign base D fixedPublic)).2.2.2 1 base.instanceId = 1 := by
  let h := sampledHistory (H [])
  let root := Round89.uniformValue base H 18
  let r := {Round89.jointRun base 18 H fixedPublic with result := some (proofInput fixedPublic root)}
  let c := Round47.replay fixedPublic h r
  let V := AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome fixedPublic c).forgery
  have call : (eval H (publishedCode base 0 fixedPublic h)).2 = c := by
    exact congrArg Prod.snd (source_eval base 18 0 H fixedPublic fixed_public_source h)
  rw [(actual base D fixedPublic H).2.2]
  change Round71.k [⟨fixedPublic,h,(eval H (publishedCode base 0 fixedPublic h)).2,_⟩] 1 _ = 1
  rw [call]
  have saved := (source_shape base 18 H fixedPublic fixed_public_source h (sampled_agrees H)).2.2.1
  change Round49.Saved (eval H (publishedCode base 0 fixedPublic h)).2.privateRun .C1
    (Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root) at saved
  rw [call] at saved
  exact singleton_saving fixedPublic h r _ .C1
    (Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root) saved

#print axioms step_save_preserves
#print axioms events_save_preserves
#print axioms event_save_present
#print axioms saved_trace
#print axioms singleton_saving
#print axioms actual_saving_count
end AspisRR.Round155
end
