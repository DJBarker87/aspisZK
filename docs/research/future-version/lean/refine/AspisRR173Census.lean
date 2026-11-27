import AspisRR173Phases
import AspisRR170TreeBoundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.indexedBuild Round163Core.jointRun

/-- Visibility of a replay is exactly its opening list when every opening
has a save. The save condition is discharged below for the concrete tree. -/
theorem replay_visible (x : Public) (h : History) (r : SRun) (after : List (Bytes × State))
    (saved : ∀ l ∈ Round71.openings r, ∃ t, Round49.Saved r t l) (l : Leaf) :
    Round56.Visible ⟨x,h,Round47.replay x h r,after⟩ l ↔ l ∈ Round71.openings r := by
  have exactVis := Round58.visible_exact x h (Round47.replay x h r) l
  change l ∈ (Round71.openings r).filter
    (fun l => l.saved ∈ Round47.trace x h (Round47.replay x h r)) ↔ _ at exactVis
  change Round56.Visible ⟨x,h,Round47.replay x h r,[]⟩ l ↔ _
  rw [← exactVis]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.left
  · intro mem
    obtain ⟨t,sv⟩ := saved l mem
    exact ⟨mem,Round155.saved_trace x h r t l sv⟩

def callLeaf (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n p : Nat) : Leaf :=
  Round163Core.indexedLeaf σ b p (H (Round163Core.indexedAddress σ b p))
    (Round163Core.indexedValue σ b H n 0)

theorem joint_visible (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (h : History) (agree : TableAgrees H h.table)
    (result : Reply) (after : List (Bytes × State)) (l : Leaf) :
    Round56.Visible ⟨x,h,Round47.replay x h
      {Round163Core.jointRun σ b (n+1) H x with result := result},after⟩ l ↔
      l = callLeaf σ b H (n+1) 0 ∨ l = callLeaf σ b H (n+1) 1 := by
  let r := {Round163Core.jointRun σ b (n+1) H x with result := result}
  have opens : Round71.openings r = [callLeaf σ b H (n+1) 0,callLeaf σ b H (n+1) 1] :=
    Round163Core.joint_openings σ b (n+1) H x
  have saved : ∀ l ∈ Round71.openings r, ∃ t, Round49.Saved r t l := by
    intro q mem
    rw [opens] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.C1,Round163Core.joint_saved σ b H (n+1) x h agree 0 _
        (Round163Core.indexed_first σ b H _ (n+1))⟩
    · exact ⟨.C1,Round163Core.joint_saved σ b H (n+1) x h agree 1 _
        (Round163Core.indexed_second σ b H _ n)⟩
  rw [replay_visible x h r after saved l,opens]
  simp only [List.mem_cons,List.not_mem_nil,or_false]

/-- Exactly the two completed invocations at the terminal cut, omitting
only their irrelevant after-logs. -/
def callAt (tape : Nat → State) (H : Bytes → State) (a : Fin 2) : Invocation SRun :=
  let h := Round168.Fixed.historyFor tape H a.val
  let σ := Round168.Fixed.salts tape h
  let b := Round156.base a.val
  ⟨Round155.fixedPublic,h,
    Round47.replay Round155.fixedPublic h
      {Round163Core.jointRun σ b 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic
          (Round163Core.indexedValue σ b H 18 0))},[]⟩

def leafAt (tape : Nat → State) (H : Bytes → State) (a : Fin 2) (p : Fin Round168.Fixed.L) : Leaf :=
  callLeaf (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) H 18 p.val

theorem callAt_visible (tape : Nat → State) (H : Bytes → State) (a : Fin 2) (l : Leaf) :
    Round56.Visible (callAt tape H a) l ↔
      l = leafAt tape H a ⟨0,by decide⟩ ∨ l = leafAt tape H a ⟨1,by decide⟩ := by
  have agree : TableAgrees H (Round168.Fixed.historyFor tape H a.val).table := by
    have casesA : a.val = 0 ∨ a.val = 1 := by omega
    rcases casesA with eq | eq
    · simpa only [Round168.Fixed.historyFor,eq,ite_true] using
        (Round168.Fixed.histories_agree tape H).1
    · simpa only [Round168.Fixed.historyFor,eq,show (1:Nat) ≠ 0 from by omega,ite_false] using
        (Round168.Fixed.histories_agree tape H).2
  exact joint_visible _ _ H 17 _ _ agree _ _ l

/-- KnownLabel is an instance-indexed union; the other call's openings
cannot make this call's labels known. -/
theorem pair_known (tape : Nat → State) (H : Bytes → State) (a : Fin 2) (label : State) :
    Round59.KnownLabel [callAt tape H 0,callAt tape H 1]
      (Round156.base a.val).instanceId label ↔
    label = (leafAt tape H a ⟨0,by decide⟩).label ∨
      label = (leafAt tape H a ⟨1,by decide⟩).label := by
  have owner (b : Fin 2) (l : Leaf) (vis : Round56.Visible (callAt tape H b) l)
      (id : l.instanceId = (Round156.base a.val).instanceId) : a = b := by
    rcases (callAt_visible tape H b l).mp vis with rfl | rfl
    all_goals
      apply Fin.ext
      exact (congrArg CommitmentId.attempt id).symm
  constructor
  · rintro ⟨k,v,l,bound,hit,visible,id,lab⟩
    have casesK : k = 0 ∨ k = 1 := by change k < 2 at bound; omega
    rcases casesK with rfl | rfl
    · cases Option.some.inj hit
      have ae := owner 0 l visible id
      subst a
      rcases (callAt_visible tape H 0 l).mp visible with eq | eq
      · exact Or.inl (lab.symm.trans (congrArg Leaf.label eq))
      · exact Or.inr (lab.symm.trans (congrArg Leaf.label eq))
    · cases Option.some.inj hit
      have ae := owner 1 l visible id
      subst a
      rcases (callAt_visible tape H 1 l).mp visible with eq | eq
      · exact Or.inl (lab.symm.trans (congrArg Leaf.label eq))
      · exact Or.inr (lab.symm.trans (congrArg Leaf.label eq))
  · intro known
    have casesA : a = 0 ∨ a = 1 := by
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr (Fin.ext eq)
    rcases casesA with rfl | rfl
    · rcases known with known | known
      · exact ⟨0,callAt tape H 0,leafAt tape H 0 ⟨0,by decide⟩,by simp only [List.length_cons,List.length_nil]; omega,rfl,
          (callAt_visible tape H 0 _).mpr (Or.inl rfl),rfl,known.symm⟩
      · exact ⟨0,callAt tape H 0,leafAt tape H 0 ⟨1,by decide⟩,by simp only [List.length_cons,List.length_nil]; omega,rfl,
          (callAt_visible tape H 0 _).mpr (Or.inr rfl),rfl,known.symm⟩
    · rcases known with known | known
      · exact ⟨1,callAt tape H 1,leafAt tape H 1 ⟨0,by decide⟩,by simp only [List.length_cons,List.length_nil]; omega,rfl,
          (callAt_visible tape H 1 _).mpr (Or.inl rfl),rfl,known.symm⟩
      · exact ⟨1,callAt tape H 1,leafAt tape H 1 ⟨1,by decide⟩,by simp only [List.length_cons,List.length_nil]; omega,rfl,
          (callAt_visible tape H 1 _).mpr (Or.inr rfl),rfl,known.symm⟩

/-- KnownLabel depends on the completed calls, not their after-logs. -/
theorem known_members (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) :
    Round59.KnownLabel calls id label ↔
      ∃ v ∈ calls, ∃ l, Round56.Visible v l ∧ l.instanceId = id ∧ l.label = label := by
  constructor
  · rintro ⟨k,v,l,_,hit,vis,hi,hl⟩
    exact ⟨v,List.mem_of_getElem? hit,l,vis,hi,hl⟩
  · rintro ⟨v,mem,l,vis,hi,hl⟩
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨k,v,l,(List.getElem?_eq_some_iff.mp hit).1,hit,vis,hi,hl⟩

def cutCore (calls : List (Invocation SRun)) := calls.map fun v => {v with after := []}

theorem known_cut_core (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) :
    Round59.KnownLabel (cutCore calls) id label ↔ Round59.KnownLabel calls id label := by
  rw [known_members,known_members]
  constructor
  · rintro ⟨v,mem,l,vis,hi,hl⟩
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp mem
    exact ⟨w,wm,l,vis,hi,hl⟩
  · rintro ⟨v,mem,l,vis,hi,hl⟩
    exact ⟨{v with after := []},List.mem_map.mpr ⟨v,mem,rfl⟩,l,vis,hi,hl⟩

/-- The pre-terminal KnownLabel cut is exactly the two modeled calls;
no assumption about the submitted proof is used. -/
theorem campaign_known_cut (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (id : CommitmentId) (label : State) :
    Round59.KnownLabel (run H (Round168.Fixed.campaign tape f D)).2.2.2 id label ↔
      Round59.KnownLabel [callAt tape H 0,callAt tape H 1] id label := by
  rw [← known_cut_core]
  have eq : cutCore (run H (Round168.Fixed.campaign tape f D)).2.2.2 =
      [callAt tape H 0,callAt tape H 1] := by
    rw [(Round168.Fixed.actual tape f D H).2.2]
    simp only [cutCore,List.map_cons,List.map_nil]
    rw [(Round168.Fixed.tracked_source tape H).2.2.1,
      (Round168.Fixed.tracked_source tape H).2.2.2]
    rfl
  rw [eq]

/-- Eligible coordinates use the literal complement of KnownLabel. -/
def eligible (tape : Nat → State) (H : Bytes → State) (a : Fin 2) : Finset (Fin Round168.Fixed.L) :=
  Finset.univ.filter fun p => ¬ Round59.KnownLabel [callAt tape H 0,callAt tape H 1]
    (Round156.base a.val).instanceId (leafAt tape H a p).label

theorem eligible_exact (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (distinct : Function.Injective (fun p => (leafAt tape H a p).label)) :
    eligible tape H a = Finset.univ \ {⟨0,by decide⟩,⟨1,by decide⟩} := by
  ext p
  simp only [eligible,Finset.mem_filter,Finset.mem_univ,true_and,pair_known,
    Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  rw [distinct.eq_iff,distinct.eq_iff]

theorem eligible_count (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (distinct : Function.Injective (fun p => (leafAt tape H a p).label)) :
    (eligible tape H a).card = 262142 := by
  rw [eligible_exact tape H a distinct,Finset.card_sdiff,Finset.inter_univ]
  simp only [Finset.card_univ,Fintype.card_fin]
  have two : ({(⟨0,by decide⟩ : Fin Round168.Fixed.L),(⟨1,by decide⟩ : Fin Round168.Fixed.L)} : Finset (Fin Round168.Fixed.L)).card = 2 := by simp
  rw [two]
  rfl

#print axioms known_members
#print axioms known_cut_core
#print axioms campaign_known_cut
#print axioms replay_visible
#print axioms joint_visible
#print axioms callAt_visible
#print axioms pair_known
#print axioms eligible_exact
#print axioms eligible_count
end AspisRR.Round173
end
