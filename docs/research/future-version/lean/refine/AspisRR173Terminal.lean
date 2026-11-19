import AspisRR173Inventory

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
  Round163Core.jointRun Round168.Fixed.callCode Round168.Fixed.campaign

/-- Every saved leaf in the indexed tree has its exact address and answer;
this strengthens the older metadata-only inventory without changing it. -/
theorem indexed_saved_exact (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (root : State) (n i off : Nat) (t : Tree) (l : Leaf) (v : State)
    (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ Round163Core.indexedEvents σ b H root n i off) :
    l = Round163Core.indexedLeaf σ b l.position
      (H (Round163Core.indexedAddress σ b l.position)) root := by
  induction n generalizing i off with
  | zero =>
    cases List.mem_singleton.mp mem
    rw [Round163Core.indexedValue]
    rfl
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact ih (2*i) off left
      · exact ih (2*i+1) (off+Round89.cellCount n) right
    · cases List.mem_singleton.mp last

theorem joint_saved_exact (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (Round163Core.jointRun σ b n H x) t l) :
    l = callLeaf σ b H n l.position := by
  obtain ⟨v,p,c,o,mem⟩ := saved
  simp only [Round163Core.jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [Round163Core.indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | bad
    · exact indexed_saved_exact σ b H _ n 0 0 t l v p c o tree
    · cases bad
  · obtain ⟨q,_,eq⟩ := List.mem_map.mp ordinary
    cases eq

/-- Full saved-leaf inventory on the actual campaign, with arbitrary
submission and decoder. Neither a submitted-byte nor a query premise occurs. -/
theorem campaign_saved_exact (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (Round168.Fixed.campaign tape f D)).2.2.2 t l) :
    ∃ a : Fin 2, ∃ p : Fin Round168.Fixed.L, l = leafAt tape H a p := by
  obtain ⟨v,mem,sv⟩ := saved
  rw [(Round168.Fixed.actual tape f D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · rw [(Round168.Fixed.tracked_source tape H).2.2.1] at sv
    have facts := Round163Core.joint_saved_meta _ _ H 18 _ t l sv
    refine ⟨0,⟨l.position,facts.2.2.2⟩,?_⟩
    exact joint_saved_exact _ _ H 18 _ t l sv
  · rw [(Round168.Fixed.tracked_source tape H).2.2.2] at sv
    have facts := Round163Core.joint_saved_meta _ _ H 18 _ t l sv
    refine ⟨1,⟨l.position,facts.2.2.2⟩,?_⟩
    exact joint_saved_exact _ _ H 18 _ t l sv

/-- Pointwise terminal-arm inclusion in a window of the exact eligible
inventory at the original END cut. This is not yet an independent-label law. -/
theorem terminal_eligible_window (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State)
    (arm : Round164.TerminalArm D (run H (Round168.Fixed.campaign tape f D))) :
    ∃ (a : Fin 2) (p : Fin Round168.Fixed.L) (input : Bytes) (answer : State),
      p ∈ eligible tape H a ∧
      (input,answer) ∈ (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 ∧
      Round56.SuppliedLabel input (leafAt tape H a p).label := by
  let z := run H (Round168.Fixed.campaign tape f D)
  obtain ⟨parsed,q,kind,k,v,id,t,candidate,_,preimage⟩ := arm
  obtain ⟨event,l,input,answer,read,hi,logged,window,unseen⟩ :=
    Round132.preimage_terminal_window D z parsed q kind k v id t candidate preimage
  have saved : Round67.HonestSave z.2.2.2 t l := by
    refine ⟨v,List.mem_of_getElem? candidate.2.2.2.1,?_⟩
    obtain ⟨fallback,pole,commit,origin,hit,_⟩ := read
    exact ⟨fallback,pole,commit,origin,List.mem_of_getElem? hit⟩
  obtain ⟨a,p,eq⟩ := campaign_saved_exact tape f D H t l saved
  subst l
  refine ⟨a,p,input,answer,?_,logged,window⟩
  simp only [eligible,Finset.mem_filter,Finset.mem_univ,true_and]
  intro known
  apply unseen
  apply (Round132.mem_shownFor _ _ _).mpr
  rw [← hi]
  exact (campaign_known_cut tape f D H _ _).mpr known

/-- Collision exclusion is retained as a conjunction; no conditioning or
renormalization is used for the terminal inclusion or the B census. -/
theorem charged_terminal_census (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (charged : Round170.chargedTerminal D iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligible tape H a).card) = 524284 ∧
    ∃ (a : Fin 2) (p : Fin Round168.Fixed.L) (input : Bytes) (answer : State),
      p ∈ eligible tape H a ∧
      (input,answer) ∈ (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 ∧
      Round56.SuppliedLabel input (leafAt tape H a p).label :=
  ⟨campaign_B tape f D iv H charged.2,terminal_eligible_window tape f D H charged.1⟩

#print axioms indexed_saved_exact
#print axioms joint_saved_exact
#print axioms campaign_saved_exact
#print axioms terminal_eligible_window
#print axioms charged_terminal_census
end AspisRR.Round173
end
