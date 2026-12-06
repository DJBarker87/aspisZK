import AspisRR157Budgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem indexed_saved_meta (b : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ indexedEvents b K root n i off) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = salt b l.position ∧
      l.position < (i+1)*2^n := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    cases eq
    refine ⟨rfl,rfl,rfl,?_⟩
    change i < (i+1)*2^0
    omega
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · obtain ⟨ht,hid,hs,hpos⟩ := ih (2*i) off left
        refine ⟨ht,hid,hs,?_⟩
        rw [pow_succ]
        nlinarith [Nat.zero_le (2^n)]
      · obtain ⟨ht,hid,hs,hpos⟩ := ih (2*i+1) (off+Round89.cellCount n) right
        refine ⟨ht,hid,hs,?_⟩
        rw [pow_succ]
        nlinarith
    · have eq := List.mem_singleton.mp last
      cases eq

theorem joint_saved_meta (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (t : Tree) (l : Leaf) (saved : Round49.Saved (jointRun b n K x) t l) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = salt b l.position ∧ l.position < 2^n := by
  obtain ⟨v,p,c,o,mem⟩ := saved
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | bad
    · simpa only [Nat.zero_add,one_mul] using indexed_saved_meta b K _ n 0 0 t l v p c o tree
    · cases bad
  · obtain ⟨q,_,eq⟩ := List.mem_map.mp ordinary
    cases eq

theorem call_saved_meta (H : Bytes → State) (h : History) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun t l) :
    t = .C1 ∧ l.instanceId = (base h.replies.length).instanceId ∧
      l.salt = salt (base h.replies.length) l.position ∧ l.position < 262144 := by
  change Round49.Saved (eval H (publishedCodeAt (base h.replies.length) 18 0
    Round155.fixedPublic h)).2.privateRun t l at saved
  rw [source_eval _ _ _ _ _ Round155.fixed_public_source] at saved
  exact joint_saved_meta _ H 18 _ t l saved

theorem actual_saved_meta (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t : Tree) (l : Leaf) (saved : Round67.HonestSave (run H (campaign D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (base a).instanceId ∧
      l.salt = salt (base a) l.position ∧ l.position < 262144 := by
  obtain ⟨v,mem,sv⟩ := saved
  rw [(actual D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have facts := call_saved_meta H (firstHistory H) t l (by simpa only [firstTrack,track_eval] using sv)
    rw [(ledger_lengths H).1] at facts
    exact ⟨0,by omega,facts⟩
  · have facts := call_saved_meta H (nextHistory H) t l (by simpa only [secondTrack,track_eval] using sv)
    rw [(ledger_lengths H).2] at facts
    exact ⟨1,by omega,facts⟩

theorem no_duplicate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round67.DuplicateHonestLeaf (run H (campaign D)) := by
  rintro ⟨t,u,l,m,sl,sm,different,addr⟩
  obtain ⟨a,ha,ht,hid,hs,hpos⟩ := actual_saved_meta D H t l sl
  obtain ⟨b,hb,hu,hjd,hts,hqos⟩ := actual_saved_meta D H u m sm
  have salts := address_salt l m addr
  rw [hs,hts] at salts
  have calls := salt_call a b l.position m.position ha hb salts
  have positions := salt_position (base a) (base b) l.position m.position
    (by omega) (by omega) salts
  apply different
  simp only [Round67.coordinate,ht,hu,hid,hjd,calls,positions]

theorem duplicate_mass (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign D) Round67.DuplicateHonestLeaf = 0 := by
  unfold Round154.mass
  calc
    _ = lazyMean (Round104.materialize (campaign D)) emptyTable (fun _ => (0:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round104.materialize_eval]
      simp only [if_neg (no_duplicate D H)]
    _ = 0 := FS.lazyMean_const _ _ _

theorem duplicate_target (D : LiteralByteProtocol.Decoder) :
    Round154.DuplicateTarget (campaign D) 0 := by
  unfold Round154.DuplicateTarget
  rw [duplicate_mass]

#print axioms indexed_saved_meta
#print axioms joint_saved_meta
#print axioms call_saved_meta
#print axioms actual_saved_meta
#print axioms no_duplicate
#print axioms duplicate_mass
#print axioms duplicate_target
end AspisRR.Round157
end
