import AspisRR95InstancePerCall
import AspisRR80DescentAudit
import AspisRR90AcceptedWitness
import AspisRR73QueryOccurrences

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round95
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round57 Round61
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Literal prefix publication, using the unchanged all-answer observer. -/
def Published (es : List Cell) (root : State) : Prop :=
  ∃ x h c, (x,h,c) ∈ calls es ∧ root ∈ (Round47.drawn x h c).roots

theorem firstIdx_le_at (log : List (Bytes × State)) (a : Bytes) (v : State)
    (i : Nat) (hit : log[i]? = some (a,v)) : firstIdx a log ≤ i := by
  induction log generalizing i with
  | nil => simp at hit
  | cons av rest ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj hit
      simp [firstIdx,eq]
    | succ i =>
      by_cases same : av.1 = a
      · simp [firstIdx,same]
      · simp only [firstIdx,if_neg same]
        have bound := ih i (by simpa using hit)
        omega

theorem firstIdx_read (log : List (Bytes × State)) (a : Bytes) (read : Duplex.Read log a) :
    ∃ v, log[firstIdx a log]? = some (a,v) := by
  induction log with
  | nil => simp [Duplex.Read] at read
  | cons av rest ih =>
    by_cases same : av.1 = a
    · have pair : av = (a,av.2) := Prod.ext same rfl
      exact ⟨av.2,by rw [firstIdx,if_pos same]; simpa only [List.getElem?_cons_zero] using congrArg some pair⟩
    · have tail : Read rest a := by simpa [Duplex.Read,same,Ne.symm same] using read
      obtain ⟨v,hv⟩ := ih tail
      exact ⟨v,by simpa [firstIdx,same] using hv⟩

theorem firstIdx_fresh (log : List (Bytes × State)) (a : Bytes) :
    ∀ i, i < firstIdx a log → ∀ av, log[i]? = some av → av.1 ≠ a := by
  intro i lt av hit same
  have bound := firstIdx_le_at log a av.2 i (by simpa [← same] using hit)
  omega

/-- Locate a read inside the literal cell prefix, keeping its index. -/
theorem raw_location (es : List Cell) (i : Nat) (a : Bytes) (v : State)
    (hit : (raw es)[i]? = some (a,v)) :
    (∃ pre post source, es = pre ++ .outside source a v :: post ∧ i = (raw pre).length) ∨
    (∃ (pre post : List Cell) (x : Public) (h : History) (c : JointCall SRun) (j : Nat), es = pre ++ .call x h c :: post ∧
      c.log[j]? = some (a,v)) := by
  induction es generalizing i with
  | nil => simp [raw] at hit
  | cons e es ih =>
    cases e with
    | outside source b w =>
      cases i with
      | zero =>
        have eq : (b,w) = (a,v) := by simpa [raw] using hit
        cases eq
        exact Or.inl ⟨[],es,source,rfl,rfl⟩
      | succ i =>
        have tail : (raw es)[i]? = some (a,v) := by simpa [raw] using hit
        rcases ih i tail with ⟨pre,post,s,eq,idx⟩ | ⟨pre,post,x,h,c,j,eq,read⟩
        · exact Or.inl ⟨.outside source b w :: pre,post,s,by simp [eq],by change i+1 = ([(b,w)] ++ raw pre).length; rw [List.length_append]; simpa only [List.length_singleton,Nat.add_comm] using congrArg (1+·) idx⟩
        · exact Or.inr ⟨.outside source b w :: pre,post,x,h,c,j,by simp [eq],read⟩
    | call x h c =>
      by_cases lt : i < c.log.length
      · exact Or.inr ⟨[],es,x,h,c,i,rfl,by simpa [raw,List.getElem?_append,lt] using hit⟩
      · have tail : (raw es)[i-c.log.length]? = some (a,v) := by
          simpa [raw,List.getElem?_append,lt] using hit
        rcases ih _ tail with ⟨pre,post,s,eq,idx⟩ | ⟨pre,post,y,g,d,j,eq,read⟩
        · exact Or.inl ⟨.call x h c :: pre,post,s,by simp [eq],by change i = (c.log ++ raw pre).length; rw [List.length_append]; omega⟩
        · exact Or.inr ⟨.call x h c :: pre,post,y,g,d,j,by simp [eq],read⟩

/-- Game outside cells are exactly adversary or sampler work; verifier work
is appended later. This is derived from the operational syntax. -/
theorem game_sources {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    ∀ source a v, Cell.outside source a v ∈ scan H (VisitTrace.game sample code nc pc adv j xs hs q h) →
      Round80.NonHonest source := by
  induction adv generalizing j xs hs q h with
  | output f => simp [VisitTrace.game,scan]
  | hash a k ih =>
    intro source b v mem
    change Cell.outside source b v ∈ Cell.outside .adversary a (H a) :: _ at mem
    rcases List.mem_cons.mp mem with he | ht
    · have hs : source = .adversary := Cell.outside.inj he |>.1
      exact Or.inl hs
    · exact ih (H a) j xs hs (q+1) _ source b v ht
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game,if_pos rel,VisitTrace.invoke,scan_seq,scan_lift_simulator,
        List.nil_append,VisitTrace.erase_lift,track_eval,scan]
      intro source a v mem
      simp only [List.mem_cons] at mem
      rcases mem with bad | mem
      · cases bad
      · exact ih _ (j+1) (x::xs) hs q _ source a v mem
    · simpa only [VisitTrace.game,if_neg rel] using ih none (j+1) (x::xs) hs q _
  | prove_h index k ih =>
    simp only [VisitTrace.game,scan_seq,VisitTrace.erase_lift,track_eval,
      scan_lift_outside H .sampler (by decide),VisitTrace.invoke,scan_lift_simulator,
      List.nil_append,scan]
    intro source a v mem
    rcases List.mem_append.mp mem with sampleRead | rest
    · obtain ⟨av,_,eq⟩ := List.mem_map.mp sampleRead
      cases eq; exact Or.inr rfl
    · simp only [List.mem_cons] at rest
      rcases rest with bad | rest
      · cases bad
      · exact ih _ (j+1) _ _ q _ source a v rest

/-- Equal source-width leaf inputs in two distinct call occurrences either
have different save coordinates or violate the new wallet clause. -/
theorem prior_save_duplicate (z : Round56.Observation) (fresh : InstancePerCall z.2.2.2)
    (i j : Nat) (v w : Invocation SRun) (t u : Tree) (l m : Leaf)
    (hv : z.2.2.2[i]? = some v) (hw : z.2.2.2[j]? = some w)
    (sv : Round49.Saved v.call.privateRun t l) (sw : Round49.Saved w.call.privateRun u m)
    (different : v ≠ w) (address : l.address = m.address) : Round67.DuplicateHonestLeaf z := by
  refine ⟨t,u,l,m,⟨v,List.mem_of_getElem? hv,sv⟩,⟨w,List.mem_of_getElem? hw,sw⟩,?_,address⟩
  intro eq
  have ids : l.instanceId = m.instanceId := congrArg Prod.fst eq
  have indices : i ≠ j := by
    intro same
    rw [same,hw] at hv
    exact different (Option.some.inj hv).symm
  exact same_instance_vacuous z.2.2.2 fresh i j v w l.instanceId m.instanceId hv hw
    (saved_carries _ _ _ sv) (saved_carries _ _ _ sw) indices ids

/-- A non-honest first read cannot be the structured owning read itself. -/
theorem outside_ledger_at (x0 : Public) (pre post : List Cell)
    (source : VisitTrace.Origin) (a : Bytes) (v : State) :
    let s := drive x0 0 Provenance.empty pre
    (drive x0 0 Provenance.empty (pre ++ .outside source a v :: post)).ledger[s.ledger.length]? =
      some ⟨a,v,.outside pre.length⟩ := by
  intro s
  obtain ⟨more,eq⟩ := drive_extends x0 (pre.length+1)
    (Provenance.advance x0 pre.length s (.outside a v)) post
  have ledger : (drive x0 0 Provenance.empty (pre ++ .outside source a v :: post)).ledger =
      s.ledger ++ [⟨a,v,.outside pre.length⟩] ++ more := by
    simpa only [drive_append,Nat.zero_add,drive,Cell.publicInput,Cell.occurrence,Provenance.advance,
      occurrenceLedger,s] using eq
  simp [ledger]

#print axioms firstIdx_le_at
#print axioms firstIdx_read
#print axioms firstIdx_fresh
#print axioms raw_location
#print axioms game_sources
#print axioms prior_save_duplicate
#print axioms outside_ledger_at
end AspisRR.Round95
end
