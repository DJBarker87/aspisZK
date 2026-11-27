import AspisRR157CutCore

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

open Round77 Round98
attribute [local irreducible] indexedValue indexedLog indexedEvents indexedBuild jointLog jointRun buildState

theorem build_mono (H : Bytes → State) (x : Public) (root : State) (p : Nat → Bytes)
    (n N : Nat) (le : n ≤ N) :
    ∀ av ∈ buildLog H x root p n, av ∈ buildLog H x root p N := by
  induction N with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    exact fun _ h => h
  | succ N ih =>
    by_cases eq : n = N+1
    · subst n; exact fun _ h => h
    · exact fun av mem => List.mem_append_left _ (ih (by omega) av mem)

theorem block_chain (H : Bytes → State) (x : Public) (root : State)
    (log : List (Bytes × State))
    (recorded : BuildRecorded H log x root Round87.payload 71) (d : Nat) (hd : d ≤ 7) :
    Round110.PrefixChain log
      (Fixed.challengeInput (buildState H x root Round87.payload (64+d))) d := by
  let a := buildAddress H x root Round87.payload 64
  let s := fun n => buildState H x root Round87.payload (64+n)
  have frame : Round84.Frame x .opening a := by
    change Round84.Frame x .opening (producingInput x root Round87.payload 64
      (buildState H x root Round87.payload 63))
    have source := Round87.opening_framed x (buildState H x root Round87.payload 63) 31 2048
      (List.replicate 2048 0) (by rfl) (List.length_replicate ..)
    have addr (t : State) : producingInput x root Round87.payload 64 t =
        RawTranscriptFrameBytes.absorb t 31 (Round87.payload 31) := by
      norm_num only [producingInput,ite_false,ite_true,false_and]
    rw [addr]
    exact source
  refine ⟨x,a,.opening,s,frame,by decide,?_,?_,rfl⟩
  · exact recorded _ (build_mono H x root Round87.payload 64 71 (by omega) _
      (buildAddress_mem H x root Round87.payload 64))
  · intro n hn
    have mem := recorded _ (build_mono H x root Round87.payload (64+(n+1)) 71 (by omega) _
      (buildAddress_mem H x root Round87.payload (64+(n+1))))
    have ix : 64+(n+1) = (64+n)+1 := by omega
    rw [ix,buildAddress,query_advance x root _ Round87.payload _ (by omega) (by omega)] at mem
    exact mem

theorem joint_root_drawn (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    indexedValue b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {jointRun b (n+1) K x with result := result})).roots := by
  let r := {jointRun b (n+1) K x with result := result}
  have wf : Round50.WellFormedTree x h r := by
    apply (wellformed_result x h _ result).mpr
    have old := joint_wellformed b (n+1) x h K
    rwa [complete_agrees K h.table agree] at old
  have marker : r.eventAt (Round89.cellCount (n+1)) = some
      (.treeBuilt b.instanceId .C1 (n+1)
        (indexedBuild b K (indexedValue b K (n+1) 0) (n+1) 0 0).event
        (indexedValue b K (n+1) 0)) := joint_marker b (n+1) K x
  obtain ⟨le,re,a,c,v,p,q,o,hit,received,_⟩ :=
    Round53.completed_root_read x h r wf _ b.instanceId .C1 n _ _ marker
  rw [← received]
  exact node_drawn x h r _ b.instanceId .C1 n 0 le re a c v p q o hit

theorem tracked_source (H : Bytes → State) :
    (firstTrack H).1 = jointLog (base 0) 18 H Round155.fixedPublic ∧
    (secondTrack H).1 = jointLog (base 1) 18 H Round155.fixedPublic ∧
    (firstTrack H).2.1 = Round47.replay Round155.fixedPublic (firstHistory H)
      {jointRun (base 0) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic (indexedValue (base 0) H 18 0))} ∧
    (secondTrack H).2.1 = Round47.replay Round155.fixedPublic (nextHistory H)
      {jointRun (base 1) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic (indexedValue (base 1) H 18 0))} := by
  have first := source_eval (base 0) 18 0 H Round155.fixedPublic Round155.fixed_public_source (firstHistory H)
  have second := source_eval (base 1) 18 0 H Round155.fixedPublic Round155.fixed_public_source (nextHistory H)
  simp only [firstTrack,secondTrack,track_eval,callCode,(ledger_lengths H).1,(ledger_lengths H).2]
  exact ⟨congrArg Prod.fst first,congrArg Prod.fst second,congrArg Prod.snd first,congrArg Prod.snd second⟩

theorem fresh_cut (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (a : Bytes)
    (read : a ∈ (eval H P).1.map Prod.fst) (fresh : ∀ v, (a,v) ∉ log) :
    ∃ f, f ∈ Round72.cuts H (Round154.Toy.finish o P) log calls ∧ f.address = a ∧
      ∀ v, (f.address,v) ∉ f.beforeLog := by
  induction P generalizing log with
  | done b => cases read
  | ask b next ih =>
    by_cases eq : a = b
    · subst b
      exact ⟨⟨.verifier,a,H a,log,calls⟩,List.mem_cons_self,rfl,fresh⟩
    · have tail : a ∈ (eval H (next (H b))).1.map Prod.fst := by
        simpa only [eval,List.map_cons,List.mem_cons,eq,false_or] using read
      have extended : ∀ v, (a,v) ∉ log ++ [(b,H b)] := by
        intro v mem
        rcases List.mem_append.mp mem with old | new
        · exact fresh v old
        · have pair := List.mem_singleton.mp new
          exact eq (congrArg Prod.fst pair)
      obtain ⟨f,mem,addr,fr⟩ := ih (H b) (log ++ [(b,H b)]) tail extended
      exact ⟨f,List.mem_cons_of_mem _ mem,addr,fr⟩

#print axioms build_mono
#print axioms block_chain
#print axioms joint_root_drawn
#print axioms tracked_source
#print axioms fresh_cut
end AspisRR.Round157
end
