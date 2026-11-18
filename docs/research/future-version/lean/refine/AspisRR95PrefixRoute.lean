import AspisRR95Chronology

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round95
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round57 Round61 Round84
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Source-width follows from the exact accepted leaf bytes, not from an
assumed typed association between the historical build kind and proof kind. -/
theorem accepted_leaf_width (stored : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed stored = some p) (kind pos : Nat)
    (kb : kind < 3) (pb : pos < 22) (l : Leaf) (addr : l.address = leaf p kind pos) :
    SourceLeaf (Round58.slotTree kind) l := by
  obtain ⟨eq,width,saltWidth⟩ := AspisOneTx.leaf_fields_summed stored p parsed kind pos kb pb
  have aeq := addr.trans eq
  have tagEq := congrArg (fun b : Bytes => b[1]?) aeq
  have len := congrArg List.length aeq
  simp only [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at tagEq
  simp only [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,
    List.length_cons,List.length_append,bytes_length,saltWidth,width] at len
  interval_cases kind <;>
    simp_all [SourceLeaf,Round58.slotTree,treeTag,valueWidth,tag,OraclePortAllSelectedRecoveryC6.width]

section Actual
variable (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
include x0 honest provider law

/-- A leaf first read before an unmatched cut is either outside work or a
save in a distinct honest call. The latter is DuplicateHonestLeaf under the
new instance clause. No publication/root-equality hypothesis is added. -/
theorem prefix_leaf_route :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    ∀ (before after : List Cell) (source : VisitTrace.Origin) (frame : Bytes) (answer : State),
      scan H G = before ++ .outside source frame answer :: after →
    ∀ (k : Nat) (v : Invocation SRun) (t u : Tree) (j : Nat) (l : Leaf) (root : State),
      z.2.2.2[k]? = some v → root ∈ (Round47.drawn v.publicInput v.history v.call).roots →
      ¬ Published before root → InstancePerCall z.2.2.2 →
      Round49.Saved v.call.privateRun t l → SourceLeaf u l → Round56.LeafRead z v j t l →
      firstIdx l.address z.1 < (raw before).length →
      Round80.OutsideAt2 z v l.instanceId t l.address ∨ Round67.DuplicateHonestLeaf z := by
  intro G T z before after source frame answer split k v t u j l root atCall drawn unmatched fresh saved width leafRead lt
  have actual := operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33
  have proj := congrArg Prod.fst (run_projection H T)
  have rawEq : raw (scan H T) = z.1 := actual.2
  have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
    rw [rawEq,proj]; exact FS.eval_consistent H _
  have suffix : ∃ tail, scan H T = before ++ .outside source frame answer :: tail := by
    simp only [T,VisitTrace.experiment,scan_seq]
    exact ⟨after ++ scan H (VisitTrace.seq (VisitTrace.lift .verifier
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H (VisitTrace.erase G)).2.forgery))
      (fun a => .done ((eval H (VisitTrace.erase G)).2,a))),by rw [split]; simp [scan_seq,List.append_assoc]⟩
  obtain ⟨tail,whole⟩ := suffix
  obtain ⟨fallback,pole,commit,origin,event,received,logged⟩ := leafRead
  have read : Duplex.Read z.1 l.address :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? logged,rfl⟩
  obtain ⟨value,firstRead⟩ := firstIdx_read z.1 l.address read
  have prefixRead : (raw before)[firstIdx l.address z.1]? = some (l.address,value) := by
    have eqLog : z.1 = raw before ++ raw (.outside source frame answer :: tail) := by
      rw [← rawEq,whole,raw_append]
    have looked := congrArg (fun log : List (Bytes × State) => log[firstIdx l.address z.1]?) eqLog
    rw [List.getElem?_append,if_pos lt] at looked
    exact looked.symm.trans firstRead
  rcases raw_location before _ _ _ prefixRead with outside | inside
  · obtain ⟨pre,post,s,eq,idx⟩ := outside
    have whole' : scan H T = pre ++ .outside s l.address value :: (post ++ .outside source frame answer :: tail) := by
      rw [whole,eq]; simp [List.append_assoc]
    have widths := prefix_width H x0 _ pre _ actual.1 consistent whole'
    have tagAt : z.2.2.1[firstIdx l.address z.1]? = some s := by
      rw [← operational_tags H n c sample code provider nc pc adv D AspisR33.dV_aspisR33,whole',idx,← widths.2]
      simp [sourceTags,List.flatMap_append]
    have outsideMem : Cell.outside s l.address value ∈ scan H G := by
      rw [split,eq]; simp
    have nonHonest := game_sources H sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ _ _ _ outsideMem
    have min := firstIdx_le_at z.1 l.address l.label (Round56.readOffset v j) logged
    have distinct : firstIdx l.address z.1 ≠ Round56.readOffset v j := by
      intro same
      have firstLedger := outside_ledger_at x0 pre (post ++ .outside source frame answer :: tail) s l.address value
      dsimp only at firstLedger
      rw [← whole'] at firstLedger
      obtain ⟨m,_,coords⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
      have own := (coords j t l fallback pole commit origin event).1
      have offset : (drive x0 0 Provenance.empty pre).ledger.length = Round56.readOffset v j :=
        widths.1.trans (idx.symm.trans same)
      rw [offset,own] at firstLedger
      cases Option.some.inj firstLedger
    left
    refine ⟨j,l,firstIdx l.address z.1,value,⟨fallback,pole,commit,origin,event,received,logged⟩,
      rfl,rfl,by omega,firstRead,?_,firstIdx_fresh z.1 l.address⟩
    rcases nonHonest with adv | sampler
    · exact Or.inl (by simpa [adv] using tagAt)
    · exact Or.inr (by simpa [sampler] using tagAt)
  · obtain ⟨pre,post,x,h,call,i,eq,hit⟩ := inside
    have whole' : scan H T = pre ++ .call x h call :: (post ++ .outside source frame answer :: tail) := by
      rw [whole,eq]; simp [List.append_assoc]
    obtain ⟨ki,w,hw,wx,wh,wc⟩ := cell_invocation H T pre _ x h call whole'
    have exec := Round77.executed_experiment H code D AspisR33.dV_aspisR33 G
      (Round77.executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
        (by intro a v h; cases h))
    obtain ⟨seed,agree,callEq,logEq⟩ := Round77.executed_member H code T exec w (List.mem_of_getElem? hw)
    have localRead : (eval (complete w.history.table H) (code seed w.publicInput w.history)).1[i]? =
        some (l.address,value) := by
      rw [complete_agrees H w.history.table agree,logEq,wc]; exact hit
    obtain ⟨ut,m,sourceWidth,addr,label,save⟩ := Round84.leaf_read_saved code
      (Round89.retained code honest).2 seed w.publicInput w.history H i u l value width localRead
    rw [complete_agrees H w.history.table agree,callEq] at save
    have different : v ≠ w := by
      intro same
      apply unmatched
      refine ⟨x,h,call,?_,?_⟩
      · rw [eq]; simp [Round57.calls,List.filterMap_append]
      · simpa only [same,wx,wh,wc] using drawn
    exact Or.inr (prior_save_duplicate z fresh k ki v w t ut l m atCall hw saved save different addr)
end Actual

#print axioms accepted_leaf_width
#print axioms prefix_leaf_route
end AspisRR.Round95
end
