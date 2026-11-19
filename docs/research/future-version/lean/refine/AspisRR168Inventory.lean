import AspisRR168Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode

/-- Consistent later writes retain every read cell. -/
theorem fold_cached (H : Bytes → State) (log : List (Bytes × State))
    (tab : Table Bytes State) (a : Bytes)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (cached : tab a = some (H a) ∨ (a,H a) ∈ log) :
    (log.foldl (fun t av => put t av.1 av.2) tab) a = some (H a) := by
  induction log generalizing tab with
  | nil => exact cached.resolve_right (by simp)
  | cons q rest ih =>
    apply ih (put tab q.1 q.2) (fun av mem => consistent av (List.mem_cons_of_mem _ mem))
    by_cases eq : a = q.1
    · left
      rw [put,if_pos eq]
      exact congrArg some (by rw [consistent q List.mem_cons_self,eq])
    · rcases cached with old | mem
      · left; simpa only [put,if_neg eq] using old
      · right
        rcases List.mem_cons.mp mem with same | mem
        · exact False.elim (eq (congrArg Prod.fst same))
        · exact mem

theorem sample_read (seedTape : Nat → State) (H : Bytes → State) (a i : Nat) (bound : i < L) :
    ((derive seedTape) a i,H ((derive seedTape) a i)) ∈ (sampleLog seedTape) H a := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  rw [(inputs seedTape)]
  exact ⟨(derive seedTape) a i,List.mem_ofFn.mpr ⟨⟨i,bound⟩,rfl⟩,rfl⟩

theorem sampled_salt (seedTape : Nat → State) (H : Bytes → State) (a i : Nat) (h : History) (bound : i < L) :
    (salts seedTape) ((sampled seedTape) H a h) (Round156.base a) i = H ((derive seedTape) a i) := by
  have consistent : ∀ av ∈ (sampleLog seedTape) H a, av.2 = H av.1 := by
    have old := FS.eval_consistent H ((sample seedTape) a 0)
    rw [(sample_eval seedTape)] at old
    exact old
  have atCell := fold_cached H ((sampleLog seedTape) H a) h.table ((derive seedTape) a i) consistent
    (Or.inr ((sample_read seedTape) H a i bound))
  change (((sampleLog seedTape) H a).foldl (fun t av => put t av.1 av.2) h.table ((derive seedTape) a i)).getD 0 = _
  rw [atCell]
  rfl

theorem sampled_agrees (seedTape : Nat → State) (H : Bytes → State) (a : Nat) (h : History)
    (agree : TableAgrees H h.table) : TableAgrees H ((sampled seedTape) H a h).table := by
  have old := track_agrees H ((sample seedTape) a 0) h agree
  rw [(sampled_eval seedTape)] at old
  exact old

theorem histories_agree (seedTape : Nat → State) (H : Bytes → State) :
    TableAgrees H ((firstHistory seedTape) H).table ∧ TableAgrees H ((nextHistory seedTape) H).table := by
  have first := (sampled_agrees seedTape) H 0 initial (by intro a v bad; cases bad)
  have tracked := track_agrees H ((callCode seedTape) 0 Round155.fixedPublic ((firstHistory seedTape) H)) ((firstHistory seedTape) H) first
  exact ⟨first,(sampled_agrees seedTape) H 1 ((afterFirst seedTape) H) tracked⟩

theorem call_saved_meta (seedTape : Nat → State) (H : Bytes → State) (h : History) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun t l) :
    t = .C1 ∧ l.instanceId = (Round156.base h.replies.length).instanceId ∧
      l.salt = (salts seedTape) h (Round156.base h.replies.length) l.position ∧ l.position < L := by
  simp only [(callCode seedTape),Round163Core.publishedCode] at saved
  rw [Round163Core.source_eval _ _ _ _ _ _ Round155.fixed_public_source] at saved
  exact Round163Core.joint_saved_meta _ _ H 18 _ t l saved

theorem actual_saved_meta (seedTape : Nat → State) (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H ((campaign seedTape) f D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (Round156.base a).instanceId ∧
      l.salt = H ((derive seedTape) a l.position) ∧ l.position < L := by
  obtain ⟨v,mem,sv⟩ := saved
  rw [((actual seedTape) f D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have facts := (call_saved_meta seedTape) H ((firstHistory seedTape) H) t l (by simpa only [(firstTrack seedTape),track_eval] using sv)
    rw [((ledger_lengths seedTape) H).1] at facts
    refine ⟨0,by omega,facts.1,facts.2.1,?_,facts.2.2.2⟩
    exact facts.2.2.1.trans ((sampled_salt seedTape) H 0 l.position initial facts.2.2.2)
  · have facts := (call_saved_meta seedTape) H ((nextHistory seedTape) H) t l (by simpa only [(secondTrack seedTape),track_eval] using sv)
    rw [((ledger_lengths seedTape) H).2] at facts
    refine ⟨1,by omega,facts.1,facts.2.1,?_,facts.2.2.2⟩
    exact facts.2.2.1.trans ((sampled_salt seedTape) H 1 l.position ((afterFirst seedTape) H) facts.2.2.2)

theorem fresh_inventory (seedTape : Nat → State) (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory ((campaign seedTape) f D) N (address seedTape) coord := by
  refine ⟨(address_injective seedTape),?_⟩
  intro H t l saved
  obtain ⟨a,ha,ht,hid,hs,hpos⟩ := (actual_saved_meta seedTape) f D H t l saved
  let i : Fin N := ⟨a*L+l.position,by dsimp [L,N] at *; omega⟩
  have bound : l.position < 262144 := hpos
  have div : i.val / L = a := by change (a*262144+l.position)/262144=a; omega
  have mod : i.val % L = l.position := by change (a*262144+l.position)%262144=l.position; omega
  have addr : (address seedTape) i = (derive seedTape) a l.position := by rw [(address seedTape),div,mod]
  refine ⟨i,?_,by rw [addr]; exact hs,?_⟩
  · simp only [Round67.coordinate,coord,div,mod,ht,hid]
  · rw [addr,((actual seedTape) f D H).1]
    have mem := (sample_read seedTape) H a l.position hpos
    have cases : a = 0 ∨ a = 1 := by omega
    simp only [List.mem_append]
    rcases cases with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl mem)))
    · exact Or.inl (Or.inl (Or.inr mem))

#print axioms fold_cached
#print axioms sample_read
#print axioms sampled_salt
#print axioms sampled_agrees
#print axioms histories_agree
#print axioms call_saved_meta
#print axioms actual_saved_meta
#print axioms fresh_inventory
end AspisRR.Round168.Fixed
end
