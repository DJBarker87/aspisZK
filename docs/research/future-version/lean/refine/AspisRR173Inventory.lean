import AspisRR173Census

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
  Round163Core.indexedBuild Round163Core.jointRun Round168.Fixed.callCode
  Round168.Fixed.campaign

/-- Reuse the compiled query-count calculation instead of reducing the tree. -/
def queryCap : Nat := 1574126

theorem queryCap_eq : queryCap = Round168.Fixed.Q := Round168.Fixed.numerical_Q.symm

/-- Symbolic coverage of every leaf, without expanding a height-18 tree. -/
theorem indexed_leaf_saved_position (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (root : State) (n i off j : Nat) (bound : j < 2^n) :
    ∃ event, (event,Round163Core.indexedLeaf σ b (2^n*i+j)
      (H (Round163Core.indexedAddress σ b (2^n*i+j))) root) ∈
      (Round163Core.indexedBuild σ b H root n i off).leaves := by
  induction n generalizing i off j with
  | zero =>
    have zero : j = 0 := by simpa using bound
    subst j
    exact ⟨off,by simp only [pow_zero,one_mul,Nat.add_zero,Round163Core.indexedBuild,
      Round50.TreeBuild.leaves,List.mem_singleton,Round163Core.indexedValue]⟩
  | succ n ih =>
    rw [Round163Core.indexedBuild,Round50.TreeBuild.leaves]
    by_cases left : j < 2^n
    · obtain ⟨event,mem⟩ := ih (2*i) off j left
      have eq : 2^n*(2*i)+j = 2^(n+1)*i+j := by rw [pow_succ]; ring
      rw [eq] at mem
      exact ⟨event,List.mem_append_left _ mem⟩
    · have lower : 2^n ≤ j := by omega
      have upper : j-2^n < 2^n := by rw [pow_succ] at bound; omega
      obtain ⟨event,mem⟩ := ih (2*i+1) (off+Round89.cellCount n) (j-2^n) upper
      have eq : 2^n*(2*i+1)+(j-2^n) = 2^(n+1)*i+j := by
        rw [pow_succ]
        have sub := Nat.sub_add_cancel lower
        nlinarith
      rw [eq] at mem
      exact ⟨event,List.mem_append_right _ mem⟩

theorem callAt_saved (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (p : Fin Round168.Fixed.L) :
    Round49.Saved (callAt tape H a).call.privateRun .C1 (leafAt tape H a p) := by
  have agree : TableAgrees H (Round168.Fixed.historyFor tape H a.val).table := by
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
    · simpa only [Round168.Fixed.historyFor,eq,ite_true] using (Round168.Fixed.histories_agree tape H).1
    · simpa only [Round168.Fixed.historyFor,eq,show (1:Nat) ≠ 0 from by omega,ite_false] using
        (Round168.Fixed.histories_agree tape H).2
  obtain ⟨event,mem⟩ := indexed_leaf_saved_position
    (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) H
    (Round168.Fixed.indexedValue tape (Round156.base a.val) H 18 0) 18 0 0 p.val p.isLt
  simp only [Nat.mul_zero,Nat.zero_add] at mem
  exact Round163Core.joint_saved _ _ H 18 Round155.fixedPublic _ agree event _ mem

/-- Every census coordinate is a genuine save in the original END cut. -/
theorem campaign_coordinate_saved (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (p : Fin Round168.Fixed.L) :
    Round67.HonestSave (run H (Round168.Fixed.campaign tape f D)).2.2.2 .C1
      (leafAt tape H a p) := by
  rw [(Round168.Fixed.actual tape f D H).2.2]
  have saved := callAt_saved tape H a p
  rcases (show a = 0 ∨ a = 1 by
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext eq)) with rfl | rfl
  · refine ⟨_,List.mem_cons_self,?_⟩
    rw [(Round168.Fixed.tracked_source tape H).2.2.1]
    exact saved
  · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    rw [(Round168.Fixed.tracked_source tape H).2.2.2]
    exact saved

/-- Both calls' leaf reads, with arbitrary submitted bytes and decoder. -/
theorem campaign_coordinate_issued (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (p : Fin Round168.Fixed.L) :
    ((leafAt tape H a p).address,(leafAt tape H a p).label) ∈
      (run H (Round168.Fixed.campaign tape f D)).1 := by
  rw [(Round168.Fixed.actual tape f D H).1]
  have mem := Round170.indexed_leaf_issued
    (Round168.Fixed.salts tape (Round168.Fixed.historyFor tape H a.val))
    (Round156.base a.val) H 18 0 p.val p.isLt
  simp only [Nat.mul_zero,Nat.zero_add] at mem
  have inCall : ((leafAt tape H a p).address,(leafAt tape H a p).label) ∈
      Round168.Fixed.jointLog tape (Round156.base a.val) 18 H Round155.fixedPublic := by
    exact List.mem_append_left _ (List.mem_append_left _ mem)
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
  · rw [eq,← (Round168.Fixed.tracked_source tape H).1] at inCall
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ inCall)))
  · rw [eq,← (Round168.Fixed.tracked_source tape H).2.1] at inCall
    exact List.mem_append_left _ (List.mem_append_right _ inCall)

/-- Collision exclusion, already charged by the consumer, proves distinct
labels at all campaign coordinates. No distinctness premise is added. -/
theorem campaign_labels_injective (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    Function.Injective (fun ap : Fin 2 × Fin Round168.Fixed.L =>
      (leafAt tape H ap.1 ap.2).label) := by
  intro ap bq same
  by_contra ne
  apply clean
  apply Round170.equal_saved_labels_included (Round168.Fixed.campaign tape f D) iv
    queryCap Round168.Fixed.N (Round168.Fixed.address tape) Round168.Fixed.coord
    (Round168.Fixed.fresh_inventory tape f D) H .C1 .C1
    (leafAt tape H ap.1 ap.2) (leafAt tape H bq.1 bq.2)
    (campaign_coordinate_saved tape f D H ap.1 ap.2)
    (campaign_coordinate_saved tape f D H bq.1 bq.2) ?_
    (campaign_coordinate_issued tape f D H ap.1 ap.2)
    (campaign_coordinate_issued tape f D H bq.1 bq.2) same
    (by rw [queryCap_eq]; exact Round168.Fixed.budget tape f D H)
  intro eq
  apply ne
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun c : CommitmentId × Tree × Nat => c.1.attempt) eq
  · apply Fin.ext
    exact congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) eq

/-- Terminal-cut census per instance, on the unnormalized clean branch. -/
theorem campaign_eligible_count (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) (a : Fin 2) :
    (eligible tape H a).card = 262142 := by
  apply eligible_count tape H a
  intro p q eq
  have inj := campaign_labels_injective tape f D iv H clean
  have same : (a,p) = (a,q) := inj eq
  exact congrArg Prod.snd same

/-- Joint census: two instances, two shown leaves each. The exact
KnownLabel complement is retained, rather than the saved-coordinate count. -/
theorem campaign_B (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligible tape H a).card) = 524284 := by
  simp only [campaign_eligible_count tape f D iv H clean,Fin.sum_univ_two]

/-- Count distinct eligible labels, rather than only their coordinates. -/
def eligibleLabels (tape : Nat → State) (H : Bytes → State) (a : Fin 2) : Finset State :=
  (eligible tape H a).image (fun p => (leafAt tape H a p).label)

theorem campaign_B_labels (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligibleLabels tape H a).card) = 524284 := by
  have count (a : Fin 2) : (eligibleLabels tape H a).card = (eligible tape H a).card := by
    apply Finset.card_image_of_injective
    intro p q eq
    have inj := campaign_labels_injective tape f D iv H clean
    have same : (a,p) = (a,q) := inj eq
    exact congrArg Prod.snd same
  simp only [count]
  exact campaign_B tape f D iv H clean

/-- A fixed unconditional numeric count would be false: all saved labels
are already known under the constant oracle. Eligibility is value-based. -/
theorem constant_oracle_no_eligible (tape : Nat → State) (a : Fin 2) :
    eligible tape (fun _ => 0) a = ∅ := by
  ext p
  simp only [eligible,Finset.mem_filter,Finset.mem_univ,true_and,pair_known,
    leafAt,callLeaf,Round163Core.indexedLeaf,Round89.uniformLeaf,
    or_self,not_true_eq_false,Finset.not_mem_empty]

/-- The secret inventory counts two coordinates, independently of B. -/
theorem campaign_S : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2

#print axioms queryCap_eq
#print axioms indexed_leaf_saved_position
#print axioms callAt_saved
#print axioms campaign_coordinate_saved
#print axioms campaign_coordinate_issued
#print axioms campaign_labels_injective
#print axioms campaign_eligible_count
#print axioms campaign_B
#print axioms campaign_B_labels
#print axioms constant_oracle_no_eligible
#print axioms campaign_S
end AspisRR.Round173
end
