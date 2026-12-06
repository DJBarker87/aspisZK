import AspisRR339Prefix

/-! Round 339 (L1), part 3: facts about the prefix log `preLog` used by the coupling:
consistency with its oracle, the length bound by the whole log, the call count, and
the dependence on the tape (below `m`) and on the oracle (on the first run's log). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round331 AspisRR.Round50
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round196.sampleN Round196.inputsN

theorem preLog_consistent {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (m : Nat) {n k : Nat} (C : CampNK n k) :
    ∀ (j : Nat) (h : History), ∀ e ∈ preLog sample code nc pc D d H m C j h, e.2 = H e.1 := by
  induction C with
  | stop => intro j h e he; simp [preLog] at he
  | ask a f ih =>
    intro j h e he
    simp only [preLog, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih (H a) j _ e he
  | call f ih =>
    intro j h e he
    by_cases hj : j = m
    · simp [preLog, hj] at he
    · simp only [preLog, if_neg hj, List.mem_append] at he
      rcases he with (he | he) | he
      · exact FS.eval_consistent H _ e he
      · exact FS.eval_consistent H _ e he
      · exact ih _ (j+1) _ e he
  | submit P f ih =>
    intro j h e he
    simp only [preLog, List.mem_append] at he
    rcases he with (he | he) | he
    · exact FS.eval_consistent H _ e he
    · exact FS.eval_consistent H _ e he
    · exact ih _ j _ e he

theorem preLog_length_le {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (m : Nat) {n k : Nat} (C : CampNK n k) :
    ∀ (j : Nat) (h : History), (preLog sample code nc pc D d H m C j h).length ≤
      ((blocksAt sample code nc pc D d H C j h).flatMap KBlk.log).length := by
  induction C with
  | stop => intro j h; simp [preLog, blocksAt]
  | ask a f ih =>
    intro j h
    have := ih (H a) j ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
    simp only [preLog, blocksAt, List.flatMap_cons, KBlk.log, List.singleton_append,
      List.length_cons]
    omega
  | call f ih =>
    intro j h
    by_cases hj : j = m
    · simp [preLog, hj]
    · simp only [preLog, if_neg hj, blocksAt, List.flatMap_cons, KBlk.log, List.length_append]
      exact Nat.add_le_add_left (ih _ _ _) _
  | submit P f ih =>
    intro j h
    simp only [preLog, blocksAt, List.flatMap_cons, KBlk.log, List.length_append]
    exact Nat.add_le_add_left (ih _ _ _) _

theorem vis_count {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) :
    ∀ (j : Nat) (h : History),
      ((blocksAt sample code nc pc D d H C j h).flatMap KBlk.vis).length = n := by
  induction C with
  | stop => intro j h; simp [blocksAt]
  | ask a f ih =>
    intro j h
    simp only [blocksAt, List.flatMap_cons, KBlk.vis, List.nil_append]
    exact ih _ j _
  | call f ih =>
    intro j h
    simp only [blocksAt, List.flatMap_cons, KBlk.vis, List.singleton_append, List.length_cons]
    rw [ih _ (j+1) _]
  | submit P f ih =>
    intro j h
    simp only [blocksAt, List.flatMap_cons, KBlk.vis, List.nil_append]
    exact ih _ j _

theorem preLog_congr (node : NodeAddress) (tape tape' : Nat → State) (H H' : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (m : Nat)
    (agreeT : ∀ j, j < m → tape j = tape' j) {n k : Nat} (C : CampNK n k) :
    ∀ (j : Nat) (h : History), h.replies.length = j → j ≤ m →
      (∀ e ∈ preLog (Round196.sampleN tape) (callCodeN node tape) Round155.tape Round155.tape
        D d H m C j h, H' e.1 = e.2) →
      preLog (Round196.sampleN tape') (callCodeN node tape') Round155.tape Round155.tape
        D d H' m C j h =
      preLog (Round196.sampleN tape) (callCodeN node tape) Round155.tape Round155.tape
        D d H m C j h := by
  induction C with
  | stop => intro j h hr hjm ag; rfl
  | ask a f ih =>
    intro j h hr hjm ag
    have hKa : H' a = H a := ag (a, H a) (by simp [preLog])
    simp only [preLog]
    rw [hKa]
    exact congrArg (List.cons _) (ih (H a) j ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩
      (by simpa using hr) hjm
      (fun e he => ag e (by simp only [preLog]; exact List.mem_cons_of_mem _ he)))
  | call f ih =>
    intro j h hr hjm ag
    by_cases hj : j = m
    · simp only [preLog, if_pos hj]
    · have lt : j < m := by omega
      simp only [preLog, if_neg hj] at ag ⊢
      have eP : eval H' (Round196.sampleN tape' j (Round155.tape j)) =
          eval H (Round196.sampleN tape j (Round155.tape j)) :=
        (Round196.sampleN_congr tape' tape j (agreeT j lt).symm H' _).trans
          (Round196.eval_congr_log H H' _ (fun e he => ag e (List.mem_append_left _ (List.mem_append_left _ he))))
      have eC : ∀ (x : Public) (hx : History), hx.replies.length = j →
          (∀ e ∈ (eval H (callCodeN node tape (Round155.tape j) x hx)).1, H' e.1 = e.2) →
          eval H' (callCodeN node tape' (Round155.tape j) x hx) =
            eval H (callCodeN node tape (Round155.tape j) x hx) := by
        intro x hx hxr agc
        rw [← callCodeN_congr_node node tape tape' hx (by rw [hxr]; exact agreeT j lt)]
        exact Round196.eval_congr_log H H' _ agc
      rw [eP]
      rw [eC _ _ (by simpa using hr) ?_]
      · congr 1
        exact ih _ (j+1) _ (by simp [hr]) (by omega)
          (fun e he => ag e (by simp only [List.mem_append]; exact Or.inr he))
      · exact fun e he => ag e (List.mem_append_left _ (List.mem_append_right _ he))
  | submit P f ih =>
    intro j h hr hjm ag
    simp only [preLog] at ag ⊢
    have eL : eval H' P = eval H P :=
      Round196.eval_congr_log H H' P (fun e he => ag e (List.mem_append_left _ (List.mem_append_left _ he)))
    have eV : eval H' (AspisR33.HitMass.verifier D d (eval H P).2) =
        eval H (AspisR33.HitMass.verifier D d (eval H P).2) :=
      Round196.eval_congr_log H H' _ (fun e he => ag e (List.mem_append_left _ (List.mem_append_right _ he)))
    rw [eL, eV]
    congr 1
    exact ih _ j _ (by simpa using hr) hjm
      (fun e he => ag e (by simp only [List.mem_append]; exact Or.inr he))

#print axioms preLog_consistent
#print axioms preLog_length_le
#print axioms vis_count
#print axioms preLog_congr
end AspisRR.Round339
end
