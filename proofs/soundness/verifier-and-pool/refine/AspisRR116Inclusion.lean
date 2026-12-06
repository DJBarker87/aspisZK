import AspisRR116Prediction
import AspisRR115Inclusion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The authorized strengthening, retaining the exact selector, origin gate,
chronological index, inventory and full scanner event of round 115. -/
def E_j (iv : State) (Q : Nat) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  ∃ (f : Round72.QueryCut) (s : Round105.Selection),
    (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
    Round110.selector (Round105.prefixOfCut f) = some s ∧
    EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate f.origin ∧
    Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
      (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
      (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
      ((run H T).1.drop j,())

/-- Exact cache receipt, derived from consistency of the actual prefix. -/
theorem prefixTable_cached (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1) :
    ∀ av ∈ log, Round113.prefixTable log av.1 = some av.2 := by
  have preserve : ∀ xs : List (Bytes × State),
      (∀ av ∈ xs, av.2 = H av.1) → ∀ t : Table Bytes State,
      ∀ a, t a = some (H a) →
      xs.foldl (fun t av => put t av.1 av.2) t a = some (H a) := by
    intro xs
    induction xs with
    | nil => intro _ t a hit; exact hit
    | cons av xs ih =>
      intro con t a hit
      apply ih (fun x hx => con x (List.mem_cons_of_mem _ hx))
      by_cases eq : a = av.1
      · rw [eq]
        simp only [put,ite_true]
        rw [con av List.mem_cons_self]
      · simp only [put,if_neg eq,hit]
  have member : ∀ xs : List (Bytes × State),
      (∀ av ∈ xs, av.2 = H av.1) → ∀ t : Table Bytes State,
      ∀ av ∈ xs, xs.foldl (fun t av => put t av.1 av.2) t av.1 = some av.2 := by
    intro xs
    induction xs with
    | nil => intro _ t av mem; cases mem
    | cons x xs ih =>
      intro con t av mem
      rcases List.mem_cons.mp mem with eq | old
      · subst av
        rw [List.foldl_cons,con x List.mem_cons_self]
        apply preserve xs (fun av h => con av (List.mem_cons_of_mem _ h))
        simp only [put,ite_true,con x List.mem_cons_self]
      · exact ih (fun av h => con av (List.mem_cons_of_mem _ h)) (put t x.1 x.2) av old
  exact member log consistent emptyTable

/-- Public finite-chain replay helper; no kernel reduction of states. -/
theorem receipt_states (H : Bytes → State) (log : List (Bytes × State))
    (a : Bytes) (states blocks : Fin 8 → State)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (receipt : Round102.ChainReceipt a states blocks (log,())) :
    ∀ i, states i = Round102.chainState H a i.val := by
  have step : ∀ n (h : n < 8), states ⟨n,h⟩ = Round102.chainState H a n := by
    intro n
    induction n with
    | zero => intro h; exact consistent _ receipt.1
    | succ n ih =>
      intro h
      have e := consistent _ (receipt.2.1 ⟨n,by omega⟩)
      change states ⟨n+1,h⟩ = H (Fixed.advanceInput (Round102.chainState H a n))
      change states ⟨n+1,h⟩ = H (Fixed.advanceInput (states ⟨n,by omega⟩)) at e
      rw [e,ih (by omega)]
  exact fun i => step i.val i.isLt

/-- The unchanged full scanner event already certifies all-eight absence;
it therefore supplies the new prefix test at the same selected cut. -/
theorem E_double_prime_subset (iv : State) (Q : Nat) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat)
    (old : Round115.E''_j iv Q H T j) : E_j iv Q H T j := by
  obtain ⟨f,s,atCut,len,selected,eligible,origin,event⟩ := old
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? atCut)).1
  have whole : (run H T).1 = f.beforeLog ++ (f.address,f.answer)::tail := by simpa using split
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  have cp : ∀ av ∈ f.beforeLog, av.2 = H av.1 := by
    intro av mem
    apply consistent av
    rw [whole]
    exact List.mem_append_left _ mem
  have recombine : f.beforeLog ++ (run H T).1.drop j = (run H T).1 := by
    rw [whole,← len,List.drop_left]
  have fresh : ∀ i : Fin 8, ∀ answer,
      (Fixed.challengeInput (Round102.chainState H
        (Round113.selectedAbsorb (Round105.prefixOfCut f) s) i.val),answer) ∉ f.beforeLog := by
    obtain ⟨states,blocks,receipt,absent,_,_,_⟩ := event
    change Round102.ChainReceipt _ states blocks (f.beforeLog ++ (run H T).1.drop j,()) at receipt
    rw [recombine] at receipt
    have eq := receipt_states H _ _ states blocks consistent receipt
    intro i answer hit
    have cached := prefixTable_cached H f.beforeLog cp _ hit
    have missing := absent i
    rw [eq i] at missing
    rw [cached] at missing
    contradiction
  exact ⟨f,s,atCut,len,selected,of_all_absent H _ s cp eligible fresh,origin,event⟩

/-- Prefix-gate definition for the requested per-index product and count.
There is no completed-observation gate hidden here. -/
def Gate (f : Round105.Prefix) : Prop :=
  ∃ s, Round110.selector f = some s ∧ EarliestEligible f s ∧ Round115.OriginGate f.origin

/-- Accepted earliest inclusion, with precisely the existing operational premises. -/
theorem accepted_E_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E_j iv Q H T j := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal
  obtain ⟨j,event⟩ := Round115.accepted_E_double_prime_inclusion H x0 iv n c Q Q_H Q_S
    sample runs code provider law sourceBudget nc pc adv D coins honest budget accepted
    noMissing noCollision noDuplicate noOutside noReuse hashBudget samplerTotal
  exact ⟨j,E_double_prime_subset iv Q H T j event⟩

#print axioms accepted_E_inclusion
#print axioms prefixTable_cached
#print axioms receipt_states
#print axioms E_double_prime_subset
end AspisRR.Round116
end
