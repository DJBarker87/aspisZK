import AspisRR99RawLawAudit

/-! Earliest first-definition indexing and its local oracle law. These
symbolic facts do not identify the joint scanner law at an indexed cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round100
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Well-order the actual first-definition indices, rather than choosing
block zero. This is symbolic even when the indices themselves are large. -/
theorem earliest_index {Block : Type} [Nonempty Block] (index : Block → Nat) :
    ∃ d, ∀ b, index d ≤ index b := by
  have existsIndex : ∃ n, ∃ d, index d = n := ⟨index (Classical.choice inferInstance),
    Classical.choice inferInstance,rfl⟩
  obtain ⟨d,atMin⟩ := Nat.find_spec existsIndex
  refine ⟨d,?_⟩
  intro b
  rw [atMin]
  exact Nat.find_min' existsIndex ⟨b,rfl⟩

/-- For ANY nonempty block family actually read by this trace, choose the
first definition occurring earliest. No family address occurs before it.
No paid-origin, injectivity of chains, owner, or statistical claim is made. -/
theorem earliest_definition {Block : Type} [Nonempty Block]
    (H : Bytes → State) (T : Trace SRun (AspisRR.Outcome × Bool))
    (address : Block → Bytes)
    (recorded : ∀ b, Read (run H T).1 (address b)) :
    ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H T [] [])[j]? = some f ∧
      f.address = address d ∧ f.answer = H (address d) ∧ f.beforeLog.length = j ∧
      j = firstIdx (address d) (run H T).1 ∧
      (∀ b, j ≤ firstIdx (address b) (run H T).1) ∧
      (∀ b i, i < j → ∀ value, (run H T).1[i]? ≠ some (address b,value)) := by
  obtain ⟨d,minimal⟩ := earliest_index (fun b => firstIdx (address b) (run H T).1)
  obtain ⟨value,read⟩ := Round95.firstIdx_read _ _ (recorded d)
  have valueEq : value = H (address d) := by
    have mem := List.mem_of_getElem? read
    rw [congrArg Prod.fst (run_projection H T)] at mem
    exact FS.eval_consistent H _ _ mem
  obtain ⟨f,cut,addr,answer,len,_,_,_⟩ :=
    Round73.read_attachment H T _ _ value read
  refine ⟨d,firstIdx (address d) (run H T).1,f,cut,addr,
    answer.trans valueEq,len,rfl,minimal,?_⟩
  intro b i before value hit
  exact Round95.firstIdx_fresh (run H T).1 (address b) i
    (lt_of_lt_of_le before (minimal b)) (address b,value) hit rfl

/-- Exactly the available first-definition law, WITH the actual continuation
and retained table. It does not replace that continuation by an independent
whole-chain scanner. Freshness is the local branch condition. -/
theorem fresh_continuation {I A O : Type} [DecidableEq I] [Fintype A]
    (t : Table I A) (a : I) (next : A → Program I A O)
    (fresh : t a = none) (observe : View I A O → ℚ) :
    lazyMean (.ask a next) t observe =
      mean (fun answer => lazyMean (next answer) (put t a answer)
        (fun v => observe ((a,answer)::v.1,v.2))) := by
  simp only [lazyMean,fresh]

#print axioms earliest_index
#print axioms earliest_definition
#print axioms fresh_continuation
end AspisRR.Round100
end
