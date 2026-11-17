import AspisRR72ChronologicalCandidates

/-! Round 75: sampler reads are charged occurrence by occurrence. No new
security event, origin exclusion, or challenge-law premise is introduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round75
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
variable {O : Type}
attribute [local instance] Classical.propDecidable

/-- Exact total sampler oracle reads, including cache hits and duplicates. -/
def samplerReads (H : Bytes → State) (T : Trace SRun O) : Nat :=
  ((Round72.cuts H T [] []).filter (fun f => f.origin = .sampler)).length

/-- Both origins are retained in their original chronological order. -/
def paid (H : Bytes → State) (T : Trace SRun O) : List Round72.QueryCut :=
  (Round72.cuts H T [] []).filter
    (fun f => f.origin = .adversary ∨ f.origin = .sampler)

/-- One additional final-submission slot, exactly as in round 72. -/
def family (H : Bytes → State) (T : Trace SRun O) : Finset Nat :=
  Finset.range ((paid H T).length + 1)

theorem split_count (xs : List Round72.QueryCut) :
    (xs.filter (fun f => f.origin = .adversary ∨ f.origin = .sampler)).length =
      (xs.filter (fun f => f.origin = .adversary)).length +
      (xs.filter (fun f => f.origin = .sampler)).length := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
      simp only [Bool.decide_or] at ih
      cases ho : f.origin <;> simp [List.filter,ho,ih] <;> omega

/-- Before/after equality; the increase is precisely the sampler's work. -/
theorem before_after (H : Bytes → State) (T : Trace SRun O) :
    (paid H T).length = (Round72.paid H T).length + samplerReads H T ∧
    (family H T).card = (Round72.family H T).card + samplerReads H T := by
  have eq := split_count (Round72.cuts H T [] [])
  constructor
  · exact eq
  · simp only [family,Round72.family,Finset.card_range]
    change (paid H T).length + 1 = (Round72.paid H T).length + 1 + samplerReads H T
    change (paid H T).length = (Round72.paid H T).length + samplerReads H T at eq
    omega

/-- Every paid slot still carries its original strict prior cut. -/
theorem charged_slot (H : Bytes → State) (T : Trace SRun O) (i : Nat)
    (hi : i < (paid H T).length) :
    i ∈ family H T ∧ ∃ f, (paid H T)[i]? = some f ∧
      (f.origin = .adversary ∨ f.origin = .sampler) ∧
      (∃ suffix, (VisitTrace.run H T).1 =
        f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
      (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  let f := (paid H T)[i]
  have member : f ∈ paid H T := List.getElem_mem hi
  obtain ⟨all,origin⟩ := List.mem_filter.mp member
  have pref := Round72.cut_prefix H T [] [] f all
  exact ⟨Finset.mem_range.mpr (by omega),f,List.getElem?_eq_getElem hi,
    by simpa using origin,by simpa using pref⟩

/-- Q_S is an explicit numeric name for the exact sampler read total.
The equality is accounting, not a sampler-domain or query-freedom premise. -/
theorem experiment_count {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H Q_S : Nat)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H →
    samplerReads H T = Q_S → (family H T).card ≤ Q_H + Q_S + 1 := by
  intro T budget total
  have old : (Round72.family H T).card ≤ Q_H+1 :=
    Round72.experiment_count H sample code nc pc adv Q_H D d budget
  have eq := (before_after H T).2
  omega

#print axioms split_count
#print axioms before_after
#print axioms charged_slot
#print axioms experiment_count
end AspisRR.Round75
end
