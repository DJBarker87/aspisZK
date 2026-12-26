import model4.Comparisons
import model4.Work

noncomputable section
namespace V2Model.Work
open V2.Redirect2 V2.Campaign V2.Cost2 V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {I V : Type} {h m n r k Q u : ℕ} (E : Executions h m n r k)
    {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build) (law : PMF (Keys h))

def scan (z : Keys h × Live.Tape n r) :=
  let p := publish d z.1
  let b := build p
  comparisons d z.1 (Live.algorithm build p z.2) (S.dupClaim (Live.seen b.family b.client z.2))

def addScan (z : Keys h × Live.Tape n r) (a : Receipt k) : Receipt k :=
  { a with extra := List.replicate (scan S z).2 (.permute .outside) ++ a.extra }

theorem scanTotal (z : Keys h × Live.Tape n r) (a : Receipt k) :
    (addScan S z a).total ≤ a.total + 4*k*m + 4 := by
  have cost : (scan S z).2 ≤ 4*k*m + 4 := comparisonCost _ _ _ _
  have eq : charge (addScan S z a).extra = (scan S z).2 + charge a.extra := by
    simp [charge,addScan,price]
  unfold Receipt.total
  rw [eq]
  change charge a.caller + _ + charge a.batch ≤ _
  omega

def direct (n Q k u m : ℕ) : ℝ :=
  min 1 (error n Q + rate (Q+u) + rate (Q+u+4*k*m+4) + rate (Q+u))

/-- u bounds additional calls in each reduction, including all extractor
hashes. The nullifier log supplied here excludes only the two nested
comparisons and their fallback. They are added by the metered scan. -/
theorem secureDirect (M : Live.RunningModellingPremises d build S.honestData law)
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs) (P : Poseidon128 E)
    (owner : ∃ log, E.owner d (simWorldLaw v2EquivF_comp n r) (Live.algorithm build) log ∧
      ∀ p sw, (log p sw).total ≤ Q+u)
    (nf : ∃ log : Keys h × Live.Tape n r → Receipt k, E.pair (Live.simTapeJoint law n r)
      (fun z => (scan S z).1) (fun z => addScan S z (log z)) ∧ ∀ z, (log z).total ≤ Q+u)
    (salt : ∃ log, E.pair (Live.simTapeJoint law n r)
      (Live.saltReduction d build (Live.derivedLedgerOfTape S) S.dupClaim) log ∧
      ∀ z, (log z).total ≤ Q+u) :
    mass (run S law M) (loss S) ≤ direct n Q k u m := by
  obtain ⟨lo,oo,bo⟩ := owner
  obtain ⟨ln,onf,bn⟩ := nf
  obtain ⟨ls,os,bs⟩ := salt
  have result : (fun z => (scan S z).1) = Live.nfReduction d build S.dupClaim := by
    funext z
    exact comparisonResult d z.1 build S.dupClaim z.2
  rw [result] at onf
  refine secureAt E S law M A P (a := Q+u) (b := Q+u+4*k*m+4) (c := Q+u) ?_ ?_ ?_
  · exact ⟨fun p sw => (lo p sw).total, ⟨lo,oo,fun _ _ => le_rfl⟩,bo⟩
  · exact ⟨fun z => (addScan S z (ln z)).total, ⟨_,onf,fun _ => le_rfl⟩,fun z =>
      (scanTotal S z (ln z)).trans (Nat.add_le_add_right (Nat.add_le_add_right (bn z) _) _)⟩
  · exact ⟨fun z => (ls z).total, ⟨ls,os,fun _ => le_rfl⟩,bs⟩

/-- Two identical requests on a stopped submission, a pool hash, a pool
permutation and one raw compression in preprocessing. -/
theorem mixed :
    let l : List (Call 1) := [.permute .pool, .sha .pool (List.replicate 56 0) 0,
      .sha (.verifier 0) [] 1, .sha (.verifier 0) [] 1, .compress .outside]
    verifierReads 0 l = 2 ∧ (l.filterMap requestOf).length = 3 ∧ charge l = 6 := by decide

#print axioms scanTotal
#print axioms secureDirect
#print axioms mixed
end V2Model.Work
