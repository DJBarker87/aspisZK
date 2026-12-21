import priv3.Secure

noncomputable section
namespace V2Model.Work
open PMF V2.Sound.RO V2.Sound.RO.Exchange V2.SimSound3
open V2.ZK3 V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.MultiRho3 V2.Redirect2 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The caller's own work includes setup, preprocessing and retries. -/
inductive Caller (k : ℕ)
  | outside
  | verifier (i : Fin k)
  | pool

inductive Call (k : ℕ)
  | sha (who : Caller k) (input : Bytes) (reply : Digest)
  | compress (who : Caller k)
  | permute (who : Caller k)

variable {k : ℕ}

/-- SHA-256 appends one padding byte, zeroes and eight length bytes. -/
def blocks (bytes : ℕ) := (bytes + 8) / 64 + 1

def price : Call k → ℕ
  | .sha _ b _ => blocks b.length
  | .compress _ | .permute _ => 1

def charge (l : List (Call k)) := (l.map price).sum

def requestOf : Call k → Option (Bytes × Digest)
  | .sha _ b y => some (b,y)
  | _ => none

theorem count_le (l : List (Call k)) : (l.filterMap requestOf).length ≤ charge l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases a <;> simp only [List.filterMap_cons, requestOf, List.length_cons,
      charge, List.map_cons, List.sum_cons, price, blocks] at * <;> omega

def verifierReads (i : Fin k) (l : List (Call k)) :=
  l.countP (fun c => match c with
    | .sha (.verifier j) _ _ => i == j
    | _ => false)

/-- A reservation is optional. The campaign theorem charges actual calls
even when the sender stops before the first hash. -/
theorem reservation (l : List (Call k))
    (prefixBound : ∀ i, verifierReads i l ≤ 1369) :
    ∑ i, verifierReads i l ≤ 1369 * k := by
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => prefixBound i)

theorem boundaries : blocks 0 = 1 ∧ blocks 55 = 1 ∧ blocks 56 = 2 ∧
    blocks 64 = 2 ∧ blocks 2142 = 34 := by decide

variable {I V : Type} {n r h m : ℕ}

private theorem recordLength (family : I → PublicPayment) (w : Live.HonestData family)
    (c : Client I V n r) (H : Bytes → Digest) (x : Fin n → Digest)
    (tr : Trace) (qs : List I) (out : Live.CampaignOut I V)
    (mem : out ∈ (executeWith traceOrder v2EquivF_comp H
      (calls family w (record c tr qs)) x).support) :
    out.1.length = r + tr.length := by
  induction c generalizing tr qs with
  | done v =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith, PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    simp
  | ask b f ih =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith] at mem
    have eq := ih (H b) x ((b,H b)::tr) qs mem
    rw [eq, List.length_cons]
    omega
  | pay i f ih =>
    simp only [V2.SimSound3.record, V2.MultiRho3.calls, client, instantiate, executeWith] at mem
    exact ih _ (Fin.tail x) tr (i::qs) mem

variable {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build) (law : PMF (Keys h))
    (M : Live.RunningModellingPremises d build S.honestData law)

abbrev run := Live.runningCampaign law d build S.honestData M.seedLaw

theorem requests (out : Keys h × Live.CampaignOut I V) (mem : out ∈ (run S law M).support) :
    out.2.1.length = r := by
  obtain ⟨x,_,hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
  rw [PMF.support_map] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  exact recordLength _ (S.honestData x) _ _ z.2 [] [] v hz

/-- Instrumented executions can differ even if their public observations agree.
The projection retains the complete recorded query and reply sequence, newest
first, including duplicate calls. The cap applies on every supported path. -/
structure WorkAccounting (Q : ℕ)
    (runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))) : Prop where
  projection : runs.map Prod.fst = run S law M
  log : ∀ z ∈ runs.support, z.2.filterMap requestOf = z.1.2.1
  budget : ∀ z ∈ runs.support, charge z.2 ≤ Q

theorem WorkAccounting.reads {Q : ℕ}
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs) : r ≤ Q := by
  obtain ⟨z,hz⟩ := runs.support_nonempty
  have mem : z.1 ∈ (run S law M).support := by
    rw [← A.projection, PMF.support_map]
    exact ⟨z,hz,rfl⟩
  rw [← requests S law M _ mem, ← A.log z hz]
  exact (count_le _).trans (A.budget z hz)

#print axioms count_le
#print axioms reservation
#print axioms boundaries
#print axioms requests
#print axioms WorkAccounting.reads
end V2Model.Work
