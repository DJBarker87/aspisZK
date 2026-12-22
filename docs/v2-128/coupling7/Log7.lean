import Witness7
import SettlementLog

noncomputable section
namespace V2.Coupling.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

open AspisV2Prover f5w24_prover
variable {I V : Type} {n r : ℕ}

theorem sameReturn (m : ℕ) (a b : Fin m → Step) (z : Ledger)
    (key : ∀ i, (a i).key = (b i).key)
    (val : ∀ i, item (a i) = item (b i)) :
    (walk m a z).out = (walk m b z).out ∧ (walk m a z).store = (walk m b z).store := by
  induction m generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    simp only [walk,key,val]
    split
    · exact ⟨rfl,rfl⟩
    next z' _ =>
      split
      · exact ih (Fin.tail a) (Fin.tail b) z' (fun i => key i.succ) (fun i => val i.succ)
      · exact ⟨rfl,rfl⟩

abbrev Body (I : Type) := MultiRho3.Hash → I → Digest → Fin 8 → List Bytes

variable (family : I → PublicPayment) (input : I → InputPair) (lo hi : SharedLoPoints)
  (other : Retry5.Output → Wire.Result) (body : Body I) (H : MultiRho3.Hash)

/-- The statement hash in wallet_driver::run precedes the first reservation.
The body callback supplies keys in chronological order. -/
def issue (j : I) (s : Digest) (z : Ledger) :=
  let key := List.ofFn (statement (family j)).bytes.bytes
  prepend [key] (walk 8 (schedule H s (H key) (input j) lo hi (body H j s)) z)

theorem order (j : I) (s : Digest) (z : Ledger) (old : z.Nodup) :
    let k := List.ofFn (statement (family j)).bytes.bytes
    let x := schedule H s (H k) (input j) lo hi (body H j s)
    let a := issue family input lo hi body H j s z
    (a.queries = k :: ((List.finRange 8).filter (prior x)).flatMap
      (fun i => retry s i ++ body H j s i)) ∨
    ∃ before v rest, reached 8 x = before ++ v :: rest ∧ v.key ∈ inserted before z ∧
      a = ⟨refused,inserted before z,k :: (ordered before ++ v.retry)⟩ := by
  intro k x a
  rcases prefixCases 8 x z old with ok|⟨pre,v,post,e,_,mem,hit⟩
  · exact .inl (congrArg (List.cons k) (issued H s (H k) (input j) lo hi (body H j s) z ok))
  · exact .inr ⟨pre,v,post,e,mem,congrArg (prepend [k]) hit⟩

def journal : {n r : ℕ} → Client I V n r → Masters n → Ledger →
    (tr : Trace) → List I → (full : Trace) → tr.Sublist full → PMF (Recorded I V × Ledger)
  | _,_,.done v,_,z,tr,qs,full,h => v.map fun x => (⟨(tr,qs,x),full,h⟩,z)
  | _,_,.ask k f,s,z,tr,qs,full,h =>
    journal (f (H k)) s z ((k,H k)::tr) qs ((k,H k)::full) (h.cons_cons _)
  | _,_,.pay j f,s,z,tr,qs,full,h =>
    let a := issue family input lo hi body H j (s 0) z
    journal (f (observe other a.out)) (Fin.tail s) a.store tr (j::qs)
      (Settlement.events H a.queries ++ full) (h.trans (List.sublist_append_right _ _))

theorem eraseJournal (t : Client I V n r) (s : Masters n) (z : Ledger)
    (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full) :
    (journal family input lo hi other body H t s z tr qs full h).map (fun y => y.1.out) =
      execute input (digestAt family H) lo hi other H (SimSound3.record t tr qs) s z := by
  induction t generalizing z tr qs full with
  | done => rw [journal,SimSound3.record,execute,PMF.map_comp]; rfl
  | ask k f ih => rw [journal,SimSound3.record,execute]; exact ih _ _ _ _ _ _ _
  | pay j f ih =>
    rw [journal,SimSound3.record,execute,ih]
    obtain ⟨out,st⟩ := sameReturn 8
      (schedule H (s 0) (digestAt family H j) (input j) lo hi (body H j (s 0)))
      (actions input (digestAt family H) lo hi H j (s 0)) z (fun _ => rfl) (fun _ => rfl)
    have eq : (issue family input lo hi body H j (s 0) z).out = _ := out
    have es : (issue family input lo hi body H j (s 0) z).store = _ := st
    rw [eq,es]

theorem consistent (t : Client I V n r) (s : Masters n) (z : Ledger)
    (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full)
    (hf : Refine.Consistent (block ∘ H) full) (x : Recorded I V × Ledger)
    (mem : x ∈ (journal family input lo hi other body H t s z tr qs full h).support) :
    Refine.Consistent (block ∘ H) x.1.full := by
  induction t generalizing z tr qs full with
  | done =>
    rw [journal,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact hf
  | ask k f ih =>
    rw [journal] at mem
    exact ih _ _ _ _ _ _ _ (Settlement.extend H [k] full hf) mem
  | pay j f ih =>
    rw [journal] at mem
    exact ih _ _ _ _ _ _ _ (Settlement.extend H _ full hf) mem

#print axioms sameReturn
#print axioms order
#print axioms eraseJournal
#print axioms consistent
end V2.Coupling.R3
