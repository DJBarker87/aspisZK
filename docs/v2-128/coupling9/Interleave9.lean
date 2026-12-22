import Source7
noncomputable section
namespace V2.Coupling.R3.Atomic
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Campaign ZK3.Campaign.Seeded
open ZK3.Campaign.Seeded.Online Wire SimSound3 AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {I V S : Type} {n r : ℕ} (H : MultiRho3.Hash)

-- The two lists are the surrounding pool calls in the same transaction.
-- A transaction can end before the inner call to the verifier.
structure Transaction (b : Bytes) where
  before : List Bytes
  verify : Option Settlement.Call
  after : List Bytes
  same : ∀ a ∈ verify, ProverRefine2.bytes a.proof.val = b

abbrev Plan (I S : Type) := S → I → Fin 8 → (b : Bytes) → Transaction b × S

variable (plan : Plan I S)
def batch (s : S) (j : I) : Wire.Result → List Bytes × S
  | .proof i b =>
    let (t,s') := plan s j i b
    (t.before ++ t.verify.toList.flatMap (Settlement.keys H) ++ t.after,s')
  | _ => ([],s)

theorem ordered (spec : Refine.SHA (block ∘ H)) (s : S) (j : I) (i : Fin 8) (b : Bytes)
    (live : ∀ a ∈ (plan s j i b).1.verify, Settlement.actual a ≠ .div)
    (z : Trace) (hz : Refine.Consistent (block ∘ H) z) :
    let t := (plan s j i b).1
    let pre := Settlement.events H t.before ++ z
    let post := Settlement.replayList H t.verify.toList pre
    Settlement.events H t.after ++ post =
      Settlement.events H (batch H plan s j (.proof i b)).1 ++ z ∧
    ∀ a ∈ t.verify, ProverRefine2.bytes a.proof.val = b ∧ ∃ ps,
      Refine.Executes (Settlement.program a) ps (Settlement.actual a) ∧
        ps.map Refine.keyBytes = Settlement.keys H a := by
  intro t pre post
  constructor
  · unfold post
    rw [Settlement.ordered H spec _ (fun a m => live a (Option.mem_toList.mp m)) _
      (Settlement.extend H _ _ hz)]
    simp only [t,batch,Settlement.events,List.reverse_append,List.map_append,List.append_assoc]
  · intro a h
    exact ⟨t.same a h,(Settlement.hostCalls H a spec (live a h) _).mpr rfl⟩

variable (family : I → PublicPayment) (input : I → InputPair) (lo hi : SharedLoPoints)
  (other : Retry5.Output → Wire.Result) (body : Body I)

def interleaved : {n r : ℕ} → Client I V n r → Masters n → Ledger → S →
    (tr : Trace) → List I → (full : Trace) → tr.Sublist full → PMF (Recorded I V × Ledger × S)
  | _,_,.done v,_,z,s,tr,qs,full,h => v.map fun x => (⟨(tr,qs,x),full,h⟩,z,s)
  | _,_,.ask k f,m,z,s,tr,qs,full,h =>
    interleaved (f (H k)) m z s ((k,H k)::tr) qs ((k,H k)::full) (h.cons_cons _)
  | _,_,.pay j f,m,z,s,tr,qs,full,h =>
    let a := issue family input lo hi body H j (m 0) z
    let y := observe other a.out
    let tx := batch H plan s j y
    interleaved (f y) (Fin.tail m) a.store tx.2 tr (j::qs)
      (Settlement.events H (a.queries ++ tx.1) ++ full) (h.trans (List.sublist_append_right _ _))

variable (t : Client I V n r) (m : Masters n) (z : Ledger) (s : S)
  (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full)
local notation "run₀" => interleaved H plan family input lo hi other body t m z s tr qs full h

theorem erase :
    (run₀).map (fun y => y.1.out) =
      execute input (digestAt family H) lo hi other H (SimSound3.record t tr qs) m z := by
  induction t generalizing z s tr qs full with
  | done => rw [interleaved,SimSound3.record,execute,PMF.map_comp]; rfl
  | ask k f ih => rw [interleaved,SimSound3.record,execute]; exact ih _ _ _ _ _ _ _ _
  | pay j f ih =>
    rw [interleaved,SimSound3.record,execute,ih]
    obtain ⟨out,st⟩ := sameReturn 8
      (schedule H (m 0) (digestAt family H j) (input j) lo hi (body H j (m 0)))
      (actions input (digestAt family H) lo hi H j (m 0)) z (fun _ => rfl) (fun _ => rfl)
    have eq : (issue family input lo hi body H j (m 0) z).out = _ := out
    have es : (issue family input lo hi body H j (m 0) z).store = _ := st
    rw [eq,es]

theorem consistent (hf : Refine.Consistent (block ∘ H) full) (x : Recorded I V × Ledger × S)
    (mem : x ∈ (run₀).support) : Refine.Consistent (block ∘ H) x.1.full := by
  induction t generalizing z s tr qs full with
  | done =>
    rw [interleaved,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact hf
  | ask k f ih =>
    rw [interleaved] at mem
    exact ih _ _ _ _ _ _ _ _ (Settlement.extend H [k] full hf) mem
  | pay j f ih =>
    rw [interleaved] at mem
    exact ih _ _ _ _ _ _ _ _ (Settlement.extend H _ full hf) mem

#print axioms ordered
#print axioms erase
#print axioms consistent
end V2.Coupling.R3.Atomic
