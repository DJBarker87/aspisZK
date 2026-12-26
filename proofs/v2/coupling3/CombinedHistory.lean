import CampaignLog

noncomputable section
namespace V2.Coupling.Settlement
open V2.Refine Sound.RO Sound.RO.Exchange
open ZK3.Campaign.Seeded.Online Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable (H : MultiRho3.Hash) (user : User)

/-- Conditions on a causal user and its tape along one chronological list.
The word on a repeated key is unconstrained. -/
def Feeds : (n : ℕ) → Trace → Words n → List Bytes → Prop
  | 0,_,_,ks => ks = []
  | _+1,_,_,[] => False
  | n+1,l,w,k::ks =>
    user n l = k ∧ (l.lookup k = none → w 0 = H k) ∧
    Feeds n ((k,H k)::l) (Fin.tail w) ks

theorem chronological (n : ℕ) (z : Trace) (w : Words n) (ks : List Bytes)
    (hz : Consistent (block ∘ H) z) (h : Feeds H user n z w ks) :
    ks.length = n ∧ byteRun user n z w = events H ks ++ z := by
  induction n generalizing z ks with
  | zero =>
    rw [Feeds] at h
    subst ks
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rw [Feeds] at h
      obtain ⟨ask,fresh,tail⟩ := h
      have ans : (z.lookup k).getD (w 0) = H k := by
        cases eq : z.lookup k with
        | none => exact fresh eq
        | some d => exact (hz k d eq).trans (roundtrip _)
      obtain ⟨size,run⟩ := ih ((k,H k)::z) _ _ (extend H [k] z hz) tail
      refine ⟨by rw [List.length_cons,size],?_⟩
      rw [byteRun,ask,ans,run]
      simp [events]

def chron (l : Trace) := l.reverse.map Prod.fst

theorem joined (ks : List Bytes) (z : Trace) (hz : events H (chron z) = z) :
    events H (chron (events H ks ++ z)) = events H ks ++ z := by
  have eq : chron (events H ks ++ z) = chron z ++ ks := by
    simp [chron,events,Function.comp_def]
  rw [eq,events,List.reverse_append,List.map_append]
  exact congrArg (events H ks ++ ·) hz

variable {I V E Q : Type} {n r : ℕ} (input : I → InputPair) (other : Retry5.Output → Wire.Result)
    (extra : MultiRho3.Hash → I → Digest → List Bytes)

theorem internal (t : Client I V n r) (seeds : Fin n → Digest)
    (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full)
    (hf : events H (chron full) = full) (x : Recorded I V)
    (mem : x ∈ (logged input other extra H t seeds tr qs full h).support) :
    events H (chron x.full) = x.full := by
  induction t generalizing tr qs full with
  | done v =>
    rw [logged,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact hf
  | ask k contn ih =>
    rw [logged] at mem
    exact ih _ _ _ _ _ _ (joined H [k] full hf) mem
  | pay j contn ih =>
    rw [logged] at mem
    have more := joined H (extra H j (seeds 0)).reverse full hf
    simp only [events,List.reverse_reverse] at more
    exact ih _ _ _ _ _ _ more mem

variable (execution : Trace × List I × V → List E) (queries : E → List Q) (invoke : Q → Call)

theorem complete (t : Client I V n r) (seeds : Fin n → Digest)
    (x : Recorded I V) (mem : x ∈ (logged input other extra H t seeds [] [] [] (.refl [])).support)
    (budget : ℕ) (w : Words budget)
    (schedule : Feeds H user budget [] w (chron (attach H execution queries invoke x).full)) :
    let y := attach H execution queries invoke x
    y.full.length = budget ∧ byteRun user budget [] w = y.full ∧ y.out.1.Sublist (byteRun user budget [] w) := by
  intro y
  have eq : events H (chron y.full) = y.full :=
    joined H _ _ (internal H input other extra t seeds [] [] [] (.refl []) rfl x mem)
  obtain ⟨sz,run⟩ := chronological H user budget [] w (chron y.full)
    (by intro k d e; cases e) schedule
  rw [eq,List.append_nil] at run
  rw [run]
  exact ⟨by simpa only [chron,List.length_map,List.length_reverse] using sz,rfl,y.asks⟩

#print axioms chronological
#print axioms internal
#print axioms complete
end V2.Coupling.Settlement
