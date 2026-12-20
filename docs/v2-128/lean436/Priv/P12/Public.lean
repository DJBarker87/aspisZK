import Priv.P12.ProofSize

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Hybrid Hybrid.Lazy Sound.RO Sound.RO.Exchange Deferred Honest
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ Sound.F)
  (input : I → Input) (render : Input → Renderer) (w : ∀ i, Witness (input i))

local notation "sim" => simulator R e input render

def projectedCampaign : {n r : ℕ} → Strategy I V n r → Store → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      projectedCampaign (k (response R h b z)) (save R h b z)
  | _,_,.pay i k,h => (uniformOfFintype AllWords).bind fun x =>
      let o := report e (render (input i)) (w i) x
      projectedCampaign (k o) (publish h o)

theorem projectedPrivacy (t : Strategy I V n r) (h : Store) :
    Close (projectedCampaign R e input render w t h) (sim t h) (n * Strict.loss) := by
  induction t generalizing h with
  | done v =>
    rw [projectedCampaign,simulator,Nat.cast_zero,zero_mul]
    exact Close.same _
  | @ask n r b k ih =>
    rw [projectedCampaign,simulator]
    exact Secret.mix _ (fun z => ih _ _)
  | @pay n r i k ih =>
    let next := fun o => sim (k o) (publish h o)
    have last := post (masked e (render (input i)) (w i)) next
    rw [bind_map] at last
    rw [projectedCampaign,simulator,Nat.cast_succ,add_mul,one_mul]
    refine Close.trans ?_ last
    apply Secret.mix
    exact fun _ => ih _ _

theorem shape (a : Input)
    (valid : ∀ u rs t b y, Fits (serialise (render a u rs t b y)))
    (z : Outcome) (h : z ∈ (simulate e (render a)).support) :
    Fits (serialise z) := by
  rw [simulate,mem_support_bind_iff] at h
  obtain ⟨u,_,hu⟩ := h
  unfold generate at hu
  generalize 8 = k at hu
  generalize ([] : List Reason) = rs at hu
  induction k generalizing rs with
  | zero =>
    simp only [retry,simulated,terminal,mem_support_pure_iff] at hu
    subst z; trivial
  | succ k ih =>
    rw [retry,mem_support_bind_iff] at hu
    obtain ⟨i,_,hi⟩ := hu
    split at hi
    · exact ih _ hi
    next t _ =>
      cases t with
      | none =>
        simp only [simulated,terminal,mem_support_pure_iff] at hi
        subst z; trivial
      | some t =>
        simp only [simulated,terminal,simTape,dummy,mem_support_bind_iff,mem_support_pure_iff] at hi
        obtain ⟨b,_,y,_,rfl⟩ := hi
        exact valid u rs t b y

#print axioms projectedPrivacy
#print axioms shape
end V2.ZK.Campaign.Seeded.Online.Wire
