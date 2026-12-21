import front.Merkle

noncomputable section
namespace V2Model.D1Route.Concrete
open V2.SimSound3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint

variable {k : ℕ}
variable {I V : Type} {n r : ℕ}

theorem dialogue_cost (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (t : Client I V n r) (ω : Fin n → SimStep) (Q : ℕ) (hq : r + 1124*n ≤ Q)
    (w : Words Q) (tr : Exchange.Trace) (p : Store) (a : Exchange.Trace)
    (qs : List I) (ps : List Digest) (log : Exchange.Trace) :
    blocks (dialogue e family t ω Q hq w tr p a qs ps log).2 ≤ blocks log + 2972*n := by
  induction t generalizing Q tr p a qs ps log with
  | done => exact le_rfl
  | ask b f ih =>
    simp only [dialogue]
    cases p b <;> apply ih
  | @pay n r i f ih =>
    simp only [dialogue]
    cases (ω 0).1 with
    | inr => exact (ih ..).trans (by omega)
    | inl t =>
      obtain ⟨rs,z,b,y⟩ := t
      dsimp only
      cases sampleOfZ e z with
      | none => exact (ih ..).trans (by omega)
      | some s =>
        refine (ih ..).trans ?_
        rw [blocks_append,blocks_append,merkle]
        apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (publication ..) (merkle_max s)) le_rfl) le_rfl).trans
        omega

theorem sha (b : Live.Plan I V n r k) (t : Live.Tape n r) :
    Work.charge (transcript k (simulate b t).2) ≤ 2972*n := by
  rw [transcript_charge,simulate,← Nat.zero_add (2972*n)]
  exact dialogue_cost ..

#print axioms dialogue_cost
#print axioms sha
end V2Model.D1Route.Concrete
