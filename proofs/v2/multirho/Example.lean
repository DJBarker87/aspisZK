import RunningPrivacy

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire Joint ProverRefine2 ZK.P15
abbrev Observation := Digest × Wire.Result × Digest × Wire.Result

def followUp (d : Digest) : Wire.Result → Bytes
  | .proof i b => octets d ++ [i.val.toUInt8] ++ b.take 32
  | .failedSeed => [1]
  | .failedScan => [2]
  | .exhausted => []

def observer : Client Unit Observation 2 2 :=
  .ask [] fun d =>
    .pay () fun x =>
      .ask (followUp d x) fun v =>
        .pay () fun y => .done (PMF.pure (d,x,v,y))

def productLaw (R : Finset Bytes) (n : ℕ) : PMF (Randomness R n) :=
  (uniformOfFintype (Table R)).bind fun t =>
    (uniformOfFintype (Fin n → Digest)).bind fun x => PMF.pure (t,x)

def fieldEncoding : Fin orderF ≃ Sound.F := (Fintype.equivFin Sound.F).symm
local notation "E" => fieldEncoding
local notation "W" => wRustWitness fieldEncoding
def inputs := universeFor traceOrder E wFamily W observer
def twoPayments := runWith traceOrder E wFamily W observer (productLaw inputs 2)

attribute [local irreducible] realArith wTraceLog wRustWitness visit Wire.serialise
  Wire.domain gather in
theorem allFirstAnswers (d : Digest) : ∃ x ∈ twoPayments.support, x.1 = d := by
  have inside : ([] : Bytes) ∈ inputs := by
    unfold inputs universeFor keys Wire.domain
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    rw [observer,footprint]
    exact Finset.mem_insert_self ..
  let u : Table inputs := fun _ => d
  let x : Fin 2 → Digest := fun _ => 0
  let H := Deferred.oracle inputs start u
  have first : H [] = d := by simp only [H,Deferred.oracle,start,Option.getD_none,dite_eq_left inside,u]
  suffices ∃ y ∈ (executeWith traceOrder E H (calls wFamily W observer) x).support, y.1 = d by
    obtain ⟨y,hy,he⟩ := this
    refine ⟨y,(PMF.mem_support_bind_iff _ _ _).mpr ⟨(u,x),?_,hy⟩,he⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨u,mem_support_uniformOfFintype _,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,mem_support_uniformOfFintype _,(PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  simp only [calls,observer,client,instantiate,executeWith,PMF.mem_support_pure_iff,first]
  exact ⟨_,rfl,rfl⟩

theorem nonconstant :
    ∃ x ∈ twoPayments.support, ∃ y ∈ twoPayments.support, x ≠ y := by
  obtain ⟨x,hx,h₀⟩ := allFirstAnswers 0
  obtain ⟨y,hy,h₁⟩ := allFirstAnswers 1
  exact ⟨x,hx,y,hy,fun eq => (by decide : (0 : Digest) ≠ 1)
    (h₀.symm.trans ((congrArg Prod.fst eq).trans h₁))⟩

attribute [local irreducible] realArith wTraceLog in
theorem twoPaymentPrivacy :
    ZK.Close twoPayments (freshOn E wFamily W observer inputs) (seedCost 2 2 0 0) ∧
    ZK.Close twoPayments (interact E wFamily observer start) (campaignBound 2 2 0 0) := by
  exact ⟨reorderDistance traceOrder E wFamily W observer (productLaw inputs 2) rfl 2 0 0 (by decide),
    runningPrivacy E wFamily W observer (productLaw inputs 2) rfl 2 0 0 (by decide)
      (fun i => (wRustRealWitnesses E i).1)⟩

#print axioms allFirstAnswers
#print axioms nonconstant
#print axioms twoPaymentPrivacy
end V2.MultiRho
