import Ranks15
noncomputable section
namespace V2.Coupling.Fifteen
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 Thirteen Fourteen
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online R3.Stop12
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option autoImplicit false
attribute [local irreducible] checkpoint nodes trial before Wire.encode joint columns
variable (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
  (s : Digest) (lo hi : SharedLoPoints) (e : Fin orderF ≃ Sound.F)
  (π : Equiv.Perm Observer.Expansion) (req : Request)
local notation "W" => bundle H s e π req
local notation "L" => MultiRho3.logOf e H req W
local notation "Z" => (fun j => challenges (replies L j))
local notation "A" => checkpoint H p tr s lo hi
local notation "d" => Trial.model e Trial.Domain.node

def fields (g : Gate15) (w : Bytes) :=
  ∃ b x y z r buf c h,
    g.next () = .ok (.Ok (b,x,y,z,r)) ∧ b.val.length = 32440 ∧ fit x y z ∧
    materials15 (pureDigest32 (block ∘ H)) p (Vec.deref (cut (frame b x y z))) () =
      .ok (.Ok (buf,c,h)) ∧ c.val.length = 480 ∧ h.val.length = 420 ∧
    w = frame b x y z ++ ProverRefine2.bytes c.val ++ ProverRefine2.bytes h.val

def arithmetic (i : Fin 8) :=
  let z := Z i
  if (d z).circle = none then A i = .ok (.Err .Rejected)
  else if (d z).scan = none then A i = .ok (.Err .Transcript)
  else ∃ g, A i = .ok (.Ok g) ∧
    if StrictRank.basis e z ∧ StrictRank.four (d z).joint then
      joint g = .ok true ∧
      if StrictRank.rank12 e Trial.Domain.node z then
        (∃ v, columns g = .ok (.Ok v)) ∧
          ∀ q, chooseSet z.1.2 = some q → fields H p g (Wire.encode (release L i q) i)
      else columns g = .ok (.Err .Rejected)
    else joint g = .ok false

theorem decision (h : ∀ i, live12 e W L i → arithmetic H p tr s lo hi e π req i) :
    branches H p tr s lo hi e π req := by
  intro i live
  specialize h i live
  have early (err : verifier.Error) (r : A i = .ok (.Err err)) : returns H p tr s lo hi i err := by
    apply (failure H p tr s lo hi i err).mp
    apply stopEarly
    rw [splitGate,r,bind_ok]
    rfl
  have reject (r : nodes H p tr s lo hi i = .ok (.Err .Rejected)) :=
    (failure H p tr s lo hi i .Rejected).mp (stopEarly H p tr s lo hi i _ r)
  unfold arithmetic at h
  unfold verdict12 StrictRank.check12
  dsimp only at h ⊢
  by_cases circle : (d (Z i)).circle = none
  · simp only [circle,ite_true] at h ⊢
    exact ⟨fun _ => early _ h,by simp,by simp⟩
  simp only [circle,ite_false] at h ⊢
  by_cases scan : (d (Z i)).scan = none
  · simp only [scan,ite_true] at h ⊢
    exact ⟨by simp,fun _ => early _ h,by simp⟩
  simp only [scan,ite_false] at h ⊢
  obtain ⟨g,hg,rest⟩ := h
  obtain ⟨no,yes⟩ := rankStep H p tr s lo hi i hg
  by_cases test : StrictRank.basis e (Z i) ∧ StrictRank.four (d (Z i)).joint
  · rw [ite_eq_left test] at rest ⊢
    obtain ⟨bad,good⟩ := yes rest.1
    have t := rest.2
    by_cases rank : StrictRank.rank12 e Trial.Domain.node (Z i)
    · rw [ite_eq_left rank] at t ⊢
      obtain ⟨⟨v,hv⟩,f⟩ := t
      refine ⟨by simp,by simp,fun _ q hq => ?_⟩
      obtain ⟨b,x,y,z,r,buf,c,k,run,post⟩ := f q hq
      exact ⟨r,b,x,y,z,buf,c,k,(good v hv).trans run,post⟩
    rw [ite_eq_right rank] at t ⊢
    exact ⟨fun _ => reject (bad t),by simp,by simp⟩
  rw [ite_eq_right test] at rest ⊢
  exact ⟨fun _ => reject (no rest),by simp,by simp⟩
#print axioms decision
end V2.Coupling.Fifteen
