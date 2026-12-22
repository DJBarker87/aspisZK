import Return14

noncomputable section
namespace V2.Coupling.Fourteen
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover alloc.vec
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3.Stop12 ZK3.Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 480000

-- Abstract over Parts and Layout in the single-attempt classification.
-- The classification contains no statement about the balanced log.
variable {Part : Type} (layout : Fin 8 → Vec U8 → Part → Prop)
    (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints)
    (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log)
local notation "T" => trial H p tr s lo hi
local notation "Z" => (fun i => challenges (replies l i))

def classified := ∀ i, live12 e w l i →
  T i = .ok (.Err .Rejected) ∨ T i = .ok (.Err .Transcript) ∨
    ∃ v ranks b, T i = .ok (.Ok (v,ranks)) ∧ layout i v b

def agrees := ∀ i, live12 e w l i →
  (T i = .ok (.Err .Rejected) → (verdict12 e l i).isLeft) ∧
  (T i = .ok (.Err .Transcript) → verdict12 e l i = .inr none) ∧
  (∀ v ranks b, T i = .ok (.Ok (v,ranks)) → layout i v b →
    verdict12 e l i = .inr (some (Z i)) ∧
    ∀ q, chooseSet (Z i).1.2 = some q →
      ProverRefine2.bytes v.val = Wire.encode (release l i q) i)

attribute [local irreducible] trial Wire.encode verdict12

-- A winning verdict supplies the same challenges and a successful scan.
private theorem cases12 (i : Fin 8) :
    (verdict12 e l i).isLeft ∨ verdict12 e l i = .inr none ∨
    (verdict12 e l i = .inr (some (Z i)) ∧ ∃ q, chooseSet (Z i).1.2 = some q) := by
  cases h : verdict12 e l i with
  | inl => exact .inl rfl
  | inr x =>
    cases x with
    | none => exact .inr (.inl rfl)
    | some z =>
      unfold verdict12 at h
      obtain ⟨a,_,_,eq⟩ := (StrictRank.publishes12 e Trial.Domain.node (Z i) z).mp h
      exact .inr (.inr ⟨by rw [eq],Option.ne_none_iff_exists'.mp a.2.1⟩)

theorem bridge (run : classified layout H p tr s lo hi e w l) :
    agrees layout H p tr s lo hi e w l ↔ stages H p tr s lo hi e w l := by
  rw [stageIff]
  constructor
  · intro h
    constructor
    · intro i live reject
      obtain ⟨_,scan,win⟩ := h i live
      rcases run i live with hit|hit|⟨v,r,b,hit,ok⟩
      · exact hit
      · rw [scan hit] at reject; contradiction
      · rw [(win v r b hit ok).1] at reject; contradiction
    · intro i live scan
      obtain ⟨reject,_,win⟩ := h i live
      rcases run i live with hit|hit|⟨v,r,b,hit,ok⟩
      · have no := reject hit; rw [scan] at no; contradiction
      · exact hit
      · have no := (win v r b hit ok).1; rw [scan] at no; cases no
    · intro i live win q hq
      obtain ⟨reject,scan,emit⟩ := h i live
      rcases run i live with hit|hit|⟨v,r,b,hit,ok⟩
      · have no := reject hit; rw [win] at no; contradiction
      · have no := scan hit; rw [win] at no; cases no
      · exact ⟨v,r,hit,(emit v r b hit ok).2 q hq⟩
  · intro h i live
    rcases cases12 e l i with reject|scan|⟨win,q,hq⟩
    · rw [h.reject i live reject]
      exact ⟨fun _ => reject,fun no => (by cases Result.ok_injective no),
        fun _ _ _ no => (by cases Result.ok_injective no)⟩
    · rw [h.scan i live scan]
      exact ⟨fun no => (by cases Result.ok_injective no),fun _ => scan,
        fun _ _ _ no => (by cases Result.ok_injective no)⟩
    · obtain ⟨v,r,hit,bytes⟩ := h.emit i live win q hq
      rw [hit]
      refine ⟨fun no => (by cases Result.ok_injective no),fun no => (by cases Result.ok_injective no),?_⟩
      intro a b _ eq _
      cases core.result.Result.Ok.inj (Result.ok_injective eq)
      refine ⟨win,?_⟩
      intro q' hq'
      cases Option.some.inj (hq.symm.trans hq')
      exact bytes

#print axioms bridge
end V2.Coupling.Fourteen
