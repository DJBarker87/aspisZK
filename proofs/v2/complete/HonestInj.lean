import CompleteV2
import CollisionMain

/-!
# Injectivity of the oracle on the honest keys from the absence of a path collision (`HonestInj`)

Every key of the honest attempt `i` (Merkle ancestors of the 21 queried leaves in the three trees,
and the active transcript queries) is a disclosed entry `(k, H k)` of `release L i s`, where `s` is
the sample chosen from the challenges of attempt `i`.  Hence a pair `k ≠ k'` of honest keys with
`H k = H k'` is a `LogCollision` of the released path log.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

theorem vertex_disclosed (i : Fin 8) (s : Sound.Sample) (L : Online.Log) (tr : Fin 3)
    (kk : Fin 21) (d : Fin 22) (hu : (Wire.indices L i kk) ∈ s.val) :
    Online.disclose i s (.inl ((i, tr),
      Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val - 1))) := by
  refine ⟨rfl, Wire.indices L i kk, hu, d, ?_⟩
  have hl := location_lt_N tr (Wire.indices L i kk)
  have hN : V2.Sound.N = 2097152 := rfl
  have hd : 2 ^ d.val ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : 1 ≤ (V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    omega
  have hX2 : (V2.Sound.N + Online.location tr (Wire.indices L i kk)) / 2 ^ d.val ≤
      V2.Sound.N + Online.location tr (Wire.indices L i kk) :=
    Nat.div_le_self _ _
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem honestKeys_disclosed
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (sd : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H sd) (honestL pay valid H sd) i)
    (hverd : Online.verdict e₀ (honestL pay valid H sd) i =
      .inr (some (challenges (replies (honestL pay valid H sd) i))))
    (s : Sound.Sample) (hs : chooseSet (challenges (replies (honestL pay valid H sd) i)).1.2 = some s)
    (k : Bytes) (hk : k ∈ honestKeys (honestL pay valid H sd) i) :
    ∃ ev, Online.disclose i s ev ∧ honestL pay valid H sd ev = some (k, H k) := by
  unfold honestKeys at hk
  rcases List.mem_append.mp hk with hk | hk
  · unfold honestMerkleKeys at hk
    rw [List.mem_dedup] at hk
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hk
    obtain ⟨tr, kk, d, rfl⟩ := hk
    obtain ⟨h1, h2, _⟩ := merkle_node_key_and_reply pay valid H sd i hlive hverd tr
      (Fin.ofNat (2 * V2.Sound.N - 1) ((V2.Sound.N + Online.location tr (Wire.indices (honestL pay valid H sd) i kk)) / 2 ^ d.val - 1))
    refine ⟨_, vertex_disclosed i s (honestL pay valid H sd) tr kk d ?_, ?_⟩
    · exact (Wire.covers _ i s hs _).mpr ⟨kk, rfl⟩
    · rw [h2]; exact h1
  · unfold honestTranscriptKeys activeSlots at hk
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hk
    obtain ⟨j, ha, rfl⟩ := hk
    obtain ⟨_, h2, _⟩ := active_slot_key_and_reply pay valid H sd i hlive hverd j ha
    exact ⟨Sum.inr (i, j), rfl, h2⟩

theorem honest_inj_of_release
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (sd : Digest) (i : Fin 8)
    (hlive : Online.live e₀ (honestW pay valid H sd) (honestL pay valid H sd) i)
    (hverd : Online.verdict e₀ (honestL pay valid H sd) i =
      .inr (some (challenges (replies (honestL pay valid H sd) i))))
    (hnc : ∀ s, chooseSet (challenges (replies (honestL pay valid H sd) i)).1.2 = some s →
      ¬ LogCollision (Online.release (honestL pay valid H sd) i s)) :
    Set.InjOn H {k | k ∈ honestKeys (honestL pay valid H sd) i} := by
  obtain ⟨_, s, hs⟩ := verdict_inr_some_parts _ _ hverd
  intro k hk k' hk' hkk
  by_contra hne
  obtain ⟨ev, hd, he⟩ := honestKeys_disclosed pay valid H sd i hlive hverd s hs k hk
  obtain ⟨ev', hd', he'⟩ := honestKeys_disclosed pay valid H sd i hlive hverd s hs k' hk'
  apply hnc s hs
  refine ⟨ev, ev', k, k', H k, ?_, ?_, hne⟩
  · simp only [Online.release, if_pos hd, he]
  · simp only [Online.release, if_pos hd', he', hkk]

end V2.Complete
