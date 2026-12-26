import Model12
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Sound Sound.RO.Exchange.Strict.Run Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

local instance : NeZero (2 * N - 1) := ⟨by decide⟩
attribute [local irreducible] Online.next time

section Publish
variable (i : Fin 8) (l : Log) (q : Sound.Sample)
  (hq : chooseSet (challenges (replies l i)).1.2 = some q)
local notation "L" => (release l i q)

include hq in
theorem publish_ancestor (t : Fin 3) (j : Fin 21) (n : ℕ) (hn : n ≤ 21) :
    let k := (N + location t (Wire.indices l i j)) / 2 ^ n
    Wire.heap L i t k = Wire.heap l i t k := by
  intro k
  let u := Wire.indices l i j
  have hu := (Wire.covers l i q hq u).mpr ⟨j, rfl⟩
  have sm := Wire.locate t u
  have pow : 2 ^ n ≤ N := Nat.pow_le_pow_right (by decide) hn
  have pos : 0 < k := Nat.div_pos (pow.trans (Nat.le_add_right _ _)) (by positivity)
  have hi : k ≤ N + location t u := Nat.div_le_self _ _
  have hit : disclose i q (.inl ((i, t), Fin.ofNat (2 * N - 1) (k - 1))) := by
    refine ⟨rfl, u, hu, ⟨n, by omega⟩, ?_⟩
    change k = (k - 1) % (2 * N - 1) + 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Wire.heap, Wire.keyAt, release, ite_eq_left hit]
  rfl

include hq in
theorem publish_top : root L i 0 = root l i 0 := by
  let u := Wire.indices l i 0
  have hu := (Wire.covers l i q hq u).mpr ⟨0, rfl⟩
  have hit : disclose i q (.inl ((i, 0), ⟨0, by decide⟩)) := by
    refine ⟨rfl, u, hu, ⟨21, by decide⟩, ?_⟩
    have sm := Wire.locate 0 u
    change (2097152 + location 0 u) / 2097152 = 1
    change location 0 u < 2097152 at sm
    omega
  rw [root, answer, release, ite_eq_left hit]
  rfl

include hq in
theorem publish_branch (t : Fin 3) (n : ℕ) (hn : n < 21) (j : ℕ)
    (hj : j ∈ (Strict.Run.active (fun k => location t (Wire.indices l i k)) n).image sibling) :
    Wire.layer L i t n j = Wire.layer l i t n j := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  have sib (a : ℕ) : sibling a / 2 = a / 2 := by unfold sibling; split <;> omega
  have divides : 2 ^ (n + 1) ∣ N := pow_dvd_pow 2 hn
  have key := publish_ancestor i l q hq t k (n + 1) hn
  dsimp only at key
  rw [Nat.add_div_of_dvd_right divides] at key
  simp only [Wire.layer, sib, Nat.div_div_eq_div_mul, ← pow_succ, key]

theorem publish_sameIndices : Wire.indices L i = Wire.indices l i := by
  funext j
  rw [Wire.indices, Wire.retained]
  rfl

include hq in
theorem publish_leaves (j : Fin 21) (t : Fin 3) : Wire.dataAt L i j t = Wire.dataAt l i j t := by
  have key := publish_ancestor i l q hq t j 0 (by decide)
  simp only [pow_zero, Nat.div_one] at key
  rw [Wire.dataAt, publish_sameIndices, key]
  rfl

include hq in
theorem publish_paths (t : Fin 3) : Wire.missing L i t = Wire.missing l i t := by
  unfold Wire.missing
  rw [publish_sameIndices]
  unfold siblings
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro n hn
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_sort] at hj
  rw [publish_branch i l q hq t n (List.mem_range.mp hn) j (Finset.mem_sdiff.mp hj).1]

theorem publish_frames (j k : ℕ) : Wire.frame L i j k = Wire.frame l i j k := by
  simp only [Wire.frame, Wire.keyAt, release, disclose, ite_true]

include hq in
theorem publish_encode : Wire.encode L i = Wire.encode l i := by
  have op : Wire.opening L i = Wire.opening l i := by
    funext j
    simp only [Wire.opening, publish_leaves i l q hq]
  have hints : Wire.hintsAt L i = Wire.hintsAt l i := by
    funext j
    simp only [Wire.hintsAt, publish_sameIndices]
  simp only [Wire.encode, Online.Wire.semantic, Wire.folding, Wire.certificate, Wire.pad, hints,
    publish_frames, publish_top i l q hq, publish_paths i l q hq, op]

include hq in
theorem publish_queryOrder :
    ∃ σ : Equiv.Perm (Fin 21), ∀ j, Wire.indices l i j = (IOP.order q (σ j)).val := by
  let f := fun j => (IOP.order q).symm
    ⟨Wire.indices l i j, (Wire.covers l i q hq _).mpr ⟨j, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro k
    obtain ⟨j, hj⟩ := (Wire.covers l i q hq _).mp (IOP.order q k).property
    exact ⟨j, (IOP.order q).symm_apply_eq.mpr (Subtype.ext hj)⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf), fun j => ?_⟩
  simp only [Equiv.ofBijective_apply, f, Equiv.apply_symm_apply]

include hq in
theorem publish_queryNodes (e : Fin orderF ≃ F) :
    let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining (challenges (replies l i)))
    ∃ σ : Equiv.Perm (Fin 21), ∀ j,
      (Exchange.line (Wire.indices L i j)).val < 2097152 ∧
      Trial.Domain.node (Wire.indices L i j) = p.node (σ j) := by
  intro p
  obtain ⟨σ, hσ⟩ := publish_queryOrder i l q hq
  refine ⟨σ, fun j => ⟨(Exchange.line _).isLt, ?_⟩⟩
  rw [publish_sameIndices, hσ]
  simp only [p, Trial.pointsOf, Trial.remaining, hq, Option.map_some, Option.getD_some]

end Publish

#print axioms publish_encode
#print axioms publish_queryOrder
#print axioms publish_queryNodes
end V2.Coupling.Fifteen.Arith
