import complete9.HonestLeavesNK9

/-!
# Honest Merkle Authentication (`NodesOrd`) and Exact Coin Agreement

Builds on `HonestRun` to prove:
1. `honestLeaves L i : Leaves Bytes` and `honestLayer L i tr : Layers` satisfy
   `NodesOrd v2Geometry (honestTrace H L i) r ord (Wire.encode L i) (honestLayer L i 0) (honestLayer L i 1) (honestLayer L i 2)`
   for every honest non-aborting attempt `i : Fin 8` under `Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`.
2. Exact coin agreement between `r.w` (`(Online.attempt bF D₀ pack₀ (honestTrace H L i) log success leaves).w`)
   and `replies L i` across all 15 `Test` stages (`copy`, `theta`, `equality`, `mu`, `eta`,
   `masked`, `ood`, `affineBatch`, `kappa`, `fold₀`, `fold₁`, `queries`, `residual`,
   `finalBatch`, `finalRounds`), plus exact `bodies` agreement for every absorbed row.
-/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Coupling.Fifteen.Arith V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "mEx" => Record.excluded
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace


/-! ### 1. Heap arithmetic and vertex indices -/

theorem hN : V2.Sound.N = 2097152 := rfl

theorem vertex_leaf_eq (loc : ℕ) (hu : loc < V2.Sound.N) :
    Forest.Derivation.Extended.vertex (.inl ⟨loc, hu⟩) =
      Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + loc - 1) := by
  apply Fin.ext
  change (V2.Sound.N - 1) + loc = (V2.Sound.N + loc - 1) % (2 * V2.Sound.N - 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem vertex_symm_leaf (loc : ℕ) (hu : loc < V2.Sound.N) :
    Forest.Derivation.Extended.vertex.symm (Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + loc - 1)) =
      .inl ⟨loc, hu⟩ := by
  rw [← vertex_leaf_eq loc hu, Equiv.symm_apply_apply]

theorem vertex_parent_eq (a : ℕ) (ha : a < V2.Sound.N - 1) :
    Forest.Derivation.Extended.vertex (.inr ⟨a, ha⟩) = Fin.ofNat (2 * V2.Sound.N - 1) (a + 1 - 1) := by
  apply Fin.ext
  change a = (a + 1 - 1) % (2 * V2.Sound.N - 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `N / 2^n = 2 * (N / 2^(n+1))` for `n < 21`, with the usual bounds. -/
theorem heap_levels (n : ℕ) (hn : n < 21) :
    V2.Sound.N / 2 ^ n = 2 * (V2.Sound.N / 2 ^ (n + 1)) ∧ 1 ≤ V2.Sound.N / 2 ^ (n + 1) ∧
      2 * (V2.Sound.N / 2 ^ (n + 1)) ≤ V2.Sound.N := by
  have h1 : V2.Sound.N / 2 ^ n = 2 ^ (21 - n) := by
    rw [hN]; change 2 ^ 21 / 2 ^ n = _; exact Nat.pow_div (by omega) (by decide)
  have h2 : V2.Sound.N / 2 ^ (n + 1) = 2 ^ (20 - n) := by
    rw [hN]; change 2 ^ 21 / 2 ^ (n + 1) = _
    rw [Nat.pow_div (by omega) (by decide)]; congr 1; omega
  have h3 : 2 ^ (21 - n) = 2 * 2 ^ (20 - n) := by
    rw [show 21 - n = (20 - n) + 1 by omega, pow_succ]; ring
  have h4 : 1 ≤ 2 ^ (20 - n) := Nat.one_le_two_pow
  have h5 : 2 ^ (21 - n) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [h1, h2]
  refine ⟨h3, h4, ?_⟩
  rw [← h3, hN]; exact h5

/-- Children of the parent at layer `n + 1`, position `idx`. -/
theorem heap_children (n idx : ℕ) (hn : n < 21) (hidx : idx < V2.Sound.N / 2 ^ (n + 1)) :
    ∃ hp : V2.Sound.N / 2 ^ (n + 1) + idx - 1 < V2.Sound.N - 1,
      Forest.left (⟨V2.Sound.N / 2 ^ (n + 1) + idx - 1, hp⟩ : Forest.Parent) =
        Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N / 2 ^ n + 2 * idx - 1) ∧
      Forest.right (⟨V2.Sound.N / 2 ^ (n + 1) + idx - 1, hp⟩ : Forest.Parent) =
        Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N / 2 ^ n + (2 * idx + 1) - 1) := by
  obtain ⟨h1, h2, h3⟩ := heap_levels n hn
  have hp : V2.Sound.N / 2 ^ (n + 1) + idx - 1 < V2.Sound.N - 1 := by omega
  refine ⟨hp, ?_, ?_⟩
  · apply Fin.ext
    change 2 * (V2.Sound.N / 2 ^ (n + 1) + idx - 1) + 1 = (V2.Sound.N / 2 ^ n + 2 * idx - 1) % (2 * V2.Sound.N - 1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply Fin.ext
    change 2 * (V2.Sound.N / 2 ^ (n + 1) + idx - 1) + 2 = (V2.Sound.N / 2 ^ n + (2 * idx + 1) - 1) % (2 * V2.Sound.N - 1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega


/-! ### Generic slicing lemmas -/

theorem seg (P X Q : Bytes) : ((P ++ X ++ Q).drop P.length).take X.length = X := by
  rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

theorem slice_in (pre o post : Bytes) (off len : ℕ) (h : off + len ≤ o.length) :
    slice (pre ++ o ++ post) (pre.length + off) len = (o.drop off).take len := by
  unfold slice
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' rfl,
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem opening_pieces (a b c : Bytes) (ha : a.length = 544) (hb : b.length = 192)
    (hc : c.length = 192) :
    let o := a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160 ++ c
    (o.drop 0).take 512 = a.take 512 ∧ (o.drop 512).take 160 = b.take 160 ∧
    (o.drop 672).take 32 = a.drop 512 ∧ (o.drop 704).take 32 = b.drop 160 ∧
    (o.drop 736).take 160 = c.take 160 ∧ (o.drop 896).take 32 = c.drop 160 := by
  intro o
  have l1 : (a.take 512).length = 512 := by simp [ha]
  have l2 : (b.take 160).length = 160 := by simp [hb]
  have l3 : (a.drop 512).length = 32 := by simp [ha]
  have l4 : (b.drop 160).length = 32 := by simp [hb]
  have e0 : o = (a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160) ++ c := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := seg [] (a.take 512) (b.take 160 ++ a.drop 512 ++ b.drop 160 ++ c)
    simp only [List.nil_append, List.length_nil, List.length_take] at this
    simpa [o, List.append_assoc, ha] using this
  · have := seg (a.take 512) (b.take 160) (a.drop 512 ++ b.drop 160 ++ c)
    rw [l1, l2] at this
    simpa [o, List.append_assoc] using this
  · have := seg (a.take 512 ++ b.take 160) (a.drop 512) (b.drop 160 ++ c)
    simp only [List.length_append, l1, l2, l3] at this
    simpa [o, List.append_assoc] using this
  · have := seg (a.take 512 ++ b.take 160 ++ a.drop 512) (b.drop 160) c
    simp only [List.length_append, l1, l2, l3, l4] at this
    simpa [o, List.append_assoc] using this
  · have ec : o = (a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160) ++ c.take 160 ++ c.drop 160 := by
      simp [o, List.append_assoc]
    have h := seg (a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160) (c.take 160) (c.drop 160)
    simp only [List.length_append, l1, l2, l3, l4, List.length_take, hc] at h
    rw [ec]; simpa using h
  · have ec : o = (a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160 ++ c.take 160) ++ c.drop 160 := by
      simp [o, List.append_assoc]
    have h := seg (a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160 ++ c.take 160) (c.drop 160) []
    simp only [List.length_append, l1, l2, l3, l4, List.length_take, List.length_drop, hc, List.append_nil] at h
    rw [ec]; simpa using h

theorem opening_len (L : Online.Log) (i : Fin 8)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192) (j : Fin 21) :
    (Wire.opening L i j).length = 928 := by
  unfold Wire.opening
  simp only [List.length_append, List.length_take, List.length_drop, ha j, hb j, hc j]; omega

theorem pre_openings_len (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912) :
    (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i).length
      = 12952 := by
  simp only [List.length_append, hsem, hfold, octets, List.length_ofFn]
  have : Wire.headerBytes.length = 16 := by decide
  rw [this]

theorem slot_op (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192) (k : Fin 21) :
    slice (Wire.encode L i) (12952 + 928 * k.val) 928 = Wire.opening L i k := by
  have hop := opening_len L i ha hb hc
  have hpre := pre_openings_len L i hsem hfold
  have hflat : (List.ofFn (Wire.opening L i)).flatten.length = 21 * 928 := Wire.lengthOf _ 928 hop
  have hcut := cut_ofFn (Wire.opening L i) 928 hop k
  unfold Wire.encode
  set P := Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i
    with hP
  set F := (List.ofFn (Wire.opening L i)).flatten with hF
  have hx : P ++ F ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++
      Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten =
      P ++ F ++ (Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++
      Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten) := by
    simp only [List.append_assoc]
  rw [hx]
  unfold slice
  rw [show 12952 + 928 * k.val = P.length + 928 * k.val by omega, List.append_assoc, ← List.drop_drop,
    List.drop_left' rfl, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), Nat.mul_comm 928 k.val]
  exact hcut

theorem openingsAt_eq (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192)
    (hleaf : ∀ (tr : Fin 3) (k : Fin 21), Wire.heap L i tr
        (V2.Sound.N + Online.location tr (Wire.indices L i k)) =
      [0x10, Forest.tag (i, tr)] ++ Wire.dataAt L i k tr) (k : Fin 21) :
    openingsAt (Wire.encode L i) k =
      (Wire.heap L i 0 (V2.Sound.N + Online.location 0 (Wire.indices L i k)),
       Wire.heap L i 1 (V2.Sound.N + Online.location 1 (Wire.indices L i k)),
       Wire.heap L i 2 (V2.Sound.N + Online.location 2 (Wire.indices L i k))) := by
  have hsub : ∀ off len, off + len ≤ 928 →
      slice (Wire.encode L i) (12952 + 928 * k.val + off) len =
        ((Wire.opening L i k).drop off).take len := fun off len hle => by
    rw [← slot_op L i hsem hfold ha hb hc k]
    unfold slice
    rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := opening_pieces (Wire.dataAt L i k 0) (Wire.dataAt L i k 1)
    (Wire.dataAt L i k 2) (ha k) (hb k) (hc k)
  have h0 := hsub 0 512 (by decide)
  have h1 := hsub 512 160 (by decide)
  have h2 := hsub 672 32 (by decide)
  have h3 := hsub 704 32 (by decide)
  have h4 := hsub 736 160 (by decide)
  have h5 := hsub 896 32 (by decide)
  unfold Wire.opening at h0 h1 h2 h3 h4 h5
  simp only [Nat.add_zero] at h0
  unfold openingsAt
  dsimp only
  rw [h0, h1, h2, h3, h4, h5]
  simp only [p0, p1, p2, p3, p4, p5]
  rw [hleaf 0 k, hleaf 1 k, hleaf 2 k]
  have t0 : Forest.tag (i, (0 : Fin 3)) = 0x71 := by simp [Forest.tag]
  have t1 : Forest.tag (i, (1 : Fin 3)) = 0xf1 := by simp [Forest.tag]
  have t2 : Forest.tag (i, (2 : Fin 3)) = 0x72 := by simp [Forest.tag]
  rw [t0, t1, t2]
  simp only [List.append_assoc, List.take_append_drop]

/-! ### Generic Merkle structure -/

theorem heap_parent (L : Online.Log) (i : Fin 8)
    (hpar : ∀ (tr : Fin 3) (a : Forest.Parent),
      Wire.keyAt L (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inr a))) =
        branch (answer L (.inl ((i, tr), Forest.left a))) (answer L (.inl ((i, tr), Forest.right a))))
    (tr : Fin 3) (n idx : ℕ) (hn : n < 21) (hidx : idx < V2.Sound.N / 2 ^ (n + 1)) :
    Wire.heap L i tr (V2.Sound.N / 2 ^ (n + 1) + idx) =
      branch (honestLayer L i tr n (2 * idx)) (honestLayer L i tr n (2 * idx + 1)) := by
  obtain ⟨hp, hl, hr⟩ := heap_children n idx hn hidx
  have hv := vertex_parent_eq (V2.Sound.N / 2 ^ (n + 1) + idx - 1) hp
  rw [Nat.add_sub_cancel] at hv
  unfold Wire.heap
  rw [← hv, hpar, hl, hr]
  rfl

theorem merge_gen (L : Online.Log) (i : Fin 8) (t : Exchange.Trace)
    (hpar : ∀ (tr : Fin 3) (a : Forest.Parent),
      Wire.keyAt L (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inr a))) =
        branch (answer L (.inl ((i, tr), Forest.left a))) (answer L (.inl ((i, tr), Forest.right a))))
    (hpath : ∀ (tr : Fin 3) (k : Fin 21) (d : Fin 22),
      (Wire.keyAt L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1)
          ((V2.Sound.N + Online.location tr (Wire.indices L i k)) / 2 ^ d.val - 1))),
       answer L (.inl ((i, tr), Fin.ofNat (2 * V2.Sound.N - 1)
          ((V2.Sound.N + Online.location tr (Wire.indices L i k)) / 2 ^ d.val - 1)))) ∈ t)
    (hleafshape : ∀ (tr : Fin 3) (k : Fin 21), leaf (Wire.keyAt L (.inl ((i, tr),
        Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + Online.location tr (Wire.indices L i k) - 1)))))
    (tr : Fin 3) (u : Locations) (data : Fin 21 → Bytes)
    (hu : ∀ j, ∃ k : Fin 21, Online.location tr (Wire.indices L i k) = u j)
    (hdata : ∀ j, data j = Wire.keyAt L (.inl ((i, tr),
        Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u j - 1)))) :
    Merge t u data (root L i tr) (honestLayer L i tr) := by
  have hlt : ∀ j, u j < V2.Sound.N := fun j => by
    obtain ⟨k, hk⟩ := hu j; rw [← hk]; exact location_lt_N tr _
  refine ⟨fun j => ?_, fun j => ?_, fun n hn idx hact => ?_, ?_⟩
  · have := hlt j
    have h2 : V2.Sound.N ≤ 2 ^ 21 := by decide
    exact lt_of_lt_of_le this h2
  · obtain ⟨k, hk⟩ := hu j
    have hl := hleafshape tr k
    have hm := hpath tr k ⟨0, by decide⟩
    rw [hk] at hl hm
    simp only [pow_zero, Nat.div_one] at hm
    rw [hdata j]
    exact ⟨hl, by unfold honestLayer; simpa using hm⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hact
    obtain ⟨k, hk⟩ := hu j
    have hm := hpath tr k ⟨n + 1, by omega⟩
    rw [hk] at hm
    have hdvd : 2 ^ (n + 1) ∣ V2.Sound.N := by
      change 2 ^ (n + 1) ∣ 2 ^ 21; exact Nat.pow_dvd_pow 2 (by omega)
    have hdiv : (V2.Sound.N + u j) / 2 ^ (n + 1) =
        V2.Sound.N / 2 ^ (n + 1) + u j / 2 ^ (n + 1) := Nat.add_div_of_dvd_right hdvd
    have hidx : u j / 2 ^ (n + 1) < V2.Sound.N / 2 ^ (n + 1) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact hlt j)
    have hb := heap_parent L i hpar tr n (u j / 2 ^ (n + 1)) (by omega) hidx
    rw [hdiv] at hm
    have hm2 : (Wire.heap L i tr (V2.Sound.N / 2 ^ (n + 1) + u j / 2 ^ (n + 1)),
        honestLayer L i tr (n + 1) (u j / 2 ^ (n + 1))) ∈ t := by
      unfold Wire.heap honestLayer; exact hm
    rw [hb] at hm2
    exact hm2
  · unfold honestLayer root
    have h21 : V2.Sound.N / 2 ^ 21 + 0 - 1 = 0 := by decide
    rw [h21]; rfl

theorem layer_eq (L : Online.Log) (i : Fin 8)
    (hpar : ∀ (tr : Fin 3) (a : Forest.Parent),
      Wire.keyAt L (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inr a))) =
        branch (answer L (.inl ((i, tr), Forest.left a))) (answer L (.inl ((i, tr), Forest.right a))))
    (tr : Fin 3) (n j : ℕ) (hn : n < 21) (hj : j / 2 < V2.Sound.N / 2 ^ (n + 1)) :
    Wire.layer L i tr n j = honestLayer L i tr n j := by
  unfold Wire.layer
  dsimp only
  rw [heap_parent L i hpar tr n (j / 2) hn hj]
  unfold branch
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · have hj2 : j = 2 * (j / 2) := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    conv_rhs => rw [hj2]
    exact Forest.recover [82, 2] (octets _) _
  · have hj2 : j = 2 * (j / 2) + 1 := by omega
    rw [h1, Nat.mul_one]
    conv_rhs => rw [hj2]
    have h34 : ([82, 2] ++ octets (honestLayer L i tr n (2 * (j / 2)))).length = 2 + 32 := by
      simp [octets]
    have hr := Forest.recover ([82, 2] ++ octets (honestLayer L i tr n (2 * (j / 2)))) []
      (honestLayer L i tr n (2 * (j / 2) + 1))
    rw [List.append_nil, h34] at hr
    exact hr

theorem sib_gen (L : Online.Log) (i : Fin 8)
    (hpar : ∀ (tr : Fin 3) (a : Forest.Parent),
      Wire.keyAt L (.inl ((i, tr), Forest.Derivation.Extended.vertex (.inr a))) =
        branch (answer L (.inl ((i, tr), Forest.left a))) (answer L (.inl ((i, tr), Forest.right a))))
    (tr : Fin 3) :
    siblings (fun j : Fin 21 => Online.location tr (Wire.indices L i j)) (honestLayer L i tr) =
      Wire.missing L i tr := by
  unfold Wire.missing siblings
  apply List.flatMap_congr
  intro n hn
  have hn21 : n < 21 := List.mem_range.mp hn
  apply List.flatMap_congr
  intro idx hidx
  have hmem := (Finset.mem_sort (· ≤ ·)).mp hidx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hmem).1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
  have hu := location_lt_N tr (Wire.indices L i k)
  have hdvd : 2 ^ (n + 1) ∣ V2.Sound.N := by
    change 2 ^ (n + 1) ∣ 2 ^ 21; exact Nat.pow_dvd_pow 2 (by omega)
  have hsib : sibling (Online.location tr (Wire.indices L i k) / 2 ^ n) / 2 =
      Online.location tr (Wire.indices L i k) / 2 ^ (n + 1) := by
    have hs : ∀ x : ℕ, sibling x / 2 = x / 2 := fun x => by
      unfold sibling; split_ifs <;> omega
    rw [hs, pow_succ, ← Nat.div_div_eq_div_mul]
  have hlt : sibling (Online.location tr (Wire.indices L i k) / 2 ^ n) / 2 <
      V2.Sound.N / 2 ^ (n + 1) := by
    rw [hsib]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact hu)
  rw [layer_eq L i hpar tr n _ hn21 hlt]

/-! ### Generic slot and hint areas -/

theorem encode_split (L : Online.Log) (i : Fin 8) :
    Wire.encode L i = (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten) ++ Wire.pad L i 0 347 ++
      (Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++ Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten) := by
  unfold Wire.encode; simp only [List.append_assoc]

theorem pre_slots_len (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192) :
    (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten).length = 32440 := by
  have hop := opening_len L i ha hb hc
  have hpre := pre_openings_len L i hsem hfold
  rw [List.length_append, hpre, Wire.lengthOf _ 928 hop]

theorem area_gen (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912)
    (hcert : (Wire.certificate L i).length = 480)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192)
    (hm0 : (Wire.missing L i 0).length ≤ 32 * 347)
    (hm1 : (Wire.missing L i 1).length ≤ 32 * 347)
    (hm2 : (Wire.missing L i 2).length ≤ 32 * 307) :
    area (Wire.encode L i) 32440 347 (Wire.missing L i 0) ∧
    area (Wire.encode L i) 43544 347 (Wire.missing L i 1) ∧
    area (Wire.encode L i) 54648 307 (Wire.missing L i 2) := by
  have hP := pre_slots_len L i hsem hfold ha hb hc
  have hp0 := Wire.padding L i 0 347 hm0
  have hp1 := Wire.padding L i 1 347 hm1
  have hp2 := Wire.padding L i 2 307 hm2
  refine ⟨⟨hm0, ?_⟩, ⟨hm1, ?_⟩, ⟨hm2, ?_⟩⟩
  · rw [encode_split]
    unfold slice
    have := seg (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten) (Wire.pad L i 0 347)
      (Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++ Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten)
    rw [hP, hp0] at this
    rw [this]; rfl
  · have e : Wire.encode L i = (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
        Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347) ++
        Wire.pad L i 1 347 ++ (Wire.pad L i 2 307 ++ Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten) := by
      unfold Wire.encode; simp only [List.append_assoc]
    rw [e]; unfold slice
    have := seg (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347)
      (Wire.pad L i 1 347) (Wire.pad L i 2 307 ++ Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten)
    rw [List.length_append, hP, hp0, hp1] at this
    rw [this]; rfl
  · have e : Wire.encode L i = (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
        Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++
        Wire.pad L i 1 347) ++ Wire.pad L i 2 307 ++ (Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten) := by
      unfold Wire.encode; simp only [List.append_assoc]
    rw [e]; unfold slice
    have := seg (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++
      Wire.pad L i 1 347) (Wire.pad L i 2 307) (Wire.certificate L i ++
        (List.ofFn (Wire.hintsAt L i)).flatten)
    rw [List.length_append, List.length_append, hP, hp0, hp1, hp2] at this
    rw [this]; rfl

theorem hint_word (L : Online.Log) (i : Fin 8)
    (hsem : (Wire.semantic L i).length = 7992) (hfold : (Wire.folding L i).length = 4912)
    (hcert : (Wire.certificate L i).length = 480)
    (ha : ∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544)
    (hb : ∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192)
    (hc : ∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192)
    (hm0 : (Wire.missing L i 0).length ≤ 32 * 347)
    (hm1 : (Wire.missing L i 1).length ≤ 32 * 347)
    (hm2 : (Wire.missing L i 2).length ≤ 32 * 307) (k : Fin 21) (f : Fin 5) :
    Run.hint (Wire.encode L i) k f = ((divisor (Wire.indices L i k) f)⁻¹).val := by
  have hP := pre_slots_len L i hsem hfold ha hb hc
  have hp0 := Wire.padding L i 0 347 hm0
  have hp1 := Wire.padding L i 1 347 hm1
  have hp2 := Wire.padding L i 2 307 hm2
  have hpre : (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++
      Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++ Wire.certificate L i).length = 64952 := by
    simp only [List.length_append, hP, hp0, hp1, hp2, hcert]
  have hhints_sl : (Wire.encode L i).drop 64952 = (List.ofFn (Wire.hintsAt L i)).flatten := by
    unfold Wire.encode
    rw [show (64952 : ℕ) = (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++
      Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++
      Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++ Wire.certificate L i).length from hpre.symm]
    exact List.drop_left' rfl
  have hhl : ∀ j : Fin 21, (Wire.hintsAt L i j).length = 20 := fun j => by
    unfold Wire.hintsAt
    exact (Wire.lengthOf _ 4 (fun _ => rfl)).trans (by decide)
  unfold Run.hint
  have hdrop : ((Wire.encode L i).drop (64952 + 20 * k.val)).take 20 = Wire.hintsAt L i k := by
    rw [← List.drop_drop, hhints_sl, Nat.mul_comm 20 k.val]
    exact cut_ofFn (Wire.hintsAt L i) 20 hhl k
  have hwd : Payload.word (Wire.encode L i) (64952 + 20 * k.val + 4 * f.val) =
      Payload.word (Wire.hintsAt L i k) (4 * f.val) := by
    unfold Payload.word
    have hg : ∀ d < 4, (Wire.encode L i)[64952 + 20 * k.val + 4 * f.val + d]? =
        (Wire.hintsAt L i k)[4 * f.val + d]? := fun d hd => by
      rw [← hdrop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega
    rw [show 64952 + 20 * k.val + 4 * f.val = 64952 + 20 * k.val + 4 * f.val + 0 by omega,
      hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
    simp
  rw [hwd]
  have hcut4 : ((Wire.hintsAt L i k).drop (4 * f.val)).take 4 =
      le32 ((divisor (Wire.indices L i k) f)⁻¹).val := by
    rw [Nat.mul_comm 4 f.val]
    exact cut_ofFn (fun m : Fin 5 => le32 ((divisor (Wire.indices L i k) m)⁻¹).val) 4
      (fun _ => rfl) f
  unfold Payload.word
  have hg4 : ∀ d < 4, (Wire.hintsAt L i k)[4 * f.val + d]? =
      (le32 ((divisor (Wire.indices L i k) f)⁻¹).val)[d]? := fun d hd => by
    rw [← hcut4, List.getElem?_take_of_lt hd, List.getElem?_drop]
  rw [show 4 * f.val = 4 * f.val + 0 by omega, hg4 0 (by decide), hg4 1 (by decide),
    hg4 2 (by decide), hg4 3 (by decide)]
  have hlt : ((divisor (Wire.indices L i k) f)⁻¹).val < V2.Sound.p := ZMod.val_lt _
  have hp : V2.Sound.p = 2147483647 := rfl
  unfold le32
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, V2.Refine.nat8]
  omega

end V2.Complete9.HonestNK
