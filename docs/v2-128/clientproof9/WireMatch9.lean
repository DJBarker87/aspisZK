import AttemptComposeRefine
import Decision15
import Bound15

noncomputable section
namespace V2.ClientProof.WireMatch9
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fifteen
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local instance : NeZero (2 * N - 1) := ⟨by unfold N; decide⟩
attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest c1Col32 c2Col10 foldedCol10

private def leafSaltKey (salt_seed : Block) (u : ℕ) : Bytes :=
  octets (value salt_seed) ++ le32 u

/-! ## Opening, Merkle Multiproof, Hint, Certificate, and `discrepancy` Bridges

Proves unconditionally (zero external axioms):
1. `wire_encode_release_eq`: for any log `l`, attempt `i`, and sample `q` with
   `chooseSet (challenges (replies l i)).1.2 = some q`, `Wire.encode (release l i q) i = Wire.encode l i`.
2. `siblings_congr`: extensionality of `Strict.Run.siblings` over active sibling positions.
3. `openingBytes_eq_wire_opening`: exact 928-byte opening agreement between `WireAssemblyPart1.openingBytes`
   and `Wire.opening l i j`.
4. `pad_eq_wire_pad`: exact padded Merkle multiproof agreement (`347`, `347`, `307` nodes) between
   `AttemptWireOk`'s `fullMerkleLayer` siblings and `Wire.pad l i t cap`.
5. `hints_eq_wire_hintsAt`: exact 420-byte geometry-hint agreement when `is = Wire.indices l i`.
6. `attemptWireOk_eq_wire_encode`: assembles `AttemptWireOk` directly into
   `ProverRefine2.bytes proof.val = Wire.encode (release l i q) i`.
7. `fields_of_attempt_ok`: turns any successful `trial H p tr s lo hi i = .ok (.Ok (proof, ranks))`
   matching `Wire.encode (release L i q) i` (after passing `checkpoint`, `joint`, and `columns`)
   into `Decision15.fields H p g (Wire.encode (release L i q) i)`.
8. `discrepancy_eq_zero_of_aligned`: if every sampled run satisfies `aligned`, then `discrepancy = 0`. -/

/-- `siblings` depends only on `a n k` at sibling positions `k ∈ (active u n).image sibling \ active u n`
for `n < 21`. -/
theorem siblings_congr {u1 u2 : Locations} {a1 a2 : Layers}
    (hu : u1 = u2)
    (ha : ∀ n < 21, ∀ k ∈ (active u1 n).image sibling \ active u1 n, a1 n k = a2 n k) :
    siblings u1 a1 = siblings u2 a2 := by
  subst hu
  unfold siblings
  apply List.flatMap_congr
  intro n hn
  have hn' : n < 21 := List.mem_range.mp hn
  apply List.flatMap_congr
  intro k hk
  have hk' : k ∈ (active u1 n).image sibling \ active u1 n := (Finset.mem_sort _).mp hk
  rw [ha n hn' k hk']

private theorem location_lt_N (t : Fin 3) (u : Line₁) : location t u < N := by
  unfold location
  split_ifs
  · have h := u.1.isLt
    change u.1.val < 2^19 at h
    unfold N; omega
  · have h := (Exchange.line u).isLt
    unfold N; exact h

private theorem sibling_div_two (m : ℕ) : sibling m / 2 = m / 2 := by
  unfold sibling
  split_ifs with h <;> omega

private theorem pow_dvd_N {n : ℕ} (hn : n ≤ 21) : 2 ^ n ∣ N := by
  unfold N
  exact Nat.pow_dvd_pow 2 hn

private theorem release_inr (l : Log) (i : Fin 8) (q : Sound.Sample) (k : Fin 245) :
    release l i q (.inr (i, k)) = l (.inr (i, k)) := by
  simp [release, disclose]

private theorem replies_release (l : Log) (i : Fin 8) (q : Sound.Sample) :
    replies (release l i q) i = replies l i := by
  funext k
  simp [replies, answer, release_inr]

private theorem keyAt_inr_release (l : Log) (i : Fin 8) (q : Sound.Sample) (k : Fin 245) :
    Wire.keyAt (release l i q) (.inr (i, k)) = Wire.keyAt l (.inr (i, k)) := by
  simp [Wire.keyAt, release_inr]

private theorem indices_release (l : Log) (i : Fin 8) (q : Sound.Sample) :
    Wire.indices (release l i q) i = Wire.indices l i := by
  funext j
  simp [Wire.indices, replies_release]

private theorem root_release (l : Log) (i : Fin 8) (q : Sound.Sample)
    (hq : chooseSet (challenges (replies l i)).1.2 = some q) :
    root (release l i q) i 0 = root l i 0 := by
  have hmem : Wire.indices l i 0 ∈ q.val := (Wire.covers l i q hq _).mpr ⟨0, rfl⟩
  have hlt : location 0 (Wire.indices l i 0) < N := location_lt_N 0 _
  have hdiv : (N + location 0 (Wire.indices l i 0)) / 2 ^ 21 = 1 := by
    change (2 ^ 21 + location 0 (Wire.indices l i 0)) / 2 ^ 21 = 1
    change location 0 (Wire.indices l i 0) < 2 ^ 21 at hlt
    omega
  have hdisc : disclose i q (.inl ((i, 0), (0 : Fin (2 * N - 1)))) :=
    ⟨rfl, Wire.indices l i 0, hmem, ⟨21, by decide⟩, hdiv⟩
  simp [root, answer, release, hdisc]

private theorem heap_release_of_disclose (l : Log) (i : Fin 8) (q : Sound.Sample)
    (t : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N - 1)
    (u : Line₁) (hu : u ∈ q.val) (d : Fin 22)
    (heq : (N + location t u) / 2 ^ d.val = k) :
    Wire.heap (release l i q) i t k = Wire.heap l i t k := by
  have hmod : (k - 1) % (2 * N - 1) = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hdisc : disclose i q (.inl ((i, t), Fin.ofNat (2 * N - 1) (k - 1))) := by
    refine ⟨rfl, u, hu, d, ?_⟩
    change (N + location t u) / 2 ^ d.val = (k - 1) % (2 * N - 1) + 1
    rw [hmod]
    omega
  simp only [Wire.heap, Wire.keyAt, release]
  rw [ite_eq_left hdisc]

/-- Disclosing only the opened paths (`release l i q`) preserves `Wire.encode` verbatim
whenever `chooseSet (challenges (replies l i)).1.2 = some q`. -/
theorem wire_encode_release_eq (l : Log) (i : Fin 8) (q : Sound.Sample)
    (hq : chooseSet (challenges (replies l i)).1.2 = some q) :
    Wire.encode (release l i q) i = Wire.encode l i := by
  have hsem : Campaign.Seeded.Online.Wire.semantic (release l i q) i = Campaign.Seeded.Online.Wire.semantic l i := by
    unfold Campaign.Seeded.Online.Wire.semantic Wire.frame
    apply List.flatMap_congr; intro r _; rw [keyAt_inr_release]
  have hfold : Wire.folding (release l i q) i = Wire.folding l i := by
    unfold Wire.folding Wire.frame
    apply List.flatMap_congr; intro j _; rw [keyAt_inr_release]
  have hcert : Wire.certificate (release l i q) i = Wire.certificate l i := by
    unfold Wire.certificate Wire.frame
    apply List.flatMap_congr; intro r _; rw [keyAt_inr_release]
  have hhints : Wire.hintsAt (release l i q) i = Wire.hintsAt l i := by
    funext j; simp [Wire.hintsAt, indices_release]
  have hdata (j : Fin 21) (t : Fin 3) :
      Wire.dataAt (release l i q) i j t = Wire.dataAt l i j t := by
    unfold Wire.dataAt
    rw [indices_release]
    have hmem : Wire.indices l i j ∈ q.val := (Wire.covers l i q hq _).mpr ⟨j, rfl⟩
    have hlt := location_lt_N t (Wire.indices l i j)
    have h1 : 1 ≤ N + location t (Wire.indices l i j) := by unfold N; omega
    have h2 : N + location t (Wire.indices l i j) ≤ 2 * N - 1 := by omega
    rw [heap_release_of_disclose l i q t _ h1 h2 (Wire.indices l i j) hmem ⟨0, by decide⟩ (by simp)]
  have hopen : Wire.opening (release l i q) i = Wire.opening l i := by
    funext j; simp [Wire.opening, hdata]
  have hmiss (t : Fin 3) : Wire.missing (release l i q) i t = Wire.missing l i t := by
    unfold Wire.missing
    rw [indices_release]
    apply siblings_congr rfl
    intro n hn k hk
    have hk_img : k ∈ (active (fun j => location t (Wire.indices l i j)) n).image sibling :=
      (Finset.mem_sdiff.mp hk).1
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk_img
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    unfold Wire.layer
    dsimp only
    rw [sibling_div_two]
    have hmem : Wire.indices l i j ∈ q.val := (Wire.covers l i q hq _).mpr ⟨j, rfl⟩
    have hlt := location_lt_N t (Wire.indices l i j)
    have hpow : 2 ^ (n + 1) ∣ N := pow_dvd_N (by omega)
    have hpos : 0 < 2 ^ (n + 1) := by positivity
    have hdiv_eq : N / 2 ^ (n + 1) + location t (Wire.indices l i j) / 2 ^ n / 2 =
        (N + location t (Wire.indices l i j)) / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      obtain ⟨c, hc⟩ := hpow
      rw [hc, Nat.mul_div_cancel_left _ hpos, Nat.mul_add_div hpos]
    have h1 : 1 ≤ N / 2 ^ (n + 1) + location t (Wire.indices l i j) / 2 ^ n / 2 := by
      rw [hdiv_eq]
      have hge : 2 ^ (n + 1) ≤ N := Nat.le_of_dvd (by unfold N; decide) hpow
      exact Nat.div_pos (by omega) hpos
    have h2 : N / 2 ^ (n + 1) + location t (Wire.indices l i j) / 2 ^ n / 2 ≤ 2 * N - 1 := by
      rw [hdiv_eq]
      have : (N + location t (Wire.indices l i j)) / 2 ^ (n + 1) ≤ N + location t (Wire.indices l i j) :=
        Nat.div_le_self _ _
      omega
    rw [heap_release_of_disclose l i q t _ h1 h2 (Wire.indices l i j) hmem ⟨n + 1, by omega⟩ hdiv_eq.symm]
  have hpad (t : Fin 3) (cap : ℕ) : Wire.pad (release l i q) i t cap = Wire.pad l i t cap := by
    simp [Wire.pad, hmiss]
  unfold Wire.encode
  rw [root_release l i q hq, hsem, hfold, hopen, hpad 0 347, hpad 1 347, hpad 2 307, hcert, hhints]

/-- Exact 928-byte opening agreement between `WireAssemblyPart1.openingBytes` and `Wire.opening`. -/
theorem openingBytes_eq_wire_opening
    (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G)
    (c1_salt c2_salt fold_salt : Block)
    (l : Log) (i : Fin 8) (j : Fin 21)
    (is : Fin 21 → Line₁) (his : is j = Wire.indices l i j)
    (hc1_len : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt).length = 512)
    (hc2_len : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt).length = 160)
    (hd0 : Wire.dataAt l i j 0 =
      c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
        octets (value (O (leafSaltKey c1_salt (Exchange.line (is j)).val))))
    (hd1 : Wire.dataAt l i j 1 =
      c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
        octets (value (O (leafSaltKey c2_salt (Exchange.line (is j)).val))))
    (hd2 : Wire.dataAt l i j 2 =
      (List.ofFn (fun s : Fin 4 =>
        let evalG : G := ∑ k : Fin 256, q1f k *
          algebraMap F G (algebraMap M F (V2.ZK3.Concrete.line (2 * (V2.ZK3.Honest.Trial.Domain.factored (4 * ((Exchange.line (is j)).val / 4) + s.val)).1 ^ 2 - 1) k.val 8))
        let lo : F := (decicBasis evalG).1
        let hi : F := (decicBasis evalG).2
        (List.ofFn (fun r : Fin 5 => le32 (Payload.quinticBasis lo r).val)).flatten ++
        (List.ofFn (fun r : Fin 5 => le32 (Payload.quinticBasis hi r).val)).flatten)).flatten ++
        octets (value (O (leafSaltKey fold_salt ((Exchange.line (is j)).val / 4))))) :
    openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f c1_salt c2_salt fold_salt
      (Exchange.line (is j)).val (Exchange.line (is j)).isLt =
    Wire.opening l i j := by
  have _ := his
  unfold openingBytes Wire.opening
  rw [hd0, hd1, hd2]
  have htake0 : List.take 512 (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
      octets (value (O (leafSaltKey c1_salt (Exchange.line (is j)).val)))) =
      c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt := by
    rw [List.take_append_of_le_length hc1_len.ge, List.take_of_length_le hc1_len.le]
  have hdrop0 : List.drop 512 (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
      octets (value (O (leafSaltKey c1_salt (Exchange.line (is j)).val)))) =
      octets (value (O (leafSaltKey c1_salt (Exchange.line (is j)).val))) := by
    rw [List.drop_append_of_le_length hc1_len.le, List.drop_of_length_le hc1_len.ge, List.nil_append]
  have htake1 : List.take 160 (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
      octets (value (O (leafSaltKey c2_salt (Exchange.line (is j)).val)))) =
      c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt := by
    rw [List.take_append_of_le_length hc2_len.ge, List.take_of_length_le hc2_len.le]
  have hdrop1 : List.drop 160 (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (is j)).val (Exchange.line (is j)).isLt ++
      octets (value (O (leafSaltKey c2_salt (Exchange.line (is j)).val)))) =
      octets (value (O (leafSaltKey c2_salt (Exchange.line (is j)).val))) := by
    rw [List.drop_append_of_le_length hc2_len.le, List.drop_of_length_le hc2_len.ge, List.nil_append]
  dsimp only
  rw [htake0, hdrop0, htake1, hdrop1]
  simp only [leafSaltKey, List.append_assoc]
  rfl

/-- Exact padded Merkle multiproof agreement between `AttemptWireOk`'s `fullMerkleLayer` siblings
and `Wire.pad l i t cap`. -/
theorem pad_eq_wire_pad
    (O : Bytes → Block) (leafFn : ℕ → Block)
    (l : Log) (i : Fin 8) (t : Fin 3) (cap : ℕ)
    (u : Locations) (hu : u = fun j => location t (Wire.indices l i j))
    (hlayer : ∀ n < 21, ∀ k ∈ (active u n).image sibling \ active u n,
      value (fullMerkleLayer O leafFn n k) = Wire.layer l i t n k) :
    let sib := siblings u (fun n k => value (fullMerkleLayer O leafFn n k))
    sib ++ List.replicate (32 * cap - sib.length) 0 = Wire.pad l i t cap := by
  dsimp only
  have hsib : siblings u (fun n k => value (fullMerkleLayer O leafFn n k)) = Wire.missing l i t :=
    siblings_congr hu hlayer
  unfold Wire.pad
  rw [hsib]

/-- Exact 420-byte geometry-hint agreement when `is = Wire.indices l i`. -/
theorem hints_eq_wire_hintsAt (l : Log) (i : Fin 8) (is : Fin 21 → Line₁)
    (his : is = Wire.indices l i) :
    (List.ofFn (fun j : Fin 21 =>
      (List.ofFn (fun k : Fin 5 => le32 ((divisor (is j) k)⁻¹).val)).flatten)).flatten =
    (List.ofFn (Wire.hintsAt l i)).flatten := by
  subst his; rfl

/-- Full wire-byte assembly: if `AttemptWireOk` holds and each proof section (semantic record,
folding record, opened leaf payloads/salts, Merkle sibling layers, certificate bytes, and
query indices) matches the model log `l`, then `ProverRefine2.bytes proof.val = Wire.encode (release l i q) i`. -/
theorem attemptWireOk_eq_wire_encode
    (O : Bytes → Block) (c1_salt c2_salt fold_salt : Block)
    (proof : Vec U8)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (sem_bytes : Vec U8)
    (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
    (folded_root : Block)
    (q1 : Vec aspis_core.field.decic.Decic) (hq1_l : q1.val.length = 256)
    (is : Fin 21 → Line₁)
    (hw : AttemptWireOk O c1_salt c2_salt fold_salt proof base_coeffs d_coeffs h1_coeffs h2_coeffs
      sem_bytes ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is)
    (l : Log) (i : Fin 8) (q : Sound.Sample)
    (hq : chooseSet (challenges (replies l i)).1.2 = some q)
    (his : is = Wire.indices l i)
    (hsem : ProverRefine2.bytes sem_bytes.val = octets (root l i 0) ++ Campaign.Seeded.Online.Wire.semantic l i)
    (hfold : ood_bytes ++ inactive_b ++ c0_bytes ++ octets (value folded_root) ++ c1_bytes ++ final_bytes =
      Wire.folding l i)
    (hopen : ∀ j : Fin 21,
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
        (fun k => absG (q1.val[k.val]'(by rw [hq1_l]; exact k.isLt)))
        c1_salt c2_salt fold_salt (Exchange.line (is j)).val (Exchange.line (is j)).isLt =
      Wire.opening l i j)
    (hpad0 :
      let u_c : Locations := fun j => (Exchange.line (is j)).val
      ∀ n < 21, ∀ k ∈ (active u_c n).image sibling \ active u_c n,
        value (fullMerkleLayer O (c1LeafDigest O c1_salt (c1Col32 base_coeffs d_coeffs)) n k) =
          Wire.layer l i 0 n k)
    (hpad1 :
      let u_c : Locations := fun j => (Exchange.line (is j)).val
      ∀ n < 21, ∀ k ∈ (active u_c n).image sibling \ active u_c n,
        value (fullMerkleLayer O (c2LeafDigest O c2_salt (c2Col10 h1_coeffs h2_coeffs)) n k) =
          Wire.layer l i 1 n k)
    (hpad2 :
      let u_f : Locations := fun j => (is j).1.val
      ∀ n < 21, ∀ k ∈ (active u_f n).image sibling \ active u_f n,
        value (fullMerkleLayer O (foldedLeafDigest O fold_salt
          (foldedCol10 (Vec.deref q1) (by simpa [Vec.deref] using hq1_l))) n k) =
          Wire.layer l i 2 n k)
    (hcert : cert_b = Wire.certificate l i) :
    ProverRefine2.bytes proof.val = Wire.encode (release l i q) i := by
  rw [wire_encode_release_eq l i q hq]
  have hbytes := hw.2.2.2.2.2.2.2.2
  dsimp only at hbytes
  have hop_fn : (List.ofFn (fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
        (fun k => absG (q1.val[k.val]'(by rw [hq1_l]; exact k.isLt)))
        c1_salt c2_salt fold_salt (Exchange.line (is j)).val (Exchange.line (is j)).isLt)).flatten =
      (List.ofFn (Wire.opening l i)).flatten :=
    congrArg List.flatten (congrArg List.ofFn (funext hopen))
  have hu0 : (fun j : Fin 21 => (Exchange.line (is j)).val) =
      fun j => location 0 (Wire.indices l i j) := by
    funext j; simp [location, his]
  have hu1 : (fun j : Fin 21 => (Exchange.line (is j)).val) =
      fun j => location 1 (Wire.indices l i j) := by
    funext j; simp [location, his]
  have hu2 : (fun j : Fin 21 => (is j).1.val) =
      fun j => location 2 (Wire.indices l i j) := by
    funext j; simp [location, his]
  have hp0 := pad_eq_wire_pad O (c1LeafDigest O c1_salt (c1Col32 base_coeffs d_coeffs))
    l i 0 347 (fun j => (Exchange.line (is j)).val) hu0 hpad0
  have hp1 := pad_eq_wire_pad O (c2LeafDigest O c2_salt (c2Col10 h1_coeffs h2_coeffs))
    l i 1 347 (fun j => (Exchange.line (is j)).val) hu1 hpad1
  have hp2 := pad_eq_wire_pad O (foldedLeafDigest O fold_salt
      (foldedCol10 (Vec.deref q1) (by simpa [Vec.deref] using hq1_l)))
    l i 2 307 (fun j => (is j).1.val) hu2 hpad2
  rw [hbytes, hsem, hfold, hcert, hop_fn, hp0, hp1, hp2, hints_eq_wire_hintsAt l i is his]
  unfold Wire.encode
  simp only [List.append_assoc]

/-- Convert a successful `trial H p tr s lo hi i` emitting `w` (together with passing `checkpoint`,
`joint`, and `columns`) directly into `Decision15.fields H p g w`. -/
theorem fields_of_trial_ok
    (H : MultiRho3.Hash)
    (p : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
    (g : Gate15) (v : Array Usize 27#usize × Usize)
    (hchk : checkpoint H p tr s lo hi i = .ok (.Ok g))
    (hj : joint g = .ok true)
    (hc : columns g = .ok (.Ok v))
    (proof : Vec U8) (ranks : Array Usize 4#usize) (w : Bytes)
    (htrial : trial H p tr s lo hi i = .ok (.Ok (proof, ranks)))
    (hbytes : ProverRefine2.bytes proof.val = w) :
    fields H p g w := by
  have hcons : constructed H p tr s lo hi i ranks w :=
    (emission H p tr s lo hi i ranks w).mp ⟨proof, htrial, hbytes⟩
  obtain ⟨b, x, y, z, pb, c, h, hnodes, hblen, hfit, hmat, hclen, hhlen, hw⟩ := hcons
  have hnext_eq : nodes H p tr s lo hi i = g.next () :=
    ((rankStep H p tr s lo hi i hchk).2 hj).2 v hc
  rw [hnext_eq] at hnodes
  exact ⟨b, x, y, z, ranks, pb, c, h, hnodes, hblen, hfit, hmat, hclen, hhlen, hw⟩

/-- Whenever every sampled run satisfies `aligned`, `V2.Coupling.Fifteen.discrepancy = 0`. -/
theorem discrepancy_eq_zero_of_aligned
    {K I V : Type} {r : ℕ} (e : Fin RO.orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V Twelve.nMax r) (extra : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (haligned : ∀ x z,
      Fourteen.Adaptive.sampled e MultiRho3.traceOrder
        (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
        (requests (pay x) (Twelve.payment e D pay valid x)) (client x) z.2 →
      aligned e lo hi
        (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
        (requests (pay x) (Twelve.payment e D pay valid x)) (rust x) (client x) z.2) :
    Fifteen.discrepancy e keys D pay valid client extra rust lo hi = 0 := by
  unfold Fifteen.discrepancy Honest.chance ZK3.avg
  have hzero : ∀ x, (∑ z,
      if Fourteen.Adaptive.sampled e MultiRho3.traceOrder
          (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
          (requests (pay x) (Twelve.payment e D pay valid x)) (client x) z.2 ∧
        ¬ aligned e lo hi
          (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
          (requests (pay x) (Twelve.payment e D pay valid x)) (rust x) (client x) z.2
      then ((Coupling.coins (table e MultiRho3.traceOrder D pay valid client extra x) Twelve.nMax) z).toReal
      else 0) = 0 := by
    intro x
    have hterm : ∀ z,
        (if Fourteen.Adaptive.sampled e MultiRho3.traceOrder
            (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
            (requests (pay x) (Twelve.payment e D pay valid x)) (client x) z.2 ∧
          ¬ aligned e lo hi
            (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
            (requests (pay x) (Twelve.payment e D pay valid x)) (rust x) (client x) z.2
        then ((Coupling.coins (table e MultiRho3.traceOrder D pay valid client extra x) Twelve.nMax) z).toReal
        else 0) = 0 := by
      intro z
      have hnot : ¬ (Fourteen.Adaptive.sampled e MultiRho3.traceOrder
            (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
            (requests (pay x) (Twelve.payment e D pay valid x)) (client x) z.2 ∧
          ¬ aligned e lo hi
            (Fourteen.Adaptive.oracle (table e MultiRho3.traceOrder D pay valid client extra) (n := Twelve.nMax) x z)
            (requests (pay x) (Twelve.payment e D pay valid x)) (rust x) (client x) z.2) :=
        fun ⟨hs, hna⟩ => hna (haligned x z hs)
      simp [hnot]
    simp [hterm]
  simp only [mul_ite, mul_one, mul_zero, hzero, Finset.sum_const_zero]

#print axioms siblings_congr
#print axioms wire_encode_release_eq
#print axioms openingBytes_eq_wire_opening
#print axioms pad_eq_wire_pad
#print axioms hints_eq_wire_hintsAt
#print axioms attemptWireOk_eq_wire_encode
#print axioms fields_of_trial_ok
#print axioms discrepancy_eq_zero_of_aligned
end V2.ClientProof.WireMatch9
