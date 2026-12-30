import complete9.HonestRecordedNK9

/-!
# Honest Prover Execution Record (`Run.Recorded`, `parseProof`, `StopsMinimal`, `readCoins`, `ordOf`)

Builds on `HonestTrace` to prove that for any honest non-aborting attempt `i : Fin 8`
under `Set.InjOn (H8 H) {k | k ∈ honestKeys L i}`:

1. `honestRecorded : Run.Recorded (honestTrace H L i) basisF (honestChain L i)`
   together with exact `(script honestRecorded stage k).pos` and root digests.
2. `honest_format : format (Wire.encode L i)` and exact wire-segment extraction
   (`slice` of `Wire.encode L i` at every semantic/folding/opening/sibling/cert/hint offset).
3. `honest_parseProof_some : parseProof ... = some (replies L i 244)`.
4. `honest_stopsMinimal : StopsMinimal basisF (honestTrace H L i) (script honestRecorded) st`.
5. `honest_success : ∀ t, (Online.readCoins basisF v2Geometry pack₀ (honestTrace H L i) honestRecorded t).isSome`
   (via `V2.Refine.OnlineProof.reservations_read`).
6. `honest_ordOf_eq : ∀ k : Fin 21, (OnlineV2.ordOf (honestTrace H L i) honestRecorded q k).val = Wire.indices L i k`.
7. Exact coin agreement between `(Online.attempt ...).w` and `replies L i` for every `Test`.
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
set_option maxHeartbeats 2500000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace



/-! ### 2. Wire layout of `Wire.encode L i`, `format`, and `parseProof` -/

theorem wordsOK_of_words {n : ℕ} (f : Fin n → M) :
    wordsOK (List.ofFn fun k : Fin n => le32 (f k).val).flatten (4 * n) := by
  have hlen : (List.ofFn fun k : Fin n => le32 (f k).val).flatten.length = 4 * n := by
    rw [Wire.lengthOf _ 4 (fun _ => rfl), mul_comm]
  refine ⟨hlen, fun m hm => ?_⟩
  have hmn : m < n := by omega
  have h4 : ∀ j < 4, ((List.ofFn fun k : Fin n => le32 (f k).val).flatten)[4 * m + j]? =
      (le32 (f ⟨m, hmn⟩).val)[j]? := fun j hj => by
    have hflat : ∀ (L : List Bytes), (∀ xs ∈ L, xs.length = 4) → ∀ a b, a < L.length → b < 4 →
        L.flatten[4 * a + b]? = (L[a]?.getD [])[b]? := by
      intro L hL a
      induction L generalizing a with
      | nil => intro b ha; simp at ha
      | cons x xs ih =>
        intro b ha hb
        have hx : x.length = 4 := hL x List.mem_cons_self
        cases a with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero, Option.getD_some]
          rw [List.getElem?_append_left (by omega)]
        | succ a' =>
          simp only [List.flatten_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), show 4 * (a' + 1) + b - x.length = 4 * a' + b by omega]
          exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) a' b (by simp at ha; omega) hb
    have hres := hflat (List.ofFn fun k : Fin n => le32 (f k).val)
      (fun xs hxs => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hxs; rfl) m j (by simp [hmn]) hj
    rw [hres, List.getElem?_ofFn, dite_eq_left hmn, Option.getD_some]
  unfold Payload.word
  rw [show 4 * m = 4 * m + 0 by omega, h4 0 (by decide), h4 1 (by decide), h4 2 (by decide), h4 3 (by decide)]
  have hlt : (f ⟨m, hmn⟩).val < V2.Sound.p := ZMod.val_lt _
  have hp : V2.Sound.p = 2147483647 := rfl
  unfold le32
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, V2.Refine.nat8]
  omega

/-- Exact lengths of all 10 top-level segments of `Wire.encode L i`. -/
theorem honest_encode_segment_lengths
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i)))) :
    let L := honestL pay valid H s
    (Wire.semantic L i).length = 7992 ∧
    (Wire.folding L i).length = 4912 ∧
    (Wire.certificate L i).length = 480 ∧
    (∀ k : Fin 21, (Wire.dataAt L i k 0).length = 544) ∧
    (∀ k : Fin 21, (Wire.dataAt L i k 1).length = 192) ∧
    (∀ k : Fin 21, (Wire.dataAt L i k 2).length = 192) ∧
    (Wire.missing L i 0).length ≤ 32 * 347 ∧
    (Wire.missing L i 1).length ≤ 32 * 347 ∧
    (Wire.missing L i 2).length ≤ 32 * 307 ∧
    (Wire.encode L i).length = 65372 := by
  intro L
  let req := honestReq pay valid
  let W := honestW pay valid H s
  let st := Online.stops e₀ (replies L i)
  have hframe_sem : ∀ r < 28, (Wire.frame L i (1 + 3 * r) 34).length =
      5 + (if r = 4 then 32 else if r = 16 then 20 else if 17 ≤ r ∧ r ≤ 26 then 540 else if r = 27 then 2400 else 0) := by
    intro r hr
    have hop : operation st (1 + 3 * r) = .absorb r := by
      unfold operation
      by_cases h27 : r = 27
      · subst h27; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]
        congr 1; omega
    have hact : slotActive st ⟨1 + 3 * r, by omega⟩ = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨1 + 3 * r, by omega⟩ hact
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, tag, n, hsh_r, ek, _⟩ := hsh
    unfold Wire.frame
    have hfin : Fin.ofNat 245 (1 + 3 * r) = ⟨1 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfin, ek]; simp only [List.append_assoc]
    have h34 : ∀ d : Digest, (octets d ++ [0, (160 + r).toUInt8]).length = 34 := fun d => by simp [octets]
    rw [← List.append_assoc (octets _), List.drop_left' (h34 _)]
    have htn : tag.length = 1 ∧ n = (if r = 4 then 32 else if r = 16 then 20 else if 17 ≤ r ∧ r ≤ 26 then 540 else if r = 27 then 2400 else 0) := by
      interval_cases r <;> (unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r; exact ⟨rfl, rfl⟩)
    have hbl := honest_body_length pay valid H s i r n
      (by rw [htn.2]; split_ifs <;> decide)
      (by intro h; omega) (by intro h; rw [htn.2]; simp [h]) (by intro h; omega)
    rw [List.length_append, List.length_append, htn.1, hbl, htn.2]; simp [le32]; omega
  have hsem : (Online.Wire.semantic L i).length = 7992 := by
    unfold Online.Wire.semantic
    have hsum : ∀ n ≤ 28, ((List.range n).flatMap fun r => Wire.frame L i (1 + 3 * r) 34).length =
        ∑ r ∈ Finset.range n, (5 + (if r = 4 then 32 else if r = 16 then 20 else if 17 ≤ r ∧ r ≤ 26 then 540 else if r = 27 then 2400 else 0)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ih (by omega), hframe_sem n (by omega), Finset.sum_range_succ]
    rw [hsum 28 le_rfl]; decide
  have hframe_wide : ∀ (slot r n : ℕ) (hsl : slot < 245),
      operation st slot = .absorb r → Exchange.shape r = some ([], n) → 4 ∣ n →
      (r = 31 → n = 40) → (r = 4 → n = 32) → (r = 33 → n = 272) →
      Wire.frame L i slot 38 = Online.body req W L i r n ∧ (Wire.frame L i slot 38).length = n := by
    intro slot r n hsl hop hsh_r h4 h31 h4r h33
    have hact : slotActive st ⟨slot, hsl⟩ = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨slot, hsl⟩ hact
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, tag, n', hsh_r', ek, _⟩ := hsh
    rw [hsh_r] at hsh_r'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh_r')
    unfold Wire.frame
    have hfin : Fin.ofNat 245 slot = ⟨slot, hsl⟩ := Fin.ext (Nat.mod_eq_of_lt hsl)
    rw [hfin, ek]
    have h38 : ∀ d : Digest, (octets d ++ [(0 : UInt8), (160 + r).toUInt8] ++ ([] : Bytes) ++ le32 n).length = 38 :=
      fun d => by simp [octets, le32]
    rw [List.drop_left' (h38 _)]
    exact ⟨rfl, honest_body_length pay valid H s i r n h4 h31 h4r h33⟩
  have hfold : (Wire.folding L i).length = 4912 := by
    unfold Wire.folding; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    rw [(hframe_wide 133 30 1800 (by decide) (by unfold operation; simp) (by unfold Exchange.shape; simp) (by decide) (by decide) (by decide) (by decide)).2,
        (hframe_wide 193 31 40 (by decide) (by unfold operation; simp [tripleAt]) (by unfold Exchange.shape; simp) (by decide) (by decide) (by decide) (by decide)).2,
        (hframe_wide 196 32 240 (by decide) (by unfold operation; simp [foldAt]) (by unfold Exchange.shape; simp) (by decide) (by decide) (by decide) (by decide)).2,
        (hframe_wide 200 33 272 (by decide) (by unfold operation; simp [foldAt]) (by unfold Exchange.shape; simp) (by decide) (by decide) (by decide) (by decide)).2,
        (hframe_wide 204 34 2560 (by decide) (by unfold operation; simp) (by unfold Exchange.shape; simp) (by decide) (by decide) (by decide) (by decide)).2]
  have hcert : (Wire.certificate L i).length = 480 := by
    unfold Wire.certificate
    have hcr : ∀ r < 6, (Wire.frame L i (227 + 3 * r) 38).length = 80 := fun r hr =>
      (hframe_wide (227 + 3 * r) (50 + r) 80 (by omega)
        (by rw [op_final st (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega)
        (by interval_cases r <;> (unfold Exchange.shape; simp))
        (by decide) (by omega) (by omega) (by omega)).2
    have hsum : ∀ n ≤ 6, ((List.range n).flatMap fun r => Wire.frame L i (227 + 3 * r) 38).length = 80 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih => intro hn; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega), hcr n (by omega)]; omega
    exact hsum 6 le_rfl
  have hdata_len : ∀ (k : Fin 21) (tr : Fin 3),
      (Wire.dataAt L i k tr).length = if tr = 0 then 544 else 192 := by
    intro k tr
    unfold Wire.dataAt Wire.heap
    let u := Online.location tr (Wire.indices L i k)
    let v : Forest.Vertex := Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u - 1)
    rw [(merkle_node_key_and_reply pay valid H s i hlive hverd tr v).2.1]
    have hv_leaf : Forest.Derivation.Extended.vertex.symm v = Sum.inl ⟨u, location_lt_N tr _⟩ := by
      have hu := location_lt_N tr (Wire.indices L i k)
      have hv_eq : v = Forest.Derivation.Extended.vertex (.inl ⟨u, hu⟩) := by
        apply Fin.ext
        have hlt : V2.Sound.N + u - 1 < 2 * V2.Sound.N - 1 := by omega
        change (V2.Sound.N + u - 1) % (2 * V2.Sound.N - 1) = (V2.Sound.N - 1) + u
        rw [Nat.mod_eq_of_lt hlt]
        have : 1 ≤ V2.Sound.N := by decide
        omega
      rw [hv_eq, Equiv.symm_apply_apply]
    unfold Online.treeKey; rw [hv_leaf]
    rw [List.length_drop, List.length_append, List.length_append, List.length_ofFn]
    simp only [octets, List.length_ofFn, List.length_cons, List.length_nil]
    fin_cases tr <;> rfl
  have hm0 : (Wire.missing L i 0).length ≤ 32 * 347 := by
    unfold Wire.missing
    have hu : ∀ j : Fin 21, Online.location 0 (Wire.indices L i j) ≤ 2097151 := fun j => by
      have := (Exchange.line (Wire.indices L i j)).isLt; change (Exchange.line (Wire.indices L i j)).val < 2097152 at this
      unfold Online.location; simp; omega
    have h1 := (Wire.levels _ (Wire.layer L i 0) hu 19).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Wire.countActive _ hu 21)) _))
    have h2 : Wire.allowance 2097151 19 + 2 * Wire.cap 2097151 21 = 347 := by decide
    rw [h2] at h1; exact h1
  have hm1 : (Wire.missing L i 1).length ≤ 32 * 347 := by
    unfold Wire.missing
    have hu : ∀ j : Fin 21, Online.location 1 (Wire.indices L i j) ≤ 2097151 := fun j => by
      have := (Exchange.line (Wire.indices L i j)).isLt; change (Exchange.line (Wire.indices L i j)).val < 2097152 at this
      unfold Online.location; simp; omega
    have h1 := (Wire.levels _ (Wire.layer L i 1) hu 19).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Wire.countActive _ hu 21)) _))
    have h2 : Wire.allowance 2097151 19 + 2 * Wire.cap 2097151 21 = 347 := by decide
    rw [h2] at h1; exact h1
  have hm2 : (Wire.missing L i 2).length ≤ 32 * 307 := by
    unfold Wire.missing
    have hu : ∀ j : Fin 21, Online.location 2 (Wire.indices L i j) ≤ 524287 := fun j => by
      have := (Wire.indices L i j).1.isLt; change (Wire.indices L i j).1.val < 524288 at this
      unfold Online.location; simp; omega
    have h1 := (Wire.levels _ (Wire.layer L i 2) hu 19).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Wire.countActive _ hu 21)) _))
    have h2 : Wire.allowance 524287 19 + 2 * Wire.cap 524287 21 = 307 := by decide
    rw [h2] at h1; exact h1
  refine ⟨hsem, hfold, hcert, fun k => hdata_len k 0, fun k => hdata_len k 1, fun k => hdata_len k 2,
    hm0, hm1, hm2, Wire.size L i hsem hfold hcert (fun k => hdata_len k 0) (fun k => hdata_len k 1)
      (fun k => hdata_len k 2) hm0 hm1 hm2⟩

/-- `Wire.encode L i` satisfies `Sequential.format` (length `65,372`, `ASPIS5F5` header,
and canonical M31 words in all 21 opening slots). -/
theorem honest_format
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i)))) :
    Sequential.format (Wire.encode (honestL pay valid H s) i) := by
  let L := honestL pay valid H s
  have hseg := honest_encode_segment_lengths pay valid H s i hlive hverd
  dsimp only at hseg
  refine ⟨hseg.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · unfold Wire.encode
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by decide : 16 ≤ Wire.headerBytes.length)]
    decide
  · intro idx hidx
    -- Opening slot `idx` starts at `12952 + 928 * idx` and equals `Wire.opening L i ⟨idx, hidx⟩`
    have hpre_len : (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i).length = 12952 := by
      have hhb : Wire.headerBytes.length = 16 := by decide
      have ho : (octets (root L i 0)).length = 32 := by simp [octets]
      have hs1 : (Online.Wire.semantic L i).length = 7992 := hseg.1
      have hs2 : (Wire.folding L i).length = 4912 := hseg.2.1
      rw [List.length_append, List.length_append, List.length_append, hhb, ho, hs1, hs2]
    have hop_len : ∀ k : Fin 21, (Wire.opening L i k).length = 928 := fun k => by
      unfold Wire.opening
      have h0 : (Wire.dataAt L i k 0).length = 544 := hseg.2.2.2.1 k
      have h1 : (Wire.dataAt L i k 1).length = 192 := hseg.2.2.2.2.1 k
      have h2 : (Wire.dataAt L i k 2).length = 192 := hseg.2.2.2.2.2.1 k
      simp only [List.length_append, List.length_take, List.length_drop, h0, h1, h2]
      decide
    have hslot : slice (Wire.encode L i) (12952 + 928 * idx) 928 = Wire.opening L i ⟨idx, hidx⟩ := by
      unfold slice Wire.encode
      simp only [List.append_assoc]
      have h1 : (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i).length = 12952 := hpre_len
      rw [show Wire.headerBytes ++ (octets (root L i 0) ++ (Online.Wire.semantic L i ++ (Wire.folding L i ++
            ((List.ofFn (Wire.opening L i)).flatten ++ (Wire.pad L i 0 347 ++ (Wire.pad L i 1 347 ++
            (Wire.pad L i 2 307 ++ (Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten)))))))) =
          (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i) ++
            ((List.ofFn (Wire.opening L i)).flatten ++ (Wire.pad L i 0 347 ++ (Wire.pad L i 1 347 ++
            (Wire.pad L i 2 307 ++ (Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten))))) by simp only [List.append_assoc]]
      rw [show 12952 + 928 * idx = (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i).length + 928 * idx by omega]
      rw [← List.drop_drop, List.drop_left' rfl]
      have hflat_len : (List.ofFn (Wire.opening L i)).flatten.length = 21 * 928 := Wire.lengthOf _ 928 hop_len
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop, hflat_len]; omega)]
      rw [Nat.mul_comm 928 idx]
      exact cut_ofFn (Wire.opening L i) 928 hop_len ⟨idx, hidx⟩
    -- Inside `Wire.opening L i k`: `[0..512)` is `leafBytes` for tree 0 (`128` M31 words),
    -- `[512..672)` is `leafBytes` for tree 1 (`40` M31 words), `[736..896)` is `leafBytes` for tree 2 (`40` M31 words)!
    have hleaf_words : ∀ (k : Fin 21) (tr : Fin 3),
        ∃ f : Fin (Forest.width (i, tr) / 4) → M,
        (Wire.dataAt L i k tr).take (Forest.width (i, tr)) =
          (List.ofFn fun m : Fin (Forest.width (i, tr) / 4) => le32 (f m).val).flatten := by
      intro k tr
      let u := Online.location tr (Wire.indices L i k)
      let lu : Forest.Leaf := ⟨u, location_lt_N tr _⟩
      let f : Fin (Forest.width (i, tr) / 4) → M := fun m =>
        if tr = 0 then Online.valueAt lu ((honestReq pay valid).arithmetic.first ((honestW pay valid H s).expansion i) (Fin.ofNat 32 m.val)) (m.val / 32)
        else if tr = 1 then Online.valueAt lu ((honestReq pay valid).arithmetic.second ((honestW pay valid H s).expansion i) (replies L i) (Fin.ofNat 10 m.val)) (m.val / 10)
        else Online.foldedAt lu ((honestReq pay valid).arithmetic.folded ((honestW pay valid H s).expansion i) (replies L i) (Fin.ofNat 10 m.val)) (m.val / 10)
      refine ⟨f, ?_⟩
      unfold Wire.dataAt Wire.heap
      let v : Forest.Vertex := Fin.ofNat (2 * V2.Sound.N - 1) (V2.Sound.N + u - 1)
      rw [(merkle_node_key_and_reply pay valid H s i hlive hverd tr v).2.1]
      have hv_leaf : Forest.Derivation.Extended.vertex.symm v = Sum.inl lu := by
        have hu := location_lt_N tr (Wire.indices L i k)
        have hv_eq : v = Forest.Derivation.Extended.vertex (.inl lu) := by
          apply Fin.ext
          change (V2.Sound.N + u - 1) % (2 * V2.Sound.N - 1) = (V2.Sound.N - 1) + u
          rw [Nat.mod_eq_of_lt (by omega)]
          have : 1 ≤ V2.Sound.N := by decide
          omega
        rw [hv_eq, Equiv.symm_apply_apply]
      unfold Online.treeKey; rw [hv_leaf]; dsimp only
      rw [List.append_assoc, List.drop_left' (by simp : ([0x10, Forest.tag (i, tr)] : Bytes).length = 2)]
      rw [List.take_left' (by simp [List.length_ofFn])]
      apply List.ext_getElem
      · rw [List.length_ofFn, Wire.lengthOf _ 4 (fun _ => rfl)]
        fin_cases tr <;> unfold Forest.width <;> simp
      · intro b hb1 hb2
        rw [List.getElem_ofFn]
        have hflat_get : ∀ (n : ℕ) (g : Fin n → M) (b : ℕ) (hb : b < 4 * n),
            (List.ofFn fun m : Fin n => le32 (g m).val).flatten[b]'(by rw [Wire.lengthOf _ 4 (fun _ => rfl)]; omega) =
              octet (g ⟨b / 4, by omega⟩) b := by
          intro n g b hb
          have hq : b = 4 * (b / 4) + b % 4 := (Nat.div_add_mod b 4).symm
          have hflat : ∀ (Ls : List Bytes), (∀ xs ∈ Ls, xs.length = 4) → ∀ a c, a < Ls.length → c < 4 →
              Ls.flatten[4 * a + c]? = (Ls[a]?.getD [])[c]? := by
            intro Ls hLs a; induction Ls generalizing a with
            | nil => intro c ha; simp at ha
            | cons x xs ih =>
              intro c ha hc; have hx := hLs x List.mem_cons_self
              cases a with
              | zero => simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero, Option.getD_some]; rw [List.getElem?_append_left (by omega)]
              | succ a' =>
                simp only [List.flatten_cons, List.getElem?_cons_succ]
                rw [List.getElem?_append_right (by omega), show 4 * (a' + 1) + c - x.length = 4 * a' + c by omega]
                exact ih (fun y hy => hLs y (List.mem_cons_of_mem _ hy)) a' c (by simp at ha; omega) hc
          have hres := hflat (List.ofFn fun m : Fin n => le32 (g m).val)
            (fun xs hxs => by obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hxs; rfl) (b / 4) (b % 4) (by simp; omega) (Nat.mod_lt _ (by decide))
          rw [← hq, List.getElem?_eq_getElem (by rw [Wire.lengthOf _ 4 (fun _ => rfl)]; omega),
              List.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some] at hres
          have hmod4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
          rcases hmod4 with h | h | h | h
          · rw [h] at hres; unfold le32 at hres; simp only [List.getElem?_cons_zero] at hres
            unfold octet le32; rw [h]; simpa only [Nat.pow_zero, Nat.div_one] using Option.some.inj hres
          · rw [h] at hres; unfold le32 at hres; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hres
            unfold octet le32; rw [h]; simpa only [Nat.pow_one] using Option.some.inj hres
          · rw [h] at hres; unfold le32 at hres; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hres
            unfold octet le32; rw [h]; simpa only [show (256 : ℕ) ^ 2 = 65536 by decide] using Option.some.inj hres
          · rw [h] at hres; unfold le32 at hres; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hres
            unfold octet le32; rw [h]; simpa only [show (256 : ℕ) ^ 3 = 16777216 by decide] using Option.some.inj hres
        have hdiv4 : 4 * (Forest.width (i, tr) / 4) = Forest.width (i, tr) := by
          fin_cases tr <;> unfold Forest.width <;> simp
        have hb' : b < 4 * (Forest.width (i, tr) / 4) := by
          rw [List.length_ofFn] at hb1; omega
        rw [hflat_get _ _ b hb']
        unfold Online.leafBytes f
        have hd128 : b / 4 / 32 = b / 128 := by omega
        have hd40 : b / 4 / 10 = b / 40 := by omega
        dsimp only
        rw [hd128, hd40]
        split_ifs <;> rfl
    have hs672 : slice (Wire.encode L i) (12952 + 928 * idx) 672 =
        (Wire.dataAt L i ⟨idx, hidx⟩ 0).take 512 ++ (Wire.dataAt L i ⟨idx, hidx⟩ 1).take 160 := by
      have htake : slice (Wire.encode L i) (12952 + 928 * idx) 672 =
          (slice (Wire.encode L i) (12952 + 928 * idx) 928).take 672 := by
        unfold slice; rw [List.take_take, min_eq_left (by decide)]
      rw [htake, hslot]; unfold Wire.opening
      have h0 : (Wire.dataAt L i ⟨idx, hidx⟩ 0).length = 544 := hseg.2.2.2.1 ⟨idx, hidx⟩
      have h1 : (Wire.dataAt L i ⟨idx, hidx⟩ 1).length = 192 := hseg.2.2.2.2.1 ⟨idx, hidx⟩
      have hlen672 : ((Wire.dataAt L i ⟨idx, hidx⟩ 0).take 512 ++ (Wire.dataAt L i ⟨idx, hidx⟩ 1).take 160).length = 672 := by
        rw [List.length_append, List.length_take, List.length_take, h0, h1]; decide
      simp only [List.append_assoc]
      rw [← List.append_assoc ((Wire.dataAt L i ⟨idx, hidx⟩ 0).take 512), List.take_left' hlen672]
    have hs160 : slice (Wire.encode L i) (12952 + 928 * idx + 736) 160 =
        (Wire.dataAt L i ⟨idx, hidx⟩ 2).take 160 := by
      have hsub : slice (Wire.encode L i) (12952 + 928 * idx + 736) 160 =
          ((slice (Wire.encode L i) (12952 + 928 * idx) 928).drop 736).take 160 := by
        unfold slice; rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by decide)]
      rw [hsub, hslot]; unfold Wire.opening
      have h0 : (Wire.dataAt L i ⟨idx, hidx⟩ 0).length = 544 := hseg.2.2.2.1 ⟨idx, hidx⟩
      have h1 : (Wire.dataAt L i ⟨idx, hidx⟩ 1).length = 192 := hseg.2.2.2.2.1 ⟨idx, hidx⟩
      have hlen736 : ((Wire.dataAt L i ⟨idx, hidx⟩ 0).take 512 ++ (Wire.dataAt L i ⟨idx, hidx⟩ 1).take 160 ++
          (Wire.dataAt L i ⟨idx, hidx⟩ 0).drop 512 ++ (Wire.dataAt L i ⟨idx, hidx⟩ 1).drop 160).length = 736 := by
        simp only [List.length_append, List.length_take, List.length_drop, h0, h1]; decide
      rw [List.drop_left' hlen736]
    constructor
    · rw [hs672]
      obtain ⟨f0, h0⟩ := hleaf_words ⟨idx, hidx⟩ 0
      obtain ⟨f1, h1⟩ := hleaf_words ⟨idx, hidx⟩ 1
      change (Wire.dataAt L i ⟨idx, hidx⟩ 0).take 512 = _ at h0
      change (Wire.dataAt L i ⟨idx, hidx⟩ 1).take 160 = _ at h1
      rw [h0, h1]
      have hw0 : wordsOK (List.ofFn fun m : Fin (Forest.width (i, 0) / 4) => le32 (f0 m).val).flatten 512 := by
        have h := wordsOK_of_words f0
        rwa [show 4 * (Forest.width (i, 0) / 4) = 512 from by unfold Forest.width; simp] at h
      have hw1 : wordsOK (List.ofFn fun m : Fin (Forest.width (i, 1) / 4) => le32 (f1 m).val).flatten 160 := by
        have h := wordsOK_of_words f1
        rwa [show 4 * (Forest.width (i, 1) / 4) = 160 from by unfold Forest.width; simp] at h
      exact Rev.wordsOK_append hw0 hw1 (by decide)
    · rw [hs160]
      obtain ⟨f2, h2⟩ := hleaf_words ⟨idx, hidx⟩ 2
      change (Wire.dataAt L i ⟨idx, hidx⟩ 2).take 160 = _ at h2
      rw [h2]
      have hw2 : wordsOK (List.ofFn fun m : Fin (Forest.width (i, 2) / 4) => le32 (f2 m).val).flatten 160 := by
        have h := wordsOK_of_words f2
        rwa [show 4 * (Forest.width (i, 2) / 4) = 160 from by unfold Forest.width; simp] at h
      exact hw2

/-- Exact `script` position and root for EVERY row `r ∈ Sequential.rows` (including `r = 0..3` and `6..14`
where `(stageOf r).2 ≥ arity (stageOf r).1`). -/
theorem honestRecorded_script_row
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i})
    (r : ℕ) (sl : Fin 245) (hsl_mem : sl ∈ producerSlotList (Online.stops e₀ (replies (honestL pay valid H s) i)).scan)
    (hop : operation (Online.stops e₀ (replies (honestL pay valid H s) i)) sl.val = .absorb r) :
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    let ha := producerSlots_sub_active _ sl (producerSlotList_isProducer _ sl hsl_mem)
    (script log (stageOf r).1 (stageOf r).2).pos = slotPos L i sl ha ∧
    Exchange.Strict.input (honestTrace H L i) (script log (stageOf r).1 (stageOf r).2).pos = Wire.keyAt L (.inr (i, sl)) ∧
    (script log (stageOf r).1 (stageOf r).2).root = (if r = 4 then root L i 1 else if r = 33 then root L i 2 else 0) := by
  intro L log ha
  let t := honestTrace H L i
  let st := Online.stops e₀ (replies L i)
  let a_s := slotPos L i sl ha
  have hprod_s := producerSlotList_isProducer st sl hsl_mem
  have hp_s := parse_producer_slot pay valid H s i hlive hverd sl hprod_s
  dsimp only at hp_s; rw [hop] at hp_s
  have hin_s : Exchange.Strict.input t a_s = Wire.keyAt L (.inr (i, sl)) :=
    honestTrace_input_slot H L i sl ha
  have hkey_s : key t a_s = .ask (stageOf r).1 (stageOf r).2 (Exchange.Strict.input t a_s)
      (replies L i (Fin.ofNat 245 (parentAt st sl.val))) (if r = 4 then root L i 1 else if r = 33 then root L i 2 else 0) := by
    rw [key, hin_s]; exact hp_s
  have ha_mem : a_s ∈ honestChain L i := by
    unfold honestChain; rw [List.mem_reverse, List.mem_map]
    exact ⟨⟨sl, hsl_mem⟩, List.mem_attach _ _, rfl⟩
  -- Uniqueness: no OTHER element `z ∈ honestChain L i` has `key t z = .ask (stageOf r).1 (stageOf r).2 ...`
  have huniq : ∀ z ∈ honestChain L i, ∀ data d rt,
      key t z = .ask (stageOf r).1 (stageOf r).2 data d rt → z = a_s := by
    intro z hz data d rt hkz
    unfold honestChain at hz; rw [List.mem_reverse, List.mem_map] at hz
    obtain ⟨⟨jz, hjz⟩, _, rfl⟩ := hz
    have hprod_z := producerSlotList_isProducer st jz hjz
    have hp_z := parse_producer_slot pay valid H s i hlive hverd jz hprod_z
    dsimp only at hp_z
    have hkey_z : key t (slotPos L i jz (producerSlots_sub_active st jz hprod_z)) =
        Exchange.parse (Wire.keyAt L (.inr (i, jz))) := by
      rw [key, honestTrace_input_slot]
    rw [hkey_z] at hkz
    have hr_lt : r < 56 := by
      have hsh := transcript_key_shape pay valid H s i hlive hverd sl ha
      dsimp only at hsh; rw [hop] at hsh
      obtain ⟨_, _, _, hshr, _, _⟩ := hsh
      by_contra hge; unfold Exchange.shape at hshr; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hshr; split at hshr <;> first | omega | cases hshr
    have hshr_isSome : (Exchange.shape r).isSome = true := by
      have hsh := transcript_key_shape pay valid H s i hlive hverd sl ha
      dsimp only at hsh; rw [hop] at hsh
      obtain ⟨_, _, _, hshr, _, _⟩ := hsh
      rw [hshr]; rfl
    have hjz_eq : jz = sl := by
      cases hopz : operation st jz.val <;> (rw [hopz] at hp_z; dsimp only at hp_z)
      · rw [hp_z] at hkz; obtain ⟨h1, h2, _⟩ := ask_inj hkz
        exact absurd ⟨h1.symm, h2.symm⟩ (stageOf_ne_copy0 hr_lt)
      · rw [hp_z] at hkz; obtain ⟨h1, h2, _⟩ := ask_inj hkz
        exact absurd ⟨h1.symm, h2.symm⟩ (stageOf_ne_copy5 hr_lt)
      · rename_i rz
        rw [hp_z] at hkz; obtain ⟨h1a, h1b, _⟩ := ask_inj hkz
        have hshrz_isSome : (Exchange.shape rz).isSome = true := by
          have hsh := transcript_key_shape pay valid H s i hlive hverd jz (producerSlots_sub_active st jz hprod_z)
          dsimp only at hsh; rw [hopz] at hsh
          obtain ⟨_, _, _, hshr, _, _⟩ := hsh
          rw [hshr]; rfl
        have hrr : rz = r := stageOf_inj_on_shape hshrz_isSome hshr_isSome (Prod.ext h1a h1b)
        subst hrr
        exact Fin.ext ((op_absorb_slot_val st jz.isLt hopz).trans (op_absorb_slot_val st sl.isLt hop).symm)
      · rw [hp_z] at hkz; obtain ⟨h1, h2, _⟩ := ask_inj hkz
        exact absurd ⟨h1.symm, h2.symm⟩ (stageOf_ne_copy6 hr_lt)
    subst hjz_eq; rfl
  -- Therefore `findSlot t (stageOf r).1 (stageOf r).2 (honestChain L i)` returns `some ⟨a_s, ...⟩`!
  have hfind_isSome : (findSlot t (stageOf r).1 (stageOf r).2 (honestChain L i)).isSome :=
    findSlot_isSome_of_mem t (stageOf r).1 (stageOf r).2 a_s ⟨_, _, hkey_s⟩ (honestChain L i) ha_mem
  obtain ⟨rec, hrec⟩ := Option.isSome_iff_exists.mp hfind_isSome
  have hsc_eq : script log (stageOf r).1 (stageOf r).2 = rec := script_eq_of_findSlot log _ _ hrec
  obtain ⟨hfk, pre, hpre⟩ := Run.found t (stageOf r).1 (stageOf r).2 hrec
  have hmem_pos : rec.pos ∈ honestChain L i := by
    have hmem_of_eq : ∀ {α : Type} {a : α} {l₁ l₂ : List α}, l₁ = l₂ → a ∈ l₂ → a ∈ l₁ := by
      rintro _ _ _ _ rfl; exact id
    exact hmem_of_eq hpre (by simp)
  have hpos_eq : rec.pos = a_s := huniq rec.pos hmem_pos _ _ _ hfk
  rw [hpos_eq, hkey_s] at hfk
  obtain ⟨_, _, _, _, hrt_eq⟩ := ask_inj hfk
  rw [hsc_eq, hpos_eq]
  exact ⟨rfl, hin_s, hrt_eq.symm⟩

theorem honestRecorded_copy0_root
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let log := honestRecorded pay valid H s i hlive hverd hinj
    (script log .copy 0).root = root (honestL pay valid H s) i 0 := by
  intro log
  have hpos := honestRecorded_script_pos pay valid H s i hlive hverd hinj .copy 0 (by simp [arity])
  have hfound := (Run.found (honestTrace H (honestL pay valid H s) i) .copy 0 (script_found log .copy 0 (by simp [arity]))).1
  have hp0 := parse_producer_slot pay valid H s i hlive hverd ⟨0, by decide⟩ (by unfold slotIsProducer operation; rfl)
  dsimp only [operation] at hp0
  dsimp only [stageSlot] at hpos
  rw [key, hpos.2] at hfound
  rw [hp0] at hfound
  obtain ⟨_, _, _, _, hrt⟩ := ask_inj hfound
  exact hrt.symm

private theorem shape_lt28_props {k : ℕ} (hk : k < 28) {tag : Bytes} {n : ℕ}
    (h : Exchange.shape k = some (tag, n)) :
    tag.length = 1 ∧
    n = (if k = 4 then 32 else if k = 16 then 20 else if 17 ≤ k ∧ k ≤ 26 then 540 else if k = 27 then 2400 else 0) ∧
    4 ∣ n ∧ (k = 4 → n = 32) := by
  interval_cases k <;> (unfold Exchange.shape at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, by decide, fun h4 => by omega⟩)

private theorem shape_final_eq {k : ℕ} (hk : k < 7) {tag : Bytes} {n : ℕ}
    (h : Exchange.shape (49 + k) = some (tag, n)) : tag = [] ∧ n = 80 := by
  interval_cases k <;> (unfold Exchange.shape at h; simp at h; exact h)

private theorem shape_cert_eq {m : ℕ} (hm : m < 6) : Exchange.shape (50 + m) = some ([], 80) := by
  interval_cases m <;> (unfold Exchange.shape; simp)

private theorem pieces_le27 (x claims : Bytes) {r n : ℕ} (hr : r ≤ 27) :
    Sequential.pieces x claims r n = slice x (recordOffset r + 5) n := by
  unfold Sequential.pieces; rw [ite_eq_left hr]

private theorem pieces_30 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 30 n = slice x 8040 n := rfl
private theorem pieces_31 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 31 n = slice x 9840 n := rfl
private theorem pieces_32 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 32 n = slice x 9880 n := rfl
private theorem pieces_33 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 33 n = slice x 10120 n := rfl
private theorem pieces_34 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 34 n = slice x 10392 n := rfl
private theorem pieces_35 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 35 n = [] := rfl
private theorem pieces_49 (x claims : Bytes) (n : ℕ) : Sequential.pieces x claims 49 n = claims := rfl

private theorem pieces_cert (x claims : Bytes) {k' : ℕ} (hk' : k' < 6) :
    Sequential.pieces x claims (49 + (k' + 1)) 80 = slice x (64472 + 80 * k') 80 := by
  interval_cases k' <;> rfl

private theorem frameBytes_of_eq (x claims : Bytes) (r : ℕ) (tag body : Bytes) (n : ℕ)
    (hsh : Exchange.shape r = some (tag, n))
    (hp : Sequential.pieces x claims r n = body)
    (hhdr : r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n)
    (hlen : body.length = n)
    (hwok : r ≠ 4 → if r = 33 then wordsOK (body.drop 32) 240 else wordsOK body n) :
    frameBytes x claims r = some ([(0 : UInt8), (160 + r).toUInt8] ++ tag ++ le32 n ++ body) := by
  unfold frameBytes
  rw [hsh]
  simp only [Option.bind_eq_bind, Option.bind_some, hp]
  rw [ite_eq_left ⟨hhdr, hlen, hwok⟩]
  simp only [List.append_assoc]

/-- Exact `frameBytes` match for every row `r ∈ Sequential.rows` on `Wire.encode L i`. -/
theorem honest_frameBytes_eq
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i)))) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let st := Online.stops e₀ (replies L i)
    let x := Wire.encode L i
    let claims := Online.body req W L i 49 80
    ∀ r ∈ Sequential.rows,
      ∃ (sl : Fin 245) (_hsl_mem : sl ∈ producerSlotList st.scan),
        operation st sl.val = .absorb r ∧
        (∀ tag n, Exchange.shape r = some (tag, n) →
          frameBytes x claims r = some ([(0 : UInt8), (160 + r).toUInt8] ++ tag ++ le32 n ++ Online.body req W L i r n)) := by
  intro req W L st x claims
  have hseg := honest_encode_segment_lengths pay valid H s i hlive hverd
  dsimp only at hseg
  have hwok_words : ∀ r m, wordsOK (Online.words req W L i r m) (4 * m) := fun r m =>
    wordsOK_of_words _
  have hsem_row : ∀ r (hr : r < 28) (tag : Bytes) (n : ℕ), Exchange.shape r = some (tag, n) →
      slice x (recordOffset r) (5 + n) = tag ++ le32 n ++ Online.body req W L i r n := by
    intro r hr tag n hsh_r
    have hsem_sl : slice x 48 7992 = Online.Wire.semantic L i := by
      unfold slice x Wire.encode
      have h48 : (Wire.headerBytes ++ octets (root L i 0)).length = 48 := by
        have : Wire.headerBytes.length = 16 := by decide
        simp [this, octets]
      rw [show Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i ++
            (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++
            Wire.pad L i 2 307 ++ Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten =
          (Wire.headerBytes ++ octets (root L i 0)) ++ (Online.Wire.semantic L i ++
            (Wire.folding L i ++ (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++
            Wire.pad L i 1 347 ++ Wire.pad L i 2 307 ++ Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten)) by simp only [List.append_assoc]]
      rw [← h48, List.drop_left' rfl, List.take_left' hseg.1]
    have hflen : ∀ k < 28, (Wire.frame L i (1 + 3 * k) 34).length =
        5 + (if k = 4 then 32 else if k = 16 then 20 else if 17 ≤ k ∧ k ≤ 26 then 540 else if k = 27 then 2400 else 0) := by
      intro k hk
      have hop : operation st (1 + 3 * k) = .absorb k := by
        unfold operation
        by_cases h27 : k = 27
        · subst h27; simp
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
      have hact : slotActive st ⟨1 + 3 * k, by omega⟩ = true := by unfold slotActive; rw [hop]
      have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨1 + 3 * k, by omega⟩ hact
      dsimp only at hsh; rw [hop] at hsh
      obtain ⟨_, tg, nn, hsh_k, ek, _⟩ := hsh
      unfold Wire.frame
      have hfin : Fin.ofNat 245 (1 + 3 * k) = ⟨1 + 3 * k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hfin, ek]; simp only [List.append_assoc]
      have h34 : ∀ d : Digest, (octets d ++ [(0 : UInt8), (160 + k).toUInt8]).length = 34 := fun d => by simp [octets]
      rw [← List.append_assoc (octets _), List.drop_left' (h34 _)]
      have htn := shape_lt28_props hk hsh_k
      have hbl := honest_body_length pay valid H s i k nn htn.2.2.1 (by omega) htn.2.2.2 (by omega)
      rw [List.length_append, List.length_append, htn.1, hbl, htn.2.1]; simp [le32]; omega
    have hpre_off : ∀ k ≤ 27, ((List.range k).flatMap fun j => Wire.frame L i (1 + 3 * j) 34).length = recordOffset k - 48 := by
      intro k; induction k with
      | zero => intro _; simp [recordOffset]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega), hflen k (by omega)]
        unfold recordOffset; split_ifs <;> omega
    have hro_ge : 48 ≤ recordOffset r := by unfold recordOffset; split_ifs <;> omega
    have hn_eq := (shape_lt28_props hr hsh_r).2.1
    have hro_le : recordOffset r + (5 + n) ≤ 48 + 7992 := by
      rw [hn_eq]; unfold recordOffset; split_ifs <;> omega
    have hsub : slice x (recordOffset r) (5 + n) = ((slice x 48 7992).drop (recordOffset r - 48)).take (5 + n) := by
      unfold slice; rw [List.drop_take, List.drop_drop, List.take_take, show 48 + (recordOffset r - 48) = recordOffset r by omega, min_eq_left (by omega)]
    rw [hsub, hsem_sl]
    have hsplit : Online.Wire.semantic L i =
        ((List.range r).flatMap fun j => Wire.frame L i (1 + 3 * j) 34) ++
        Wire.frame L i (1 + 3 * r) 34 ++
        ((List.range (27 - r)).flatMap fun j => Wire.frame L i (1 + 3 * (r + 1 + j)) 34) := by
      unfold Online.Wire.semantic
      have hrg : List.range 28 = List.range r ++ [r] ++ (List.range (27 - r)).map (r + 1 + ·) := by
        rw [show (28 : ℕ) = r + (1 + (27 - r)) by omega, List.range_add, List.range_add,
            List.map_append, List.range_one, List.map_singleton, List.map_map, ← List.append_assoc]
        simp [Function.comp_def, Nat.add_assoc]
      rw [hrg, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    rw [hsplit, List.append_assoc, List.drop_left' (hpre_off r (by omega)), List.take_left' (by rw [hflen r hr, ← hn_eq])]
    have hop : operation st (1 + 3 * r) = .absorb r := by
      unfold operation
      by_cases h27 : r = 27
      · subst h27; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
    have hact : slotActive st ⟨1 + 3 * r, by omega⟩ = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨1 + 3 * r, by omega⟩ hact
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, tag', n', hsh_r', ek, _⟩ := hsh
    rw [hsh_r] at hsh_r'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh_r')
    unfold Wire.frame
    have hfin : Fin.ofNat 245 (1 + 3 * r) = ⟨1 + 3 * r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfin, ek]; simp only [List.append_assoc]
    have h34 : ∀ d : Digest, (octets d ++ [(0 : UInt8), (160 + r).toUInt8]).length = 34 := fun d => by simp [octets]
    rw [← List.append_assoc (octets _), List.drop_left' (h34 _)]
  have hfold_sl : slice x 8040 4912 = Wire.folding L i := by
    unfold slice x Wire.encode
    have h8040 : (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i).length = 8040 := by
      have hhb : Wire.headerBytes.length = 16 := by decide
      have ho : (octets (root L i 0)).length = 32 := by simp [octets]
      have hs1 : (Online.Wire.semantic L i).length = 7992 := hseg.1
      rw [List.length_append, List.length_append, hhb, ho, hs1]
    have hfold_l : (Wire.folding L i).length = 4912 := hseg.2.1
    rw [show Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i ++
          (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++
          Wire.pad L i 2 307 ++ Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten =
        (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i) ++ (Wire.folding L i ++
          ((List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++
          Wire.pad L i 2 307 ++ Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten)) by simp only [List.append_assoc]]
    rw [← h8040, List.drop_left' rfl, List.take_left' hfold_l]
  have hcert_sl : slice x 64472 480 = Wire.certificate L i := by
    unfold slice x Wire.encode
    have hop_len : ∀ k : Fin 21, (Wire.opening L i k).length = 928 := fun k => by
      unfold Wire.opening
      have h0 : (Wire.dataAt L i k 0).length = 544 := hseg.2.2.2.1 k
      have h1 : (Wire.dataAt L i k 1).length = 192 := hseg.2.2.2.2.1 k
      have h2 : (Wire.dataAt L i k 2).length = 192 := hseg.2.2.2.2.2.1 k
      simp only [List.length_append, List.length_take, List.length_drop, h0, h1, h2]; decide
    have h64472 : (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i ++
        (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++ Wire.pad L i 2 307).length = 64472 := by
      have hhb : Wire.headerBytes.length = 16 := by decide
      have ho : (octets (root L i 0)).length = 32 := by simp [octets]
      have hs1 : (Online.Wire.semantic L i).length = 7992 := hseg.1
      have hs2 : (Wire.folding L i).length = 4912 := hseg.2.1
      have hp0 : (Wire.pad L i 0 347).length = 32 * 347 := Wire.padding L i 0 347 hseg.2.2.2.2.2.2.1
      have hp1 : (Wire.pad L i 1 347).length = 32 * 347 := Wire.padding L i 1 347 hseg.2.2.2.2.2.2.2.1
      have hp2 : (Wire.pad L i 2 307).length = 32 * 307 := Wire.padding L i 2 307 hseg.2.2.2.2.2.2.2.2.1
      simp only [List.length_append, hhb, ho, hs1, hs2, Wire.lengthOf _ 928 hop_len, hp0, hp1, hp2]
    have hcert_l : (Wire.certificate L i).length = 480 := hseg.2.2.1
    rw [show Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i ++
          (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++
          Wire.pad L i 2 307 ++ Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten =
        (Wire.headerBytes ++ octets (root L i 0) ++ Online.Wire.semantic L i ++ Wire.folding L i ++
          (List.ofFn (Wire.opening L i)).flatten ++ Wire.pad L i 0 347 ++ Wire.pad L i 1 347 ++
          Wire.pad L i 2 307) ++ (Wire.certificate L i ++ (List.ofFn (Wire.hintsAt L i)).flatten) by simp only [List.append_assoc]]
    rw [← h64472, List.drop_left' rfl, List.take_left' hcert_l]
  have hframe_wide_eq : ∀ (slot r n : ℕ) (hsl : slot < 245),
      operation st slot = .absorb r → Exchange.shape r = some ([], n) →
      Wire.frame L i slot 38 = Online.body req W L i r n := by
    intro slot r n hsl hop hsh_r
    have hact : slotActive st ⟨slot, hsl⟩ = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd ⟨slot, hsl⟩ hact
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, tag, n', hsh_r', ek, _⟩ := hsh
    rw [hsh_r] at hsh_r'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh_r')
    unfold Wire.frame
    have hfin : Fin.ofNat 245 slot = ⟨slot, hsl⟩ := Fin.ext (Nat.mod_eq_of_lt hsl)
    rw [hfin, ek]
    have h38 : ∀ d : Digest, (octets d ++ [(0 : UInt8), (160 + r).toUInt8] ++ [] ++ le32 n).length = 38 :=
      fun d => by simp [octets, le32]
    rw [List.drop_left' (h38 _)]
  intro r hr
  unfold Sequential.rows at hr
  simp only [List.mem_append, List.mem_range, List.mem_range'] at hr
  rcases hr with (hr28 | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · have hop : operation st (1 + 3 * r) = .absorb r := by
      unfold operation
      by_cases h27 : r = 27
      · subst h27; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; unfold tripleAt; rw [ite_eq_left (by omega)]; congr 1; omega
    have hmem_p : (⟨1 + 3 * r, by omega⟩ : Fin 245) ∈ producerSlotList st.scan := by
      unfold producerSlotList
      exact List.mem_append_left _ (List.mem_append_left _ (mem_producerPrefix_triple hr28))
    refine ⟨⟨1 + 3 * r, by omega⟩, hmem_p, hop, fun tag n hsh_r => ?_⟩
    have hrow := hsem_row r hr28 tag n hsh_r
    have hprops := shape_lt28_props hr28 hsh_r
    have htg1 : tag.length = 1 := hprops.1
    have hhdr5 : (tag ++ le32 n).length = 5 := by simp [htg1, le32]
    have hslice_hdr : slice x (recordOffset r) 5 = tag ++ le32 n := by
      have ht : slice x (recordOffset r) 5 = (slice x (recordOffset r) (5 + n)).take 5 := by
        unfold slice; rw [List.take_take, min_eq_left (by omega)]
      rw [ht, hrow, List.take_left' hhdr5]
    have hpieces : Sequential.pieces x claims r n = Online.body req W L i r n := by
      rw [pieces_le27 x claims (by omega)]
      have hd : slice x (recordOffset r + 5) n = (slice x (recordOffset r) (5 + n)).drop 5 := by
        unfold slice; rw [List.drop_take, List.drop_drop]; simp
      rw [hd, hrow, List.drop_left' hhdr5]
    have hn4 : 4 ∣ n ∧ (r = 4 → n = 32) := hprops.2.2
    have hbl : (Online.body req W L i r n).length = n :=
      honest_body_length pay valid H s i r n hn4.1 (by omega) hn4.2 (by omega)
    exact frameBytes_of_eq x claims r tag (Online.body req W L i r n) n hsh_r hpieces
      (fun _ => hslice_hdr) hbl (fun hne4 => by
        rw [ite_eq_right (by omega)]
        unfold Online.body
        rw [ite_eq_right hne4, ite_eq_right (by omega), ite_eq_right (by omega)]
        obtain ⟨m, rfl⟩ := hn4.1
        simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using hwok_words r m)
  · have hslot_30 : ∀ k < 6, ∃ (sl : Fin 245), sl ∈ producerSlotList st.scan ∧ operation st sl.val = .absorb (30 + k) := by
      intro k hk; unfold producerSlotList
      interval_cases k
      · exact ⟨⟨133, by decide⟩, List.mem_append_left _ (List.mem_append_left _ (by decide)), by unfold operation; simp⟩
      · exact ⟨⟨193, by decide⟩, List.mem_append_left _ (List.mem_append_left _ (by decide)), by unfold operation; simp [tripleAt]⟩
      · exact ⟨⟨196, by decide⟩, List.mem_append_left _ (List.mem_append_left _ (by decide)), by unfold operation; simp [foldAt]⟩
      · exact ⟨⟨200, by decide⟩, List.mem_append_left _ (List.mem_append_left _ (by decide)), by unfold operation; simp [foldAt]⟩
      · exact ⟨⟨204, by decide⟩, List.mem_append_left _ (List.mem_append_left _ (by decide)), by unfold operation; simp⟩
      · exact ⟨⟨221, by decide⟩, List.mem_append_right _ (by decide), by unfold operation; simp [tripleAt]⟩
    obtain ⟨sl, hsl_m, hop⟩ := hslot_30 k hk
    simp only [Nat.one_mul]
    refine ⟨sl, hsl_m, hop, fun tag n hsh_r => ?_⟩
    have hfl : Wire.folding L i =
        Online.body req W L i 30 1800 ++ Online.body req W L i 31 40 ++
        Online.body req W L i 32 240 ++ Online.body req W L i 33 272 ++
        Online.body req W L i 34 2560 := by
      unfold Wire.folding; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [hframe_wide_eq 133 30 1800 (by decide) (by unfold operation; simp) (by unfold Exchange.shape; simp),
          hframe_wide_eq 193 31 40 (by decide) (by unfold operation; simp [tripleAt]) (by unfold Exchange.shape; simp),
          hframe_wide_eq 196 32 240 (by decide) (by unfold operation; simp [foldAt]) (by unfold Exchange.shape; simp),
          hframe_wide_eq 200 33 272 (by decide) (by unfold operation; simp [foldAt]) (by unfold Exchange.shape; simp),
          hframe_wide_eq 204 34 2560 (by decide) (by unfold operation; simp) (by unfold Exchange.shape; simp)]
    have hl30 := honest_body_length pay valid H s i 30 1800 (by decide) (by decide) (by decide) (by decide)
    have hl31 := honest_body_length pay valid H s i 31 40 (by decide) (by decide) (by decide) (by decide)
    have hl32 := honest_body_length pay valid H s i 32 240 (by decide) (by decide) (by decide) (by decide)
    have hl33 := honest_body_length pay valid H s i 33 272 (by decide) (by decide) (by decide) (by decide)
    have hl34 := honest_body_length pay valid H s i 34 2560 (by decide) (by decide) (by decide) (by decide)
    have hsub_f : ∀ a len, 8040 ≤ a → a + len ≤ 8040 + 4912 →
        slice x a len = ((Wire.folding L i).drop (a - 8040)).take len := fun a len ha hle => by
      rw [← hfold_sl]; unfold slice; rw [List.drop_take, List.drop_drop, List.take_take, show 8040 + (a - 8040) = a by omega, min_eq_left (by omega)]
    interval_cases k
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hp : Sequential.pieces x claims 30 1800 = Online.body req W L i 30 1800 := by
        rw [pieces_30, hsub_f 8040 1800 (by decide) (by decide), hfl]; simp only [Nat.sub_self, List.drop_zero, List.append_assoc]
        exact List.take_left' hl30
      exact frameBytes_of_eq x claims 30 [] (Online.body req W L i 30 1800) 1800 hsh_orig hp
        (fun h => by omega) hl30 (fun _ => by rw [ite_eq_right (by decide)]; unfold Online.body; simp; exact hwok_words 30 450)
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hp : Sequential.pieces x claims 31 40 = Online.body req W L i 31 40 := by
        rw [pieces_31, hsub_f 9840 40 (by decide) (by decide), hfl]; simp only [List.append_assoc]
        rw [show 9840 - 8040 = 1800 by decide, List.drop_left' hl30, List.take_left' hl31]
      exact frameBytes_of_eq x claims 31 [] (Online.body req W L i 31 40) 40 hsh_orig hp
        (fun h => by omega) hl31 (fun _ => by
          rw [ite_eq_right (by decide)]
          unfold Online.body; simp only [show (31 : ℕ) ≠ 4 by decide, ↓reduceIte]
          refine ⟨by simp, fun m hm => ?_⟩
          unfold Payload.word
          have h0 : (List.replicate 40 (0 : UInt8))[4 * m]? = some 0 := by rw [List.getElem?_replicate, ite_eq_left (by omega)]
          have h1 : (List.replicate 40 (0 : UInt8))[4 * m + 1]? = some 0 := by rw [List.getElem?_replicate, ite_eq_left (by omega)]
          have h2 : (List.replicate 40 (0 : UInt8))[4 * m + 2]? = some 0 := by rw [List.getElem?_replicate, ite_eq_left (by omega)]
          have h3 : (List.replicate 40 (0 : UInt8))[4 * m + 3]? = some 0 := by rw [List.getElem?_replicate, ite_eq_left (by omega)]
          rw [h0, h1, h2, h3]; simp only [Option.getD_some]; decide)
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hp : Sequential.pieces x claims 32 240 = Online.body req W L i 32 240 := by
        rw [pieces_32, hsub_f 9880 240 (by decide) (by decide), hfl]
        have h1840 : (Online.body req W L i 30 1800 ++ Online.body req W L i 31 40).length = 1840 := by rw [List.length_append, hl30, hl31]
        simp only [List.append_assoc]
        rw [← List.append_assoc (Online.body req W L i 30 1800), show 9880 - 8040 = 1840 by decide, List.drop_left' h1840, List.take_left' hl32]
      exact frameBytes_of_eq x claims 32 [] (Online.body req W L i 32 240) 240 hsh_orig hp
        (fun h => by omega) hl32 (fun _ => by rw [ite_eq_right (by decide)]; unfold Online.body; simp; exact hwok_words 32 60)
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hp : Sequential.pieces x claims 33 272 = Online.body req W L i 33 272 := by
        rw [pieces_33, hsub_f 10120 272 (by decide) (by decide), hfl]
        have h2080 : (Online.body req W L i 30 1800 ++ Online.body req W L i 31 40 ++ Online.body req W L i 32 240).length = 2080 := by
          rw [List.length_append, List.length_append, hl30, hl31, hl32]
        rw [List.append_assoc _ (Online.body req W L i 33 272), show 10120 - 8040 = 2080 by decide, List.drop_left' h2080, List.take_left' hl33]
      exact frameBytes_of_eq x claims 33 [] (Online.body req W L i 33 272) 272 hsh_orig hp
        (fun h => by omega) hl33 (fun _ => by
          simp only [↓reduceIte]; unfold Online.body; simp
          rw [List.drop_left' (by simp [octets])]
          exact hwok_words 33 60)
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hp : Sequential.pieces x claims 34 2560 = Online.body req W L i 34 2560 := by
        rw [pieces_34, hsub_f 10392 2560 (by decide) (by decide), hfl]
        have h2352 : (Online.body req W L i 30 1800 ++ Online.body req W L i 31 40 ++ Online.body req W L i 32 240 ++ Online.body req W L i 33 272).length = 2352 := by
          rw [List.length_append, List.length_append, List.length_append, hl30, hl31, hl32, hl33]
        rw [show 10392 - 8040 = 2352 by decide, List.drop_left' h2352, List.take_of_length_le (le_of_eq hl34)]
      exact frameBytes_of_eq x claims 34 [] (Online.body req W L i 34 2560) 2560 hsh_orig hp
        (fun h => by omega) hl34 (fun _ => by rw [ite_eq_right (by decide)]; unfold Online.body; simp; exact hwok_words 34 640)
    · have hsh_orig := hsh_r; unfold Exchange.shape at hsh_r; simp at hsh_r; obtain ⟨rfl, rfl⟩ := hsh_r
      have hb35 : Online.body req W L i 35 0 = [] := by unfold Online.body Online.words; simp
      have hp : Sequential.pieces x claims 35 0 = Online.body req W L i 35 0 := by rw [pieces_35, hb35]
      exact frameBytes_of_eq x claims 35 [] (Online.body req W L i 35 0) 0 hsh_orig hp
        (fun h => by omega) (by rw [hb35]; rfl) (fun _ => by rw [ite_eq_right (by decide), hb35]; simp [wordsOK])
  · simp only [Nat.one_mul]
    have hop : operation st (224 + 3 * k) = .absorb (49 + k) := op_final_absorb st k
    have hmem_p : (⟨224 + 3 * k, by omega⟩ : Fin 245) ∈ producerSlotList st.scan := by
      unfold producerSlotList; apply List.mem_append_right; exact mem_producerSuffix_final hk
    refine ⟨⟨224 + 3 * k, by omega⟩, hmem_p, hop, fun tag n hsh_r => ?_⟩
    have htg : tag = [] ∧ n = 80 := shape_final_eq hk hsh_r
    obtain ⟨rfl, rfl⟩ := htg
    have hl80 := honest_body_length pay valid H s i (49 + k) 80 (by decide) (by omega) (by omega) (by omega)
    have hp : Sequential.pieces x claims (49 + k) 80 = Online.body req W L i (49 + k) 80 := by
      cases k with
      | zero => exact pieces_49 x claims 80
      | succ k' =>
        rw [pieces_cert x claims (by omega)]
        have hsub_c : slice x (64472 + 80 * k') 80 = ((Wire.certificate L i).drop (80 * k')).take 80 := by
          rw [← hcert_sl]; unfold slice; rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]
        rw [hsub_c]
        have hflat_c : Wire.certificate L i = (List.ofFn fun m : Fin 6 => Online.body req W L i (50 + m.val) 80).flatten := by
          unfold Wire.certificate
          have hrg : List.range 6 = (List.finRange 6).map Fin.val := by decide
          rw [hrg, List.flatMap_map, List.flatMap_def]
          congr 1; apply List.ext_getElem
          · simp
          · intro m hm1 _; simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
            exact hframe_wide_eq (227 + 3 * m) (50 + m) 80 (by simp at hm1; omega)
              (by simpa only [show 227 + 3 * m = 224 + 3 * (m + 1) by omega, show 50 + m = 49 + (m + 1) by omega] using op_final_absorb st (m + 1))
              (shape_cert_eq (by simp at hm1; omega))
        rw [hflat_c]
        have hcut := cut_ofFn (fun m : Fin 6 => Online.body req W L i (50 + m.val) 80) 80
          (fun m => honest_body_length pay valid H s i (50 + m.val) 80 (by decide) (by omega) (by omega) (by omega))
          ⟨k', by omega⟩
        rw [Nat.mul_comm 80 k']
        simpa [show 49 + (k' + 1) = 50 + k' by omega] using hcut
    exact frameBytes_of_eq x claims (49 + k) [] (Online.body req W L i (49 + k) 80) 80 hsh_r hp
      (fun h => by omega) hl80 (fun _ => by
        rw [ite_eq_right (by omega)]; unfold Online.body
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hwok_words (49 + k) 20)


end V2.Complete9.HonestNK
