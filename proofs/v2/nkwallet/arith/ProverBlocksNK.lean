import nkwallet.arith.ProverLeafNK
import nkmodel.Degree
import Semantic9

/-!
# V2-PIN-8 Prover Constants, Inactive Weights, and Split-Key Schedule Refinement (`ProverBlocksNK`)

Ports the prover-relevant sections of `nkrefine/VerifierBlocksNK.lean` to
`AspisV2ProverPin8` (`4c82b27d`) over `Semantic9`:
1. `pin8DomainTagBytes`, `pin8_domain_tag_bytes`, `pin8_auth_domain_*`, `pin8_owner_tweak_*`.
2. `s2_inactive_groups_nk_exact` (`809` inactive rows) and `s2_inactive_masks_nk_exact`.
3. `add_schedule_lanes_24_nk_refines` and `semantic_packed_24_nk_refines` (split-key
   Blocks 0, 3, 25, and 26 matching `Payment.paymentNK`).
-/

noncomputable section
namespace V2.NKWallet.Arith.ProverBlocks

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term V2.NKWallet.Arith.ProverLeaf
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-! ## 1. Exact V2-PIN-8 Verifier Constants and Cross-Crate Binding -/

/-- Exact 27-byte ASCII transcript domain tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`. -/
def pin8DomainTagBytes : List UInt8 :=
  [118, 50, 45, 102, 53, 104, 45, 97, 50, 116, 45, 103, 97, 102, 102, 45,
   98, 50, 49, 45, 113, 50, 49, 45, 110, 107, 49]

theorem pin8_domain_tag_bytes :
    V2.ProverRefine2.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val =
      pin8DomainTagBytes := by
  simp only [AspisV2ProverPin8.f5w24_format.DOMAIN_TAG, Array.val_to_slice,
    Array.make_val, V2.ProverRefine2.bytes, pin8DomainTagBytes]
  decide

theorem pin8_auth_domain_val :
    AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val = 0x41530009 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN
  decide

theorem pin8_owner_tweak_val :
    AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK.val = 0x41531007 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK
  decide

theorem pin8_auth_domain_canon :
    CanonM31 AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN := by
  unfold CanonM31 AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN V2.Sound.p
  decide

theorem pin8_owner_tweak_canon :
    CanonM31 AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK := by
  unfold CanonM31 AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK V2.Sound.p
  decide

theorem pin8_auth_domain_cast :
    algebraMap M F (absM31 AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN) =
      algebraMap M F V2Model.NK.authDomain := by
  apply congrArg (algebraMap M F)
  unfold absM31 V2Model.NK.authDomain
  rw [pin8_auth_domain_val]
  rfl

theorem pin8_owner_tweak_cast :
    algebraMap M F (absM31 AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK) =
      algebraMap M F V2Model.NK.ownerTweak := by
  apply congrArg (algebraMap M F)
  unfold absM31 V2Model.NK.ownerTweak
  rw [pin8_owner_tweak_val]
  rfl

/-! ## 2. Inactive-Row Weight Accumulation (`809` inactive rows, `inactiveNK`) -/

/-- The 12 inactive-group membership table for `(u, v) ∈ Fin 4 × Fin 4` in V2-PIN-8
(`809` inactive rows, activating coefficient indices `0` and `752`). -/
def inactGroupHasNK (g : ℕ) (u v : Fin 4) : Bool :=
  match v.val, u.val with
  | 0, 0 => g == 1 || g == 3 || g == 4 || g == 5 || g == 6 || g == 7 || g == 11
  | 1, 2 => g == 1 || g == 3 || g == 4 || g == 5 || g == 6 || g == 7
  | 1, 3 => g == 2 || g == 4 || g == 5 || g == 6 || g == 7
  | 2, 0 => g == 4 || g == 5 || g == 6 || g == 7 || g == 10
  | 3, 1 => g == 4 || g == 5 || g == 6 || g == 7 || g == 9
  | 3, 2 => g == 1 || g == 2 || g == 3 || g == 4 || g == 7 || g == 8 || g == 9 || g == 11
  | 3, 3 => g == 0 || g == 1 || g == 2 || g == 6 || g == 7 || g == 8 || g == 9 || g == 10 || g == 11
  | _, _ => g == 4 || g == 5 || g == 6 || g == 7

def s2GroupNatNK (t : ℕ) : ℕ :=
  (AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.val[t]?.getD 0#u8).val

theorem s2_inactive_groups_nk_lt : ∀ t : Fin 64, s2GroupNatNK t.val < 12 := by
  unfold s2GroupNatNK AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS
  decide

theorem s2_inactive_groups_nk_exact :
    ∀ (t : Fin 64) (u v : Fin 4),
      Payment.inactiveNK (16 * t.val + 4 * v.val + u.val) =
        inactGroupHasNK (s2GroupNatNK t.val) u v := by
  unfold s2GroupNatNK AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS
    inactGroupHasNK Payment.inactiveNK V2.ZK5.Concrete.inactive V2.ZK5.Concrete.active
    V2.ZK.Concrete.row
  decide


def s2MaskNatNK (g : ℕ) : ℕ :=
  (AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val[g]?.getD 0#u16).val

theorem s2_inactive_masks_nk_exact :
    ∀ (g : Fin 12) (u v : Fin 4),
      (s2MaskNatNK g.val).testBit (4 * v.val + u.val) = inactGroupHasNK g.val u v := by
  unfold s2MaskNatNK AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS inactGroupHasNK
  decide

/-! ## 3. Split-Key Schedule and Semantic Packing (Blocks 0 and 3) -/

/-- Exact schedule-lane sum for the V2-PIN-8 split-key circuit (`initialNK` and `chunkNK`). -/
def schedLaneNK (s : Payment.Statement) (x : Fin 10 → F) (z : Payment.State) (lane : ℕ) : F :=
  (if lane < 24 then ∑ r : Fin 1024, if r.val ≠ 1017 ∧ r.val % 16 = 0 then
    Payment.selector x r.val * Payment.initialNK s (r.val / 16) z lane else 0 else 0) +
  (if 24 ≤ lane ∧ lane < 48 then ∑ r : Fin 1024, if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧
    Payment.chunkNK s (r.val / 16) ≤ lane - 24 then
    Payment.selector x r.val * (z (lane - 24) - algebraMap M F (Payment.domainWordB3 s (r.val / 16) (lane - 24))) else 0 else 0)

/-- Delta between `schedLaneNK` and PIN-7 `schedLane`: differs ONLY at row 0 (Block 0 init),
row 48 (Block 3 init), and row 60 (Block 3 chunk). -/
def schedDeltaNK (x : Fin 10 → F) (z : Payment.State) (lane : ℕ) : F :=
  let h0 := Payment.blockSelector x 0
  let h3 := Payment.blockSelector x 3
  let l0 := Payment.localSelector x 0
  let l12 := Payment.localSelector x 12
  if lane < 24 then
    h0 * l0 * (
      (if 10 ≤ lane ∧ lane < 20 then
        -(z lane - (if lane = 14 then (0x41530001 : F) else if lane = 15 then (10 : F) else 0))
       else if lane = 23 then -(algebraMap M F V2Model.NK.ownerTweak) else 0)) +
    h3 * l0 * (
      if lane = 14 then -(algebraMap M F V2Model.NK.authDomain)
      else if lane = 15 then -(10 : F) else 0)
  else if 24 ≤ lane ∧ lane < 34 then
    -(h3 * l12 * z (lane - 24))
  else 0

private theorem initialNK_eq_initialD1_of_ne (s : Payment.Statement) (b : ℕ) (z : Payment.State)
    (i : ℕ) (hb0 : b ≠ 0) (hb3 : b ≠ 3) :
    Payment.initialNK s b z i = Payment.initialD1 s b z i := by
  unfold Payment.initialNK Payment.initialD1 Payment.fixedNK Payment.fixedD1
    Payment.suffixB3 Payment.outputBit
  simp only [hb0, hb3, ↓reduceIte, false_or]
  by_cases hn : Payment.node b
  · simp only [hn, ↓reduceIte]
    by_cases h4 : b = 4
    · subst h4
      by_cases h10 : 10 ≤ i ∧ i < 20
      · simp [h10]
      · by_cases h22 : i = 22
        · simp [h10, h22]
        · by_cases h23 : i = 23
          · subst h23
            simp [map_ofNat]
          · simp [h10, h22, h23]
    · by_cases h33 : b = 33
      · subst h33
        cases ht : s.transfer <;>
        · by_cases h10 : 10 ≤ i ∧ i < 20
          · simp [h10, ht, show i ≠ 22 by omega, show i ≠ 23 by omega]
          · by_cases h22 : i = 22
            · simp [h10, h22, ht]
            · by_cases h23 : i = 23
              · subst h23
                simp [ht, map_ofNat]
              · simp [h10, h22, h23]
      · by_cases h10 : 10 ≤ i ∧ i < 20
        · simp [h4, h33, h10]
        · by_cases h23 : i = 23
          · subst h23
            simp [h4, h33, map_ofNat]
          · simp [h4, h33, h10, h23]
  · simp [hn]

private theorem chunkNK_eq_chunk_of_ne (s : Payment.Statement) (b : ℕ) (hb3 : b ≠ 3) :
    Payment.chunkNK s b = Payment.chunk s b := by
  unfold Payment.chunkNK Payment.chunk Payment.fixedNK Payment.fixed
  have hiff : (s.transfer = false ∧ (b = 27 ∨ b = 28 ∨ b = 32) ∨ b = 29 ∨ b = 32) ↔
      (b = 29 ∨ b = 32 ∨ s.transfer = false ∧ (b = 27 ∨ b = 28)) := by tauto
  simp only [hb3, false_or, hiff]

private theorem domainWordB3_eq_domainWord (s : Payment.Statement) (b i : ℕ) :
    Payment.domainWordB3 s b i = Payment.domainWord s b i := by
  unfold Payment.domainWordB3 Payment.domainWord
  rfl

private theorem schedLaneNK_eq_add_delta (s : Payment.Statement) (x : Fin 10 → F)
    (z : Payment.State) (lane : ℕ) :
    schedLaneNK s x z lane = schedLane s x z lane + schedDeltaNK x z lane := by
  unfold schedLaneNK schedLane schedDeltaNK
  have hsel0 : Payment.selector x 0 = Payment.blockSelector x 0 * Payment.localSelector x 0 := by
    rw [selector_eq_mul]
  have hsel48 : Payment.selector x 48 = Payment.blockSelector x 3 * Payment.localSelector x 0 := by
    rw [selector_eq_mul]
  have hsel60 : Payment.selector x 60 = Payment.blockSelector x 3 * Payment.localSelector x 12 := by
    rw [selector_eq_mul]
  by_cases h24 : lane < 24
  · simp only [h24, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega, add_zero]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    have hdiff : ∀ r : Fin 1024,
        (if r.val ≠ 1017 ∧ r.val % 16 = 0 then Payment.selector x r.val * Payment.initialNK s (r.val / 16) z lane else 0) -
        (if r.val ≠ 1017 ∧ r.val % 16 = 0 then Payment.selector x r.val * Payment.initialD1 s (r.val / 16) z lane else 0) =
        (if r.val = 0 then Payment.selector x 0 * (Payment.initialNK s 0 z lane - Payment.initialD1 s 0 z lane) else 0) +
        (if r.val = 48 then Payment.selector x 48 * (Payment.initialNK s 3 z lane - Payment.initialD1 s 3 z lane) else 0) := by
      intro r
      by_cases hr0 : r.val = 0
      · simp only [hr0, ne_eq, OfNat.zero_ne_ofNat, not_false_eq_true, Nat.zero_mod, and_self,
          ↓reduceIte, Nat.zero_div, add_zero]; ring
      · by_cases hr48 : r.val = 48
        · simp only [hr48, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte,
            show (48 : ℕ) ≠ 1017 by decide, show (48 : ℕ) % 16 = 0 by decide, and_self,
            show (48 : ℕ) / 16 = 3 by decide, zero_add]; ring
        · simp only [hr0, hr48, ↓reduceIte, add_zero]
          by_cases hm : r.val ≠ 1017 ∧ r.val % 16 = 0
          · have hb0 : r.val / 16 ≠ 0 := by omega
            have hb3 : r.val / 16 ≠ 3 := by omega
            simp only [hm, ↓reduceIte, initialNK_eq_initialD1_of_ne s (r.val / 16) z lane hb0 hb3, sub_self]
          · simp [hm]
    simp_rw [hdiff, Finset.sum_add_distrib]
    have hs0 : (∑ r : Fin 1024, if r.val = 0 then Payment.selector x 0 * (Payment.initialNK s 0 z lane - Payment.initialD1 s 0 z lane) else 0) =
        Payment.selector x 0 * (Payment.initialNK s 0 z lane - Payment.initialD1 s 0 z lane) := by
      rw [Finset.sum_eq_single (0 : Fin 1024)]
      · simp
      · intro r _ hr; simp [show r.val ≠ 0 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs48 : (∑ r : Fin 1024, if r.val = 48 then Payment.selector x 48 * (Payment.initialNK s 3 z lane - Payment.initialD1 s 3 z lane) else 0) =
        Payment.selector x 48 * (Payment.initialNK s 3 z lane - Payment.initialD1 s 3 z lane) := by
      rw [Finset.sum_eq_single (⟨48, by decide⟩ : Fin 1024)]
      · simp
      · intro r _ hr; simp [show r.val ≠ 48 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs0, hs48, hsel0, hsel48]
    have h0_eq : Payment.initialNK s 0 z lane - Payment.initialD1 s 0 z lane =
        if 10 ≤ lane ∧ lane < 20 then
          -(z lane - (if lane = 14 then (0x41530001 : F) else if lane = 15 then (10 : F) else 0))
        else if lane = 23 then -(algebraMap M F V2Model.NK.ownerTweak) else 0 := by
      unfold Payment.initialNK Payment.initialD1 Payment.node Payment.fixedD1 Payment.note
      simp only [show ¬ (4 ≤ (0 : ℕ) ∧ (0 : ℕ) < 25 ∨ 33 ≤ (0 : ℕ) ∧ (0 : ℕ) < 57) by decide,
        ↓reduceIte, or_true, true_or]
      by_cases h10 : 10 ≤ lane ∧ lane < 20
      · simp [h10]
      · by_cases h23 : lane = 23
        · subst h23; simp
        · simp only [h10, h23, show lane ≠ 14 by omega, show lane ≠ 15 by omega, ↓reduceIte,
            map_zero, sub_zero, sub_self]
    have h3_eq : Payment.initialNK s 3 z lane - Payment.initialD1 s 3 z lane =
        if lane = 14 then -(algebraMap M F V2Model.NK.authDomain)
        else if lane = 15 then -(10 : F) else 0 := by
      unfold Payment.initialNK Payment.initialD1 Payment.node Payment.fixedNK Payment.fixedD1 Payment.note
      simp only [show ¬ (4 ≤ (3 : ℕ) ∧ (3 : ℕ) < 25 ∨ 33 ≤ (3 : ℕ) ∧ (3 : ℕ) < 57) by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 25 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 30 by decide, show (3 : ℕ) ≠ 27 by decide,
        ↓reduceIte, or_true, true_or, false_or, and_false, or_false]
      by_cases h14 : lane = 14
      · subst h14; simp
      · by_cases h15 : lane = 15
        · subst h15; simp
        · simp [h14, h15]
    rw [h0_eq, h3_eq]
  · by_cases h48 : lane < 48
    · have h24_48 : 24 ≤ lane ∧ lane < 48 := ⟨by omega, h48⟩
      simp only [h24, h24_48.1, h24_48.2, and_self, ↓reduceIte, zero_add]
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      have hdiff : ∀ r : Fin 1024,
          (if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunkNK s (r.val / 16) ≤ lane - 24 then
            Payment.selector x r.val * (z (lane - 24) - algebraMap M F (Payment.domainWordB3 s (r.val / 16) (lane - 24))) else 0) -
          (if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24 then
            Payment.selector x r.val * (z (lane - 24) - algebraMap M F (Payment.domainWord s (r.val / 16) (lane - 24))) else 0) =
          if r.val = 60 then
            if lane < 34 then -(Payment.selector x 60 * z (lane - 24)) else 0
          else 0 := by
        intro r
        rw [domainWordB3_eq_domainWord]
        by_cases hr60 : r.val = 60
        · simp only [hr60, ↓reduceIte, show (60 : ℕ) / 16 = 3 by decide,
            show (60 : ℕ) % 16 = 12 by decide, show (3 : ℕ) < 57 by decide, true_and]
          have hcNK : Payment.chunkNK s 3 = 10 := by
            unfold Payment.chunkNK Payment.fixedNK Payment.node; simp
          have hcD1 : Payment.chunk s 3 = 0 := by
            unfold Payment.chunk Payment.fixed; simp
          have hdw3 : Payment.domainWord s 3 (lane - 24) = 0 := by
            unfold Payment.domainWord; simp
          rw [hcNK, hcD1, hdw3, map_zero, sub_zero]
          by_cases h34 : lane < 34
          · simp [h34, show ¬ (10 ≤ lane - 24) by omega]
          · simp [h34, show 10 ≤ lane - 24 by omega]
        · simp only [hr60, ↓reduceIte]
          by_cases hm : r.val / 16 < 57 ∧ r.val % 16 = 12
          · have hb3 : r.val / 16 ≠ 3 := by omega
            rw [chunkNK_eq_chunk_of_ne s (r.val / 16) hb3, sub_self]
          · have h1 : ¬ (r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunkNK s (r.val / 16) ≤ lane - 24) :=
              fun h => hm ⟨h.1, h.2.1⟩
            have h2 : ¬ (r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24) :=
              fun h => hm ⟨h.1, h.2.1⟩
            simp [h1, h2]
      simp_rw [hdiff]
      rw [Finset.sum_eq_single (⟨60, by decide⟩ : Fin 1024)]
      · simp only [hsel60]
        by_cases h34 : lane < 34
        · simp [h34, show 24 ≤ lane ∧ lane < 34 by omega]
        · simp [h34, show ¬ (24 ≤ lane ∧ lane < 34) by omega]
      · intro r _ hr; simp [show r.val ≠ 60 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [h24, show ¬ (24 ≤ lane ∧ lane < 48) by omega, show ¬ (24 ≤ lane ∧ lane < 34) by omega]

private theorem paymentNK_eq_paymentD1_add_delta (s : Payment.Statement) (x : Fin 10 → F)
    (zf yf xf : Payment.State) (lane : ℕ) (hl : lane < 96) :
    (∑ r : Fin 1024, Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane) =
      (∑ r : Fin 1024, Payment.selector x r.val * Payment.Pin3.payment s r.val zf yf xf lane) +
        schedDeltaNK x zf lane := by
  have hsched := schedLaneNK_eq_add_delta s x zf lane
  rw [← sub_eq_iff_eq_add'] at hsched
  rw [← hsched, ← sub_eq_iff_eq_add']
  unfold schedLaneNK schedLane
  simp only [← Finset.sum_sub_distrib]
  by_cases h24 : lane < 24
  · simp only [h24, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega, add_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _
    change Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane -
      Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane = _
    unfold Payment.paymentNK Payment.paymentD1
    simp only [h24, ↓reduceIte]
    by_cases h1017 : r.val = 1017
    · have hocc : Payment.occB3 zf lane = Payment.occupancyB3 zf lane := rfl
      simp [h1017, hocc]
    · by_cases hm : r.val % 16 = 0 <;> simp [h1017, hm]
  · by_cases h48 : lane < 48
    · have h24_48 : 24 ≤ lane ∧ lane < 48 := ⟨by omega, h48⟩
      simp only [h24, h24_48.1, h24_48.2, and_self, ↓reduceIte, zero_add]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      change Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane -
        Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane = _
      unfold Payment.paymentNK Payment.paymentD1
      simp only [h24, h48, ↓reduceIte]
      by_cases hp : 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1
      · have hnot : ¬ (r.val / 16 < 57) := by omega
        simp [hp, hnot]
      · by_cases h1 : r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunkNK s (r.val / 16) ≤ lane - 24 <;>
          by_cases h2 : r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24 <;>
          simp [hp, h1, h2]
    · simp only [h24, show ¬ (24 ≤ lane ∧ lane < 48) by omega, ↓reduceIte, add_zero, sub_self]
      apply Finset.sum_eq_zero; intro r _
      change Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane -
        Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane = 0
      unfold Payment.paymentNK Payment.paymentD1
      simp only [h24, h48, ↓reduceIte]
      split_ifs <;> ring

private theorem pack_base4_range_ok_nk (z : Array AspisV2Prover.aspis_core.field.quintic.Quintic 24#usize)
    (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (st e : Usize) (hse : e.val = st.val + 4) (he : e.val ≤ 24) :
    ∃ s q,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice AspisV2Prover.aspis_core.field.quintic.Quintic))
        z { start := st, «end» := e } = Result.ok s ∧
      AspisV2Prover.aspis_core.field.quintic.pack_base4 s = Result.ok q ∧ CanonF q ∧
      absF q = zf st.val + (AdjoinRoot.root V2.Sound.quintic) * zf (st.val + 1) +
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 * zf (st.val + 2) +
        (AdjoinRoot.root V2.Sound.quintic) ^ 3 * zf (st.val + 3) := by
  obtain ⟨s, es, hs_val⟩ := array_range_ok z st e (by omega) he
  have hs_idx : ∀ j : Usize, j.val < 4 → ∃ q, Slice.index_usize s j = Result.ok q ∧
      CanonF q ∧ absF q = zf (st.val + j.val) := by
    intro j hj
    obtain ⟨q, hq, cq, vq⟩ := hz (st.val + j.val) (by omega)
    have hget : s.val[j.val]? = some q := by
      rw [hs_val, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; exact hq
    exact ⟨q, slice_index_of_getElem? s j hget, cq, vq⟩
  obtain ⟨q0, h0, c0, v0⟩ := hs_idx 0#usize (by decide)
  obtain ⟨q1, h1, c1, v1⟩ := hs_idx 1#usize (by decide)
  obtain ⟨q2, h2, c2, v2⟩ := hs_idx 2#usize (by decide)
  obtain ⟨q3, h3, c3, v3⟩ := hs_idx 3#usize (by decide)
  obtain ⟨q, eq, cq, vq⟩ := pack_base4_refines s q0 q1 q2 q3 h0 h1 h2 h3 c0 c1 c2 c3
  exact ⟨s, q, es, eq, cq, by
    rw [vq, v0, v1, v2, v3]
    simp only [UScalar.ofNatCore_val_eq, add_zero]⟩

private noncomputable def schedH (x : Fin 10 → F) (b : ℕ) : F :=
  Payment.blockSelector x b

private noncomputable def schedNodesV (x : Fin 10 → F) : F :=
  (∑ j : Fin 64, if 4 ≤ j.val ∧ j.val < 25 then schedH x j.val else 0) +
  (∑ j : Fin 64, if 33 ≤ j.val ∧ j.val < 57 then schedH x j.val else 0)

private noncomputable def schedTFirstV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  if s.transfer then schedH x 27 else 0

private noncomputable def schedFixedV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  if s.transfer then 0 else schedH x 27 + schedH x 28 + schedH x 32

private noncomputable def schedRecSaltBlkV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  if s.transfer then schedH x 32 else 0

private noncomputable def schedFullInitV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 *
    (schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x)

private noncomputable def schedOwnerInitV (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 * schedH x 0

private noncomputable def schedNodeInitV (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 * schedNodesV x

private noncomputable def schedInLeafV (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 * schedH x 4

private noncomputable def schedOutLeafV (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 * schedH x 33

private noncomputable def schedPairLeafV (x : Fin 10 → F) : F :=
  schedInLeafV x + schedOutLeafV x

private noncomputable def schedRightV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  if s.transfer then schedFullInitV s x else schedFullInitV s x + schedOutLeafV x

private noncomputable def schedOutLeafOccV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  if s.transfer then schedOutLeafV x else 0

private noncomputable def schedFullNodeV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedFullInitV s x + schedNodeInitV x + schedOwnerInitV x

private noncomputable def schedNoteFirstV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedH x 1 + schedH x 30 + schedTFirstV s x

private noncomputable def schedLow0DomV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 *
    (schedH x 3 * algebraMap M F V2Model.NK.authDomain +
      schedNoteFirstV s x * (0x41530003 : F) + schedH x 25 * (0x41530002 : F))

private noncomputable def schedLow0LenV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 0 * (schedH x 3 * 10 + schedNoteFirstV s x * 22 + schedH x 25 * 20)

private noncomputable def schedLane22AdjV (s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State) : F :=
  schedInLeafV x * zf 22 + schedOutLeafOccV s x

private noncomputable def schedLane23TweakV (x : Fin 10 → F) : F :=
  schedNodeInitV x * (0x41531005 : F) + schedPairLeafV x +
    schedOwnerInitV x * algebraMap M F V2Model.NK.ownerTweak

private noncomputable def schedB0V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedFixedV s x + schedH x 29 + schedRecSaltBlkV s x

private noncomputable def schedB6V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedB0V s x + schedH x 26

private noncomputable def schedB8V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedB6V s x + (schedH x 2 + schedH x 31 + (if s.transfer then schedH x 28 else 0))

private noncomputable def schedB10V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedB8V s x + (schedH x 0 + schedH x 3 + schedNodesV x)

private noncomputable def schedB14V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  schedB10V s x + (schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x)

private noncomputable def schedS0V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 * schedB0V s x

private noncomputable def schedS1V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 * schedB6V s x

private noncomputable def schedS2V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 * schedB8V s x

private noncomputable def schedS3V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 * schedB10V s x

private noncomputable def schedS4V (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 * schedB14V s x

private noncomputable def schedLow12SaltV (s : Payment.Statement) (x : Fin 10 → F) : F :=
  Payment.localSelector x 12 *
    (schedH x 29 * (0x41530007 : F) + schedRecSaltBlkV s x * (0x41530008 : F))

private theorem sched_sum16 (x : Fin 10 → F) (l0 : Fin 16) (g : ℕ → F) :
    (∑ r : Fin 1024, if r.val % 16 = l0.val then
      Payment.selector x r.val * g (r.val / 16) else 0) =
    Payment.localSelector x l0.val * ∑ b : Fin 64, schedH x b.val * g b.val := by
  let e : Fin 64 × Fin 16 ≃ Fin 1024 := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single l0]
  · have he : (e (b, l0)).val = 16 * b.val + l0.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    have hm : (e (b, l0)).val % 16 = l0.val := by rw [he]; omega
    rw [ite_eq_left hm, selector_eq_mul, he,
      show (16 * b.val + l0.val) / 16 = b.val by omega,
      show (16 * b.val + l0.val) % 16 = l0.val by omega]
    dsimp only [schedH]; ring
  · intro l _ hne
    have he : (e (b, l)).val = 16 * b.val + l.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    rw [ite_eq_right (by rw [he]; have : l.val ≠ l0.val := fun h => hne (Fin.ext h); omega)]
  · intro h; exact absurd (Finset.mem_univ l0) h

private theorem sched_nodes_sum (x : Fin 10 → F) :
    (∑ b : Fin 64, if Payment.node b.val then schedH x b.val else 0) = schedNodesV x := by
  dsimp only [schedNodesV]; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  unfold Payment.node
  by_cases h1 : 4 ≤ b.val ∧ b.val < 25
  · have h2 : ¬ (33 ≤ b.val ∧ b.val < 57) := by omega
    simp [h1, h2]
  · by_cases h2 : 33 ≤ b.val ∧ b.val < 57 <;> simp [h1, h2]

private theorem sched_pt (x : Fin 10 → F) (k : ℕ) (hk : k < 64) :
    (∑ b : Fin 64, if b.val = k then schedH x b.val else 0) = schedH x k := by
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 64)]
  · simp
  · intro b _ hb; simp [show b.val ≠ k from fun h => hb (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem schedLaneNK_init_closed (s : Payment.Statement) (x : Fin 10 → F)
    (zf : Payment.State) (lane : ℕ) (hl : lane < 24) :
    schedLaneNK s x zf lane =
      if lane < 10 then schedFullNodeV s x * zf lane
      else if lane < 20 then
        schedRightV s x * zf lane -
          (if lane = 14 then schedLow0DomV s x else if lane = 15 then schedLow0LenV s x else 0)
      else schedFullNodeV s x * zf lane -
        (if lane = 22 then schedLane22AdjV s x zf else if lane = 23 then schedLane23TweakV x else 0) := by
  unfold schedLaneNK
  simp only [hl, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega, add_zero]
  have h1017 : ∀ r : Fin 1024, (r.val ≠ 1017 ∧ r.val % 16 = 0) ↔ r.val % 16 = 0 := by
    intro r; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  simp_rw [h1017]
  have h0s := sched_sum16 x 0 (fun b => Payment.initialNK s b zf lane)
  simp only [Fin.val_zero] at h0s
  rw [h0s]
  have hclass : ∀ b : Fin 64, schedH x b.val * Payment.initialNK s b.val zf lane =
      (if b.val = 0 then schedH x b.val * (if 10 ≤ lane ∧ lane < 20 then 0 else zf lane - (if lane = 23 then algebraMap M F V2Model.NK.ownerTweak else 0)) else 0) +
      (if Payment.node b.val then schedH x b.val * (
        if (10 ≤ lane ∧ lane < 20 ∧ ¬(b.val = 33 ∧ s.transfer = false)) ∨ (b.val = 4 ∧ lane = 22) then 0
        else zf lane - algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) lane)) else 0) +
      (if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) ∨
          (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32)) then
        schedH x b.val * (zf lane - (if lane = 14 then
            (if b.val = 3 then algebraMap M F V2Model.NK.authDomain
             else if b.val = 25 then (0x41530002 : F)
             else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (0x41530003 : F)
             else 0)
          else if lane = 15 then
            (if b.val = 3 then (10 : F)
             else if b.val = 25 then (20 : F)
             else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (22 : F)
             else 0)
          else 0)) else 0) := by
    intro b
    unfold Payment.initialNK Payment.fixedNK Payment.note
    by_cases hb0 : b.val = 0
    · have hn0 : ¬ Payment.node 0 := by unfold Payment.node; decide
      simp only [hb0, hn0, ↓reduceIte, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 25 by decide, show (0 : ℕ) ≠ 30 by decide, show (0 : ℕ) ≠ 27 by decide,
        show (0 : ℕ) ≠ 28 by decide, show (0 : ℕ) ≠ 32 by decide, and_false, or_false, add_zero]
      by_cases h10 : 10 ≤ lane ∧ lane < 20
      · simp [h10]
      · by_cases h23 : lane = 23 <;> simp [h10, h23]
    · by_cases hn : Payment.node b.val
      · have hnot : ¬ (b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
            (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))) := by
          unfold Payment.node at hn; omega
        simp [hb0, hn, hnot]
      · simp only [hb0, hn, ↓reduceIte, zero_add]
        have hcond : ((s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32)) ∨
            (b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27)) ∨ b.val = 3 ∨ b.val = 25) ↔
            (b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))) := by
          tauto
        by_cases hc : b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
            (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
        · simp only [hc, hcond.mpr hc, ↓reduceIte]
          by_cases h14 : lane = 14
          · subst h14; simp only [↓reduceIte]; split_ifs <;> simp [map_ofNat]
          · by_cases h15 : lane = 15
            · subst h15; simp only [h14, ↓reduceIte]; split_ifs <;> simp [map_ofNat]
            · simp only [h14, h15, ↓reduceIte, map_zero]
        · simp only [hc, mt hcond.mp hc, ↓reduceIte, mul_zero]
  simp_rw [hclass, Finset.sum_add_distrib]
  have hfull_sum : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
        (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
        then schedH x b.val else 0) =
      schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x := by
    cases ht : s.transfer
    · dsimp only [schedTFirstV, schedFixedV]; simp only [ht, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 25 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 27 (by decide), ← sched_pt x 28 (by decide), ← sched_pt x 32 (by decide)]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3
      · subst h3'; simp
      by_cases h1' : bv = 1
      · subst h1'; simp
      by_cases h25' : bv = 25
      · subst h25'; simp
      by_cases h30' : bv = 30
      · subst h30'; simp
      by_cases h27' : bv = 27
      · subst h27'; simp
      by_cases h28' : bv = 28
      · subst h28'; simp
      by_cases h32' : bv = 32
      · subst h32'; simp
      simp [h3', h1', h25', h30', h27', h28', h32']
    · dsimp only [schedTFirstV, schedFixedV]; simp only [ht, ↓reduceIte, add_zero]
      rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 25 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 27 (by decide)]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3
      · subst h3'; simp
      by_cases h1' : bv = 1
      · subst h1'; simp
      by_cases h25' : bv = 25
      · subst h25'; simp
      by_cases h30' : bv = 30
      · subst h30'; simp
      by_cases h27' : bv = 27
      · subst h27'; simp
      simp [h3', h1', h25', h30', h27']
  have hdom_sum : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
        (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
        then schedH x b.val * (if b.val = 3 then algebraMap M F V2Model.NK.authDomain
          else if b.val = 25 then (0x41530002 : F)
          else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (0x41530003 : F)
          else 0) else 0) =
      schedH x 3 * algebraMap M F V2Model.NK.authDomain +
        schedNoteFirstV s x * (0x41530003 : F) + schedH x 25 * (0x41530002 : F) := by
    cases ht : s.transfer <;> dsimp only [schedNoteFirstV, schedTFirstV] <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, add_zero]
    · rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 25 (by decide)]
      simp only [Finset.sum_mul, _root_.add_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3; · subst h3'; simp
      by_cases h1' : bv = 1; · subst h1'; simp
      by_cases h25' : bv = 25; · subst h25'; simp
      by_cases h30' : bv = 30; · subst h30'; simp
      simp [h3', h1', h25', h30']
    · rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 27 (by decide), ← sched_pt x 25 (by decide)]
      simp only [Finset.sum_mul, _root_.add_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3; · subst h3'; simp
      by_cases h1' : bv = 1; · subst h1'; simp
      by_cases h25' : bv = 25; · subst h25'; simp
      by_cases h30' : bv = 30; · subst h30'; simp
      by_cases h27' : bv = 27; · subst h27'; simp
      simp [h3', h1', h25', h30', h27']
  have hlen_sum : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
        (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
        then schedH x b.val * (if b.val = 3 then (10 : F)
          else if b.val = 25 then (20 : F)
          else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (22 : F)
          else 0) else 0) =
      schedH x 3 * 10 + schedNoteFirstV s x * 22 + schedH x 25 * 20 := by
    cases ht : s.transfer <;> dsimp only [schedNoteFirstV, schedTFirstV] <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, add_zero]
    · rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 25 (by decide)]
      simp only [Finset.sum_mul, _root_.add_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3; · subst h3'; simp
      by_cases h1' : bv = 1; · subst h1'; simp
      by_cases h25' : bv = 25; · subst h25'; simp
      by_cases h30' : bv = 30; · subst h30'; simp
      simp [h3', h1', h25', h30']
    · rw [← sched_pt x 3 (by decide), ← sched_pt x 1 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 27 (by decide), ← sched_pt x 25 (by decide)]
      simp only [Finset.sum_mul, _root_.add_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h3' : bv = 3; · subst h3'; simp
      by_cases h1' : bv = 1; · subst h1'; simp
      by_cases h25' : bv = 25; · subst h25'; simp
      by_cases h30' : bv = 30; · subst h30'; simp
      by_cases h27' : bv = 27; · subst h27'; simp
      simp [h3', h1', h25', h30', h27']
  have hnode_tweak : (∑ b : Fin 64, if Payment.node b.val then
        schedH x b.val * algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) 23) else 0) =
      schedNodesV x * (0x41531005 : F) + schedH x 4 + schedH x 33 := by
    rw [← sched_nodes_sum x, ← sched_pt x 4 (by decide), ← sched_pt x 33 (by decide)]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
    unfold Payment.suffixB3
    by_cases h4' : bv = 4
    · subst h4'
      have hn : Payment.node 4 := by unfold Payment.node; decide
      simp only [hn, ↓reduceIte, show (4 : ℕ) ≠ 33 by decide, true_or, add_zero]
      have h6 : (algebraMap M F (0x41531006 : M)) = (0x41531005 : F) + 1 := by
        rw [show (0x41531006 : M) = (0x41531005 : M) + 1 by decide, map_add, map_one, map_ofNat]
      rw [h6]; ring
    · by_cases h33' : bv = 33
      · subst h33'
        have hn : Payment.node 33 := by unfold Payment.node; decide
        simp only [hn, ↓reduceIte, show (33 : ℕ) ≠ 4 by decide, or_true, zero_add]
        have h6 : (algebraMap M F (0x41531006 : M)) = (0x41531005 : F) + 1 := by
          rw [show (0x41531006 : M) = (0x41531005 : M) + 1 by decide, map_add, map_one, map_ofNat]
        rw [h6]; ring
      · by_cases hn : Payment.node bv
        · simp only [h4', h33', hn, ↓reduceIte, or_false, add_zero, map_ofNat]
        · simp [h4', h33', hn]
  have hnode_22 : (∑ b : Fin 64, if Payment.node b.val then
        schedH x b.val * (if b.val = 4 then 0 else zf 22 - algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) 22)) else 0) =
      schedNodesV x * zf 22 - schedH x 4 * zf 22 - (if s.transfer then schedH x 33 else 0) := by
    rw [← sched_nodes_sum x, ← sched_pt x 4 (by decide)]
    cases ht : s.transfer
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, sub_zero, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      unfold Payment.suffixB3 Payment.outputBit
      by_cases h4' : bv = 4
      · subst h4'; have hn : Payment.node 4 := by unfold Payment.node; decide
        simp [hn]
      · by_cases h33' : bv = 33
        · subst h33'; have hn : Payment.node 33 := by unfold Payment.node; decide
          simp [hn, ht]
        · by_cases hn : Payment.node bv <;> simp [h4', h33', hn]
    · rw [← sched_pt x 33 (by decide)]
      simp only [ht, ↓reduceIte, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      unfold Payment.suffixB3 Payment.outputBit
      by_cases h4' : bv = 4
      · subst h4'; have hn : Payment.node 4 := by unfold Payment.node; decide
        simp [hn, show (4 : ℕ) ≠ 33 by decide]
      · by_cases h33' : bv = 33
        · subst h33'; have hn : Payment.node 33 := by unfold Payment.node; decide
          simp only [hn, ht, show (33 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 23 by decide, and_self, ↓reduceIte, map_one, sub_zero]; ring
        · by_cases hn : Payment.node bv <;> simp [h4', h33', hn]
  have hnode_mid (hl10 : 10 ≤ lane ∧ lane < 20) :
      (∑ b : Fin 64, if Payment.node b.val then
        schedH x b.val * (if (10 ≤ lane ∧ lane < 20 ∧ ¬(b.val = 33 ∧ s.transfer = false)) ∨ (b.val = 4 ∧ lane = 22) then 0
          else zf lane - algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) lane)) else 0) =
      (if s.transfer then 0 else schedH x 33 * zf lane) := by
    cases ht : s.transfer
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      rw [← sched_pt x 33 (by decide), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      unfold Payment.suffixB3
      by_cases h33' : bv = 33
      · subst h33'; have hn : Payment.node 33 := by unfold Payment.node; decide
        simp [hn, hl10, show lane ≠ 22 by omega, show lane ≠ 23 by omega]
      · by_cases hn : Payment.node bv <;> simp [h33', hn, hl10]
    · simp only [ht, ↓reduceIte]
      apply Finset.sum_eq_zero; intro b _
      simp [hl10]
  by_cases h10 : lane < 10
  · have hnot : ¬ (10 ≤ lane ∧ lane < 20) := by omega
    have hnot' : ∀ P : Prop, ¬ (10 ≤ lane ∧ lane < 20 ∧ P) := fun _ h => hnot ⟨h.1, h.2.1⟩
    have hne14 : lane ≠ 14 := by omega
    have hne15 : lane ≠ 15 := by omega
    have hne22 : lane ≠ 22 := by omega
    have hne23 : lane ≠ 23 := by omega
    have hsuf : ∀ b, Payment.suffixB3 b (Payment.outputBit s b) lane = 0 := fun b => by
      unfold Payment.suffixB3; simp [hne22, hne23]
    simp only [h10, hnot, hnot', hne14, hne15, hne22, hne23, hsuf, map_zero, sub_zero,
      false_and, and_false, or_false, ↓reduceIte]
    simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul]
    rw [sched_pt x 0 (by decide), sched_nodes_sum x, hfull_sum]
    dsimp only [schedFullNodeV, schedFullInitV, schedNodeInitV, schedOwnerInitV]; ring
  · by_cases h20 : lane < 20
    · have hl10 : 10 ≤ lane ∧ lane < 20 := ⟨by omega, h20⟩
      rw [hnode_mid hl10]
      simp only [h10, h20, hl10, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases h14 : lane = 14
      · subst h14
        simp only [↓reduceIte, mul_sub]
        have h1' : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
            (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
            then schedH x b.val * zf 14 else 0) =
            (schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x) * zf 14 := by
          simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, hfull_sum]
        rw [show (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
            (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
            then schedH x b.val * zf 14 - schedH x b.val * (if b.val = 3 then algebraMap M F V2Model.NK.authDomain
              else if b.val = 25 then (0x41530002 : F)
              else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (0x41530003 : F) else 0) else 0) =
            (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
              then schedH x b.val * zf 14 else 0) -
            (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
              then schedH x b.val * (if b.val = 3 then algebraMap M F V2Model.NK.authDomain
                else if b.val = 25 then (0x41530002 : F)
                else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (0x41530003 : F) else 0) else 0) by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring]
        rw [h1', hdom_sum]
        dsimp only [schedRightV, schedFullInitV, schedOutLeafV, schedLow0DomV]
        cases s.transfer <;> simp <;> ring
      · by_cases h15 : lane = 15
        · subst h15
          simp only [h14, ↓reduceIte, mul_sub]
          have h1' : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
              then schedH x b.val * zf 15 else 0) =
              (schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x) * zf 15 := by
            simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, hfull_sum]
          rw [show (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
              then schedH x b.val * zf 15 - schedH x b.val * (if b.val = 3 then (10 : F)
                else if b.val = 25 then (20 : F)
                else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (22 : F) else 0) else 0) =
              (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
                (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
                then schedH x b.val * zf 15 else 0) -
              (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
                (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
                then schedH x b.val * (if b.val = 3 then (10 : F)
                  else if b.val = 25 then (20 : F)
                  else if b.val = 1 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then (22 : F) else 0) else 0) by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring]
          rw [h1', hlen_sum]
          dsimp only [schedRightV, schedFullInitV, schedOutLeafV, schedLow0LenV]
          cases s.transfer <;> simp <;> ring
        · simp only [h14, h15, ↓reduceIte, sub_zero]
          simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, hfull_sum]
          dsimp only [schedRightV, schedFullInitV, schedOutLeafV]
          cases s.transfer <;> simp <;> ring
    · have hnot : ¬ (10 ≤ lane ∧ lane < 20) := by omega
      have hnot' : ∀ P : Prop, ¬ (10 ≤ lane ∧ lane < 20 ∧ P) := fun _ h => hnot ⟨h.1, h.2.1⟩
      have hne14 : lane ≠ 14 := by omega
      have hne15 : lane ≠ 15 := by omega
      by_cases h22 : lane = 22
      · subst h22
        simp only [h10, h20, hnot, hnot', hne14, hne15, show (22 : ℕ) ≠ 23 by decide, eq_self, ↓reduceIte,
          sub_zero, false_and, and_false, false_or, and_true]
        have h0' : (∑ b : Fin 64, if b.val = 0 then schedH x b.val * zf 22 else 0) = schedH x 0 * zf 22 := by
          simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, sched_pt x 0 (by decide)]
        have h3' : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
            (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
            then schedH x b.val * zf 22 else 0) =
            (schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x) * zf 22 := by
          simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, hfull_sum]
        rw [h0', hnode_22, h3']
        dsimp only [schedFullNodeV, schedFullInitV, schedNodeInitV, schedOwnerInitV, schedLane22AdjV,
          schedInLeafV, schedOutLeafOccV, schedOutLeafV]
        cases s.transfer <;> simp <;> ring
      · by_cases h23 : lane = 23
        · subst h23
          simp only [h10, h20, hnot, hnot', hne14, hne15, h22, ↓reduceIte,
            false_and, and_false, or_false, sub_zero]
          have h0' : (∑ b : Fin 64, if b.val = 0 then schedH x b.val * (zf 23 - algebraMap M F V2Model.NK.ownerTweak) else 0) =
              schedH x 0 * (zf 23 - algebraMap M F V2Model.NK.ownerTweak) := by
            simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, sched_pt x 0 (by decide)]
          have h2' : (∑ b : Fin 64, if Payment.node b.val then
              schedH x b.val * (zf 23 - algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) 23)) else 0) =
              schedNodesV x * zf 23 - (schedNodesV x * (0x41531005 : F) + schedH x 4 + schedH x 33) := by
            rw [show (∑ b : Fin 64, if Payment.node b.val then
                schedH x b.val * (zf 23 - algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) 23)) else 0) =
                (∑ b : Fin 64, if Payment.node b.val then schedH x b.val * zf 23 else 0) -
                (∑ b : Fin 64, if Payment.node b.val then schedH x b.val * algebraMap M F (Payment.suffixB3 b.val (Payment.outputBit s b.val) 23) else 0) by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring]
            rw [hnode_tweak]
            simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, sched_nodes_sum x]
          have h3' : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨
              (s.transfer = true ∧ b.val = 27) ∨ (s.transfer = false ∧ (b.val = 27 ∨ b.val = 28 ∨ b.val = 32))
              then schedH x b.val * zf 23 else 0) =
              (schedH x 3 + schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x + schedFixedV s x) * zf 23 := by
            simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul, hfull_sum]
          rw [h0', h2', h3']
          dsimp only [schedFullNodeV, schedFullInitV, schedNodeInitV, schedOwnerInitV, schedLane23TweakV,
            schedPairLeafV, schedInLeafV, schedOutLeafV]
          ring
        · have hsuf : ∀ b, Payment.suffixB3 b (Payment.outputBit s b) lane = 0 := fun b => by
            unfold Payment.suffixB3; simp [h22, h23]
          simp only [h10, h20, hnot, hnot', hne14, hne15, h22, h23, hsuf, map_zero, sub_zero,
            false_and, and_false, or_false, ↓reduceIte]
          simp_rw [show ∀ (p : Prop) [Decidable p] (a b : F), (if p then a * b else 0) = (if p then a else 0) * b from fun p _ a b => by split_ifs <;> ring, ← Finset.sum_mul]
          rw [sched_pt x 0 (by decide), sched_nodes_sum x, hfull_sum]
          dsimp only [schedFullNodeV, schedFullInitV, schedNodeInitV, schedOwnerInitV]; ring

private theorem schedLaneNK_chunk_closed (s : Payment.Statement) (x : Fin 10 → F)
    (zf : Payment.State) (lane : ℕ) (hl1 : 24 ≤ lane) (hl2 : lane < 48) :
    schedLaneNK s x zf lane =
      (if lane < 30 then schedS0V s x * zf (lane - 24) - (if lane = 24 then schedLow12SaltV s x else 0)
       else if lane < 32 then schedS1V s x * zf (lane - 24)
       else if lane < 34 then schedS2V s x * zf (lane - 24)
       else if lane < 38 then schedS3V s x * zf (lane - 24)
       else schedS4V s x * zf (lane - 24)) := by
  unfold schedLaneNK
  simp only [show ¬ (lane < 24) by omega, hl1, hl2, and_self, ↓reduceIte, zero_add]
  have hrew : ∀ r : Fin 1024,
      (if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunkNK s (r.val / 16) ≤ lane - 24 then
        Payment.selector x r.val * (zf (lane - 24) - algebraMap M F (Payment.domainWordB3 s (r.val / 16) (lane - 24))) else 0) =
      if r.val % 16 = 12 then
        Payment.selector x r.val * (if r.val / 16 < 57 ∧ Payment.chunkNK s (r.val / 16) ≤ lane - 24 then
          zf (lane - 24) - algebraMap M F (Payment.domainWordB3 s (r.val / 16) (lane - 24)) else 0) else 0 := by
    intro r; by_cases hm : r.val % 16 = 12 <;> simp [hm]
  simp_rw [hrew]
  have h12s := sched_sum16 x 12 (fun b => if b < 57 ∧ Payment.chunkNK s b ≤ lane - 24 then
    zf (lane - 24) - algebraMap M F (Payment.domainWordB3 s b (lane - 24)) else 0)
  simp only [show (12 : Fin 16).val = 12 from rfl] at h12s
  rw [h12s]
  have hsum_k (k : ℕ) (hk : k ∈ ([0, 6, 8, 10, 14] : List ℕ)) :
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ k then schedH x b.val else 0) =
      if k = 0 then schedB0V s x else if k = 6 then schedB6V s x else if k = 8 then schedB8V s x
      else if k = 10 then schedB10V s x else schedB14V s x := by
    have hpart : ∀ b : Fin 64, (if b.val < 57 ∧ Payment.chunkNK s b.val ≤ k then schedH x b.val else 0) =
        (if Payment.fixedNK s b.val ∨ b.val = 29 ∨ b.val = 32 then schedH x b.val else 0) +
        (if 6 ≤ k ∧ b.val = 26 then schedH x b.val else 0) +
        (if 8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ (s.transfer = true ∧ b.val = 28)) then schedH x b.val else 0) +
        (if 10 ≤ k ∧ (b.val = 0 ∨ b.val = 3 ∨ Payment.node b.val) then schedH x b.val else 0) +
        (if 14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27)) then schedH x b.val else 0) := by
      intro ⟨bv, hbv⟩
      dsimp only
      unfold Payment.chunkNK Payment.fixedNK Payment.node
      by_cases hb : bv < 57
      · by_cases h0 : bv = 0; · subst h0; by_cases hk10 : 10 ≤ k <;> simp [hk10]
        by_cases h1 : bv = 1; · subst h1; by_cases hk14 : 14 ≤ k <;> simp [hk14]
        by_cases h2 : bv = 2; · subst h2; by_cases hk8 : 8 ≤ k <;> simp [hk8]
        by_cases h3 : bv = 3; · subst h3; by_cases hk10 : 10 ≤ k <;> simp [hk10]
        by_cases h25 : bv = 25; · subst h25; by_cases hk14 : 14 ≤ k <;> simp [hk14]
        by_cases h26 : bv = 26; · subst h26; by_cases hk6 : 6 ≤ k <;> simp [hk6]
        by_cases h27 : bv = 27
        · subst h27; cases s.transfer <;> (by_cases hk14 : 14 ≤ k <;> simp [hk14])
        by_cases h28 : bv = 28
        · subst h28; cases s.transfer <;> (by_cases hk8 : 8 ≤ k <;> simp [hk8])
        by_cases h29 : bv = 29; · subst h29; simp
        by_cases h30 : bv = 30; · subst h30; by_cases hk14 : 14 ≤ k <;> simp [hk14]
        by_cases h31 : bv = 31; · subst h31; by_cases hk8 : 8 ≤ k <;> simp [hk8]
        by_cases h32 : bv = 32; · subst h32; cases s.transfer <;> simp
        have hn : (4 ≤ bv ∧ bv < 25) ∨ (33 ≤ bv ∧ bv < 57) := by omega
        have hn' : (4 ≤ bv ∧ bv < 25) ∨ 33 ≤ bv := by omega
        by_cases hk10 : 10 ≤ k <;>
          simp [hb, hn, hn', h0, h1, h2, h3, h25, h26, h27, h28, h29, h30, h31, h32, hk10]
      · have hnot1 : ¬ (4 ≤ bv ∧ bv < 25) := by omega
        simp [hb, hnot1, show bv ≠ 0 by omega, show bv ≠ 1 by omega, show bv ≠ 2 by omega,
          show bv ≠ 3 by omega, show bv ≠ 25 by omega, show bv ≠ 26 by omega, show bv ≠ 27 by omega,
          show bv ≠ 28 by omega, show bv ≠ 29 by omega, show bv ≠ 30 by omega, show bv ≠ 31 by omega,
          show bv ≠ 32 by omega]
    simp_rw [hpart, Finset.sum_add_distrib]
    have hs_b0 : (∑ b : Fin 64, if Payment.fixedNK s b.val ∨ b.val = 29 ∨ b.val = 32 then schedH x b.val else 0) = schedB0V s x := by
      unfold Payment.fixedNK; dsimp only [schedB0V, schedFixedV, schedRecSaltBlkV]
      cases ht : s.transfer
      · simp only [ht, ↓reduceIte, true_and, Bool.false_eq_true, add_zero]
        rw [← sched_pt x 27 (by decide), ← sched_pt x 28 (by decide), ← sched_pt x 32 (by decide), ← sched_pt x 29 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h27 : b.val = 27 <;> by_cases h28 : b.val = 28 <;> by_cases h29 : b.val = 29 <;>
          by_cases h32 : b.val = 32 <;> simp [h27, h28, h29, h32] <;> omega
      · simp only [ht, ↓reduceIte, Bool.true_eq_false, false_and, false_or, zero_add]
        rw [← sched_pt x 29 (by decide), ← sched_pt x 32 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h29 : b.val = 29 <;> by_cases h32 : b.val = 32 <;> simp [h29, h32] <;> omega
    have hs_26 : (∑ b : Fin 64, if b.val = 26 then schedH x b.val else 0) = schedH x 26 := sched_pt x 26 (by decide)
    have hs_c8 : (∑ b : Fin 64, if b.val = 2 ∨ b.val = 31 ∨ (s.transfer = true ∧ b.val = 28) then schedH x b.val else 0) =
        schedH x 2 + schedH x 31 + (if s.transfer then schedH x 28 else 0) := by
      cases ht : s.transfer
      · simp only [ht, Bool.false_eq_true, false_and, or_false, ↓reduceIte, add_zero]
        rw [← sched_pt x 2 (by decide), ← sched_pt x 31 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h2 : b.val = 2 <;> by_cases h31 : b.val = 31 <;> simp [h2, h31] <;> omega
      · simp only [ht, true_and, ↓reduceIte]
        rw [← sched_pt x 2 (by decide), ← sched_pt x 31 (by decide), ← sched_pt x 28 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h2 : b.val = 2 <;> by_cases h31 : b.val = 31 <;> by_cases h28 : b.val = 28 <;>
          simp [h2, h31, h28] <;> omega
    have hs_c10 : (∑ b : Fin 64, if b.val = 0 ∨ b.val = 3 ∨ Payment.node b.val then schedH x b.val else 0) =
        schedH x 0 + schedH x 3 + schedNodesV x := by
      rw [← sched_pt x 0 (by decide), ← sched_pt x 3 (by decide), ← sched_nodes_sum x]; simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
      by_cases h0 : bv = 0
      · subst h0; have hn : ¬ Payment.node 0 := by unfold Payment.node; decide
        simp [hn]
      · by_cases h3 : bv = 3
        · subst h3; have hn : ¬ Payment.node 3 := by unfold Payment.node; decide
          simp [hn]
        · simp [h0, h3]
    have hs_c14 : (∑ b : Fin 64, if b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ (s.transfer = true ∧ b.val = 27) then schedH x b.val else 0) =
        schedH x 1 + schedH x 25 + schedH x 30 + schedTFirstV s x := by
      dsimp only [schedTFirstV]
      cases ht : s.transfer
      · simp only [ht, Bool.false_eq_true, false_and, or_false, ↓reduceIte, add_zero]
        rw [← sched_pt x 1 (by decide), ← sched_pt x 25 (by decide), ← sched_pt x 30 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h1 : b.val = 1 <;> by_cases h25 : b.val = 25 <;> by_cases h30 : b.val = 30 <;>
          simp [h1, h25, h30] <;> omega
      · simp only [ht, true_and, ↓reduceIte]
        rw [← sched_pt x 1 (by decide), ← sched_pt x 25 (by decide), ← sched_pt x 30 (by decide), ← sched_pt x 27 (by decide)]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h1 : b.val = 1 <;> by_cases h25 : b.val = 25 <;> by_cases h30 : b.val = 30 <;>
          by_cases h27 : b.val = 27 <;> simp [h1, h25, h30, h27] <;> omega
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hk :
        k = 0 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl
    · simp [hs_b0]
    · simp [hs_b0, hs_26, schedB6V]
    · simp [hs_b0, hs_26, hs_c8, schedB8V, schedB6V]
    · simp only [show (6:ℕ) ≤ 10 by decide, show (8:ℕ) ≤ 10 by decide, show (10:ℕ) ≤ 10 by decide,
        show ¬ ((14:ℕ) ≤ 10) by decide, show (10:ℕ) ≠ 0 by decide, show (10:ℕ) ≠ 6 by decide,
        show (10:ℕ) ≠ 8 by decide, true_and, false_and, ↓reduceIte, Finset.sum_const_zero,
        add_zero, hs_b0, hs_26, hs_c8, hs_c10, schedB10V, schedB8V, schedB6V]
    · simp only [show (6:ℕ) ≤ 14 by decide, show (8:ℕ) ≤ 14 by decide, show (10:ℕ) ≤ 14 by decide,
        show (14:ℕ) ≤ 14 by decide, show (14:ℕ) ≠ 0 by decide, show (14:ℕ) ≠ 6 by decide,
        show (14:ℕ) ≠ 8 by decide, show (14:ℕ) ≠ 10 by decide, true_and, ↓reduceIte, add_zero,
        hs_b0, hs_26, hs_c8, hs_c10, hs_c14, schedB14V, schedB10V, schedB8V, schedB6V]
  have hchunk_step (b : Fin 64) : Payment.chunkNK s b.val ∈ ([0, 6, 8, 10, 14] : List ℕ) := by
    unfold Payment.chunkNK; split_ifs <;> decide
  have heq_k (k : ℕ) (hiff : ∀ b : Fin 64, Payment.chunkNK s b.val ≤ lane - 24 ↔ Payment.chunkNK s b.val ≤ k) :
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ lane - 24 then schedH x b.val else 0) =
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ k then schedH x b.val else 0) := by
    apply Finset.sum_congr rfl; intro b _; simp [hiff b]
  by_cases h24eq : lane = 24
  · subst h24eq
    have hdom24 : (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ 0 then
        schedH x b.val * algebraMap M F (Payment.domainWordB3 s b.val 0) else 0) =
        schedH x 29 * (0x41530007 : F) + schedRecSaltBlkV s x * (0x41530008 : F) := by
      dsimp only [schedRecSaltBlkV]
      cases ht : s.transfer
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        rw [← sched_pt x 29 (by decide), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
        unfold Payment.domainWordB3 Payment.chunkNK Payment.fixedNK
        by_cases h29 : bv = 29
        · subst h29
          simp only [↓reduceIte, show (29 : ℕ) < 57 by decide, le_refl, and_self, or_true, true_or]
          have hc : algebraMap M F (V2Model.FG.domain false) = (0x41530007 : F) := by
            unfold V2Model.FG.domain; exact map_ofNat _ _
          rw [hc]
        · simp [h29, ht]
      · simp only [ht, ↓reduceIte]
        rw [← sched_pt x 29 (by decide), ← sched_pt x 32 (by decide)]
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ⟨bv, hbv⟩ _; dsimp only
        unfold Payment.domainWordB3 Payment.chunkNK Payment.fixedNK
        by_cases h29 : bv = 29
        · subst h29
          simp only [↓reduceIte, show (29 : ℕ) < 57 by decide, show (29 : ℕ) ≠ 32 by decide,
            le_refl, and_self, or_true, true_or, add_zero]
          have hc : algebraMap M F (V2Model.FG.domain false) = (0x41530007 : F) := by
            unfold V2Model.FG.domain; exact map_ofNat _ _
          rw [hc]; simp
        · by_cases h32 : bv = 32
          · subst h32
            simp only [h29, ↓reduceIte, show (32 : ℕ) < 57 by decide, le_refl, and_self,
              or_true, true_or, ht, zero_add]
            have hc : algebraMap M F (V2Model.FG.domain true) = (0x41530008 : F) := by
              unfold V2Model.FG.domain; exact map_ofNat _ _
            rw [hc]; simp
          · simp [h29, h32]
    have hsplit24 : (∑ b : Fin 64, schedH x b.val * (if b.val < 57 ∧ Payment.chunkNK s b.val ≤ 0 then
        zf 0 - algebraMap M F (Payment.domainWordB3 s b.val 0) else 0)) =
        (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ 0 then schedH x b.val else 0) * zf 0 -
        (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ 0 then schedH x b.val * algebraMap M F (Payment.domainWordB3 s b.val 0) else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring
    simp only [Nat.sub_self, show (24 : ℕ) < 30 by decide, ↓reduceIte]
    rw [hsplit24, hsum_k 0 (by decide), hdom24]
    simp only [↓reduceIte, schedS0V, schedLow12SaltV]; ring
  · have hdw0 : ∀ b, Payment.domainWordB3 s b (lane - 24) = 0 := fun b => by
      unfold Payment.domainWordB3; simp [show lane - 24 ≠ 0 by omega]
    simp_rw [hdw0, map_zero, sub_zero]
    have hfac : (∑ b : Fin 64, schedH x b.val * (if b.val < 57 ∧ Payment.chunkNK s b.val ≤ lane - 24 then zf (lane - 24) else 0)) =
        (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunkNK s b.val ≤ lane - 24 then schedH x b.val else 0) * zf (lane - 24) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring
    rw [hfac]
    by_cases h30 : lane < 30
    · rw [heq_k 0 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
        hsum_k 0 (by decide)]
      simp only [h30, h24eq, ↓reduceIte, sub_zero, schedS0V]; ring
    · by_cases h32 : lane < 32
      · rw [heq_k 6 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
          hsum_k 6 (by decide)]
        simp only [h30, h32, show (6 : ℕ) ≠ 0 by decide, ↓reduceIte, schedS1V]; ring
      · by_cases h34 : lane < 34
        · rw [heq_k 8 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
            hsum_k 8 (by decide)]
          simp only [h30, h32, h34, show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 6 by decide, ↓reduceIte, schedS2V]; ring
        · by_cases h38 : lane < 38
          · rw [heq_k 10 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
              hsum_k 10 (by decide)]
            simp only [h30, h32, h34, h38, show (10 : ℕ) ≠ 0 by decide, show (10 : ℕ) ≠ 6 by decide,
              show (10 : ℕ) ≠ 8 by decide, ↓reduceIte, schedS3V]; ring
          · rw [heq_k 14 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
              hsum_k 14 (by decide)]
            simp only [h30, h32, h34, h38, show (14 : ℕ) ≠ 0 by decide, show (14 : ℕ) ≠ 6 by decide,
              show (14 : ℕ) ≠ 8 by decide, show (14 : ℕ) ≠ 10 by decide, ↓reduceIte, schedS4V]; ring

private theorem add_schedule_lanes_24_nk_refines
    (packed : Array AspisV2Prover.aspis_core.field.quintic.Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (s : Payment.Statement)
    (variant : AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24)
    (hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (z : Array AspisV2Prover.aspis_core.field.quintic.Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (sel : AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24) (x : Fin 10 → F)
    (hsel : SelectorsOK sel x) :
    ∃ out, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_schedule_lanes_24 packed variant z sel =
        Result.ok out ∧
      PackedOK out (fun lane => f lane + schedLaneNK s x zf lane) := by
  -- Compare `AspisV2ProverPin8.add_schedule_lanes_24` directly against `AspisV2Prover.add_schedule_lanes_24`
  -- by executing `AspisV2ProverPin8.add_schedule_lanes_24` symbolically and subtracting the already-proved
  -- `AspisV2Prover.add_schedule_lanes_24_refines` value at each packed group `0..11`!
  have rh (k : Usize) (hk : k.val < 64) :
      ∃ q, Array.index_usize sel.high k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.blockSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.high k hq, cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  have rz (k : Usize) (hk : k.val < 24) :
      ∃ q, Array.index_usize z k = Result.ok q ∧ CanonF q ∧ absF q = zf k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hz k.val hk
    exact ⟨q, array_index_of_getElem? z k hq, cq, vq⟩
  obtain ⟨nodes, enodes, cnodes, vnodes⟩ :=
    sum_high_two_refines hsel 4#usize 25#usize 33#usize 57#usize
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h3, eh3, ch3, vh3⟩ := rh 3#usize (by decide)
  obtain ⟨h1, eh1, ch1, vh1⟩ := rh 1#usize (by decide)
  obtain ⟨fc1, efc1, cfc1, vfc1⟩ := f_add h3 h1 ch3 ch1
  obtain ⟨h25, eh25, ch25, vh25⟩ := rh 25#usize (by decide)
  obtain ⟨fc2, efc2, cfc2, vfc2⟩ := f_add fc1 h25 cfc1 ch25
  obtain ⟨h30, eh30, ch30, vh30⟩ := rh 30#usize (by decide)
  obtain ⟨fc, efc, cfc, vfc⟩ := f_add fc2 h30 cfc2 ch30
  have hvar_split : ∃ tFirst fixed recSaltBlk c8t c14t,
      (match (generalizing := false) variant with
      | .PrivateTransfer => do
          let q6 ← Array.index_usize sel.high 27#usize
          let q7 ← Array.index_usize sel.high 32#usize
          let q8 ← Array.index_usize sel.high 28#usize
          Result.ok (q6, AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, q7, q8, q6)
      | .Withdrawal => do
          let q6 ← Array.index_usize sel.high 27#usize
          let q7 ← Array.index_usize sel.high 28#usize
          let q8 ← AspisV2Prover.aspis_core.field.quintic.Quintic.add q6 q7
          let q9 ← Array.index_usize sel.high 32#usize
          let q10 ← AspisV2Prover.aspis_core.field.quintic.Quintic.add q8 q9
          Result.ok (AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, q10,
            AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO,
            AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO,
            AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO)) =
        Result.ok (tFirst, fixed, recSaltBlk, c8t, c14t) ∧
      CanonF tFirst ∧ CanonF fixed ∧ CanonF recSaltBlk ∧ CanonF c8t ∧ CanonF c14t ∧
      absF tFirst = (if s.transfer then Payment.blockSelector x 27 else 0) ∧
      absF fixed = (if s.transfer then 0
        else Payment.blockSelector x 27 + Payment.blockSelector x 28 + Payment.blockSelector x 32) ∧
      absF recSaltBlk = (if s.transfer then Payment.blockSelector x 32 else 0) ∧
      absF c8t = (if s.transfer then Payment.blockSelector x 28 else 0) ∧
      absF c14t = (if s.transfer then Payment.blockSelector x 27 else 0) := by
    cases variant
    · dsimp only at hvar
      obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
      obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
      obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
      refine ⟨h27, AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, h32, h28, h27, ?_,
        ch27, canon_quintic_zero, ch32, ch28, ch27, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [eh27, eh32, eh28, bind_ok]
      · simp [hvar, vh27]
      · simp [hvar, absF_zero]
      · simp [hvar, vh32]
      · simp [hvar, vh28]
      · simp [hvar, vh27]
    · dsimp only at hvar
      obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
      obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
      obtain ⟨fa, efa, cfa, vfa⟩ := f_add h27 h28 ch27 ch28
      obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
      obtain ⟨fb, efb, cfb, vfb⟩ := f_add fa h32 cfa ch32
      refine ⟨AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, fb,
        AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO,
        AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO,
        AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, ?_,
        canon_quintic_zero, cfb, canon_quintic_zero, canon_quintic_zero, canon_quintic_zero,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [eh27, eh28, efa, eh32, efb, bind_ok]
      · simp [hvar, absF_zero]
      · simp [hvar, vfb, vfa, vh27, vh28, vh32]
      · simp [hvar, absF_zero]
      · simp [hvar, absF_zero]
      · simp [hvar, absF_zero]
  obtain ⟨tFirst, fixed, recSaltBlk, c8t, c14t, evar,
    ctFirst, cfixed, crecSaltBlk, cc8t, cc14t,
    vtFirst, vfixed, vrecSaltBlk, vc8t, vc14t⟩ := hvar_split
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨pLow0, epLow0, hpLow0_v, hpLow0_b⟩ := build_multiplier l0 cl0
  obtain ⟨q7, eq7, cq7, vq7⟩ := f_add fc tFirst cfc ctFirst
  obtain ⟨q8, eq8, cq8, vq8⟩ := f_add q7 fixed cq7 cfixed
  obtain ⟨fullInit, efullInit, cfullInit, vfullInit⟩ := prepared_mul pLow0 q8 hpLow0_b cq8
  obtain ⟨h0, eh0, ch0, vh0⟩ := rh 0#usize (by decide)
  obtain ⟨ownerInit, eownerInit, cownerInit, vownerInit⟩ := prepared_mul pLow0 h0 hpLow0_b ch0
  obtain ⟨nodeInit, enodeInit, cnodeInit, vnodeInit⟩ := prepared_mul pLow0 nodes hpLow0_b cnodes
  obtain ⟨h4, eh4, ch4, vh4⟩ := rh 4#usize (by decide)
  obtain ⟨inLeaf, einLeaf, cinLeaf, vinLeaf⟩ := prepared_mul pLow0 h4 hpLow0_b ch4
  obtain ⟨h33, eh33, ch33, vh33⟩ := rh 33#usize (by decide)
  obtain ⟨outLeaf, eoutLeaf, coutLeaf, voutLeaf⟩ := prepared_mul pLow0 h33 hpLow0_b ch33
  obtain ⟨pairLeaf, epairLeaf, cpairLeaf, vpairLeaf⟩ := f_add inLeaf outLeaf cinLeaf coutLeaf
  have hright_split : ∃ pRight outLeafOcc,
      (match (generalizing := false) variant with
      | .PrivateTransfer => do
          let p ← AspisV2Prover.aspis_core.field.quintic.Prepared.new fullInit
          Result.ok (p, outLeaf)
      | .Withdrawal => do
          let q12 ← AspisV2Prover.aspis_core.field.quintic.Quintic.add fullInit outLeaf
          let p ← AspisV2Prover.aspis_core.field.quintic.Prepared.new q12
          Result.ok (p, AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO)) = Result.ok (pRight, outLeafOcc) ∧
      CanonF outLeafOcc ∧
      (∀ q, CanonF q → ∃ r, AspisV2Prover.aspis_core.field.quintic.Prepared.mul pRight q = Result.ok r ∧ CanonF r ∧
        absF r = (if s.transfer then absF fullInit else absF fullInit + absF outLeaf) * absF q) ∧
      absF outLeafOcc = (if s.transfer then absF outLeaf else 0) := by
    cases variant
    · dsimp only at hvar
      obtain ⟨p, ep, hp_v, hp_b⟩ := build_multiplier fullInit cfullInit
      refine ⟨p, outLeaf, by simp only [ep, bind_ok], coutLeaf, ?_, ?_⟩
      · intro q cq
        obtain ⟨r, er, cr, vr⟩ := prepared_mul p q hp_b cq
        exact ⟨r, er, cr, by simp [hvar, vr, hp_v]; ring⟩
      · simp [hvar]
    · dsimp only at hvar
      obtain ⟨q12, eq12, cq12, vq12⟩ := f_add fullInit outLeaf cfullInit coutLeaf
      obtain ⟨p, ep, hp_v, hp_b⟩ := build_multiplier q12 cq12
      refine ⟨p, AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO, by simp only [eq12, ep, bind_ok],
        canon_quintic_zero, ?_, ?_⟩
      · intro q cq
        obtain ⟨r, er, cr, vr⟩ := prepared_mul p q hp_b cq
        exact ⟨r, er, cr, by simp [hvar, vr, hp_v, vq12]; ring⟩
      · simp [hvar, absF_zero]
  obtain ⟨pRight, outLeafOcc, eright, coutLeafOcc, hpRight_mul, voutLeafOcc⟩ := hright_split
  obtain ⟨fnSum0, efnSum0, cfnSum0, vfnSum0⟩ := f_add fullInit nodeInit cfullInit cnodeInit
  obtain ⟨fnSum, efnSum, cfnSum, vfnSum⟩ := f_add fnSum0 ownerInit cfnSum0 cownerInit
  obtain ⟨pFullNode, epFullNode, hpFullNode_v, hpFullNode_b⟩ := build_multiplier fnSum cfnSum
  have scale_pin9 : ∀ (a : AspisV2Prover.aspis_core.field.quintic.Quintic) (m : AspisV2Prover.aspis_core.field.M31),
      CanonF a → CanonM31 m →
      ∃ r, AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 a m = Result.ok r ∧
        CanonF r ∧ absF r = absF a * algebraMap M F (absM31 m) := by
    intro a m ca cm
    obtain ⟨r, er, cr, vr⟩ := scale a m ca cm
    refine ⟨r, ?_, cr, vr⟩
    have hm_lt : m.val < 2147483647 := cm
    rw [V2.NKWallet.Arith.Pin9ProverArith.Quintic_mul_m31_eq_of_lt a m (fun k hk => by
      have ha : (a.val[k]?.getD 0#u32).val < 2147483647 := by
        rcases k with _ | _ | _ | _ | _ | k
        · exact ca.1
        · exact ca.2.1
        · exact ca.2.2.1
        · exact ca.2.2.2.1
        · exact ca.2.2.2.2
        · omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hm_lt)) (by decide))]
    exact er
  obtain ⟨q14, eq14, cq14, vq14⟩ := f_add h1 h30 ch1 ch30
  obtain ⟨noteFirst, enoteFirst, cnoteFirst, vnoteFirst⟩ := f_add q14 tFirst cq14 ctFirst
  obtain ⟨q15, eq15, cq15, vq15⟩ := scale_pin9 h3 AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN ch3 pin8_auth_domain_canon
  obtain ⟨q16, eq16, cq16, vq16⟩ := scale_pin9 noteFirst AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE cnoteFirst
    (by unfold CanonM31 AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE V2.Sound.p; decide)
  obtain ⟨q17, eq17, cq17, vq17⟩ := f_add q15 q16 cq15 cq16
  obtain ⟨q18, eq18, cq18, vq18⟩ := scale_pin9 h25 AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER ch25
    (by unfold CanonM31 AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER V2.Sound.p; decide)
  obtain ⟨domQ, edomQ, cdomQ, vdomQ⟩ := f_add q17 q18 cq17 cq18
  obtain ⟨q19, eq19, cq19, vq19⟩ := scale_pin9 h3 10#u32 ch3 (by unfold CanonM31 V2.Sound.p; decide)
  obtain ⟨q20, eq20, cq20, vq20⟩ := scale_pin9 noteFirst 22#u32 cnoteFirst (by unfold CanonM31 V2.Sound.p; decide)
  obtain ⟨q21, eq21, cq21, vq21⟩ := f_add q19 q20 cq19 cq20
  obtain ⟨q22, eq22, cq22, vq22⟩ := scale_pin9 h25 20#u32 ch25 (by unfold CanonM31 V2.Sound.p; decide)
  obtain ⟨lenQ, elenQ, clenQ, vlenQ⟩ := f_add q21 q22 cq21 cq22
  obtain ⟨low0Dom, elow0Dom, clow0Dom, vlow0Dom⟩ := prepared_mul pLow0 domQ hpLow0_b cdomQ
  obtain ⟨low0Len, elow0Len, clow0Len, vlow0Len⟩ := prepared_mul pLow0 lenQ hpLow0_b clenQ
  obtain ⟨z22, ez22, cz22, vz22⟩ := rz 22#usize (by decide)
  obtain ⟨q24, eq24, cq24, vq24⟩ := f_mul inLeaf z22 cinLeaf cz22
  obtain ⟨lane22Adj, elane22Adj, clane22Adj, vlane22Adj⟩ := f_add q24 outLeafOcc cq24 coutLeafOcc
  obtain ⟨q25, eq25, cq25, vq25⟩ := scale_pin9 nodeInit
    AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK cnodeInit
    (by unfold CanonM31 AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK V2.Sound.p; decide)
  obtain ⟨q26, eq26, cq26, vq26⟩ := f_add q25 pairLeaf cq25 cpairLeaf
  obtain ⟨q27, eq27, cq27, vq27⟩ := scale_pin9 ownerInit AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK cownerInit pin8_owner_tweak_canon
  obtain ⟨lane23Tweak, elane23Tweak, clane23Tweak, vlane23Tweak⟩ := f_add q26 q27 cq26 cq27
  -- Groups 0..5
  obtain ⟨p0old, hp0old, cp0old, vp0old⟩ := hpack ⟨0, by decide⟩
  obtain ⟨s1, q29, es1, eq29, cq29, vq29⟩ := pack_base4_range_ok_nk z zf hz 0#usize 4#usize (by decide) (by decide)
  obtain ⟨q30, eq30, cq30, vq30⟩ := prepared_mul pFullNode q29 hpFullNode_b cq29
  obtain ⟨q31, eq31, cq31, vq31⟩ := f_add p0old q30 cp0old cq30
  obtain ⟨pk1, epk1, gpk1_eq, gpk1_ne⟩ := array_update_ok packed 0#usize q31 (by decide)
  obtain ⟨p1old, hp1old, cp1old, vp1old⟩ := hpack ⟨1, by decide⟩
  obtain ⟨s2, q33, es2, eq33, cq33, vq33⟩ := pack_base4_range_ok_nk z zf hz 4#usize 8#usize (by decide) (by decide)
  obtain ⟨q34, eq34, cq34, vq34⟩ := prepared_mul pFullNode q33 hpFullNode_b cq33
  obtain ⟨q35, eq35, cq35, vq35⟩ := f_add p1old q34 cp1old cq34
  obtain ⟨pk2, epk2, gpk2_eq, gpk2_ne⟩ := array_update_ok pk1 1#usize q35 (by decide)
  obtain ⟨p2old, hp2old, cp2old, vp2old⟩ := hpack ⟨2, by decide⟩
  obtain ⟨z8, ez8, cz8, vz8⟩ := rz 8#usize (by decide)
  obtain ⟨z9, ez9, cz9, vz9⟩ := rz 9#usize (by decide)
  obtain ⟨q39, eq39, cq39, vq39⟩ := pack_four_val z8 z9
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    cz8 cz9 canon_quintic_zero canon_quintic_zero
  obtain ⟨q40, eq40, cq40, vq40⟩ := prepared_mul pFullNode q39 hpFullNode_b cq39
  obtain ⟨q41, eq41, cq41, vq41⟩ := f_add p2old q40 cp2old cq40
  obtain ⟨z10, ez10, cz10, vz10⟩ := rz 10#usize (by decide)
  obtain ⟨z11, ez11, cz11, vz11⟩ := rz 11#usize (by decide)
  obtain ⟨q44, eq44, cq44, vq44⟩ := pack_four_val
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    z10 z11 canon_quintic_zero canon_quintic_zero cz10 cz11
  obtain ⟨q45, eq45, cq45, vq45⟩ := hpRight_mul q44 cq44
  obtain ⟨q46, eq46, cq46, vq46⟩ := f_add q41 q45 cq41 cq45
  obtain ⟨pk3, epk3, gpk3_eq, gpk3_ne⟩ := array_update_ok pk2 2#usize q46 (by decide)
  obtain ⟨p3old, hp3old, cp3old, vp3old⟩ := hpack ⟨3, by decide⟩
  obtain ⟨s5, q48, es5, eq48, cq48, vq48⟩ := pack_base4_range_ok_nk z zf hz 12#usize 16#usize (by decide) (by decide)
  obtain ⟨q49, eq49, cq49, vq49⟩ := hpRight_mul q48 cq48
  obtain ⟨q50, eq50, cq50, vq50⟩ := f_add p3old q49 cp3old cq49
  obtain ⟨q51, eq51, cq51, vq51⟩ := pack_four_val
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    low0Dom low0Len canon_quintic_zero canon_quintic_zero clow0Dom clow0Len
  obtain ⟨q52, eq52, cq52, vq52⟩ := f_sub q50 q51 cq50 cq51
  obtain ⟨pk4, epk4, gpk4_eq, gpk4_ne⟩ := array_update_ok pk3 3#usize q52 (by decide)
  obtain ⟨p4old, hp4old, cp4old, vp4old⟩ := hpack ⟨4, by decide⟩
  obtain ⟨s7, q54, es7, eq54, cq54, vq54⟩ := pack_base4_range_ok_nk z zf hz 16#usize 20#usize (by decide) (by decide)
  obtain ⟨q55, eq55, cq55, vq55⟩ := hpRight_mul q54 cq54
  obtain ⟨q56, eq56, cq56, vq56⟩ := f_add p4old q55 cp4old cq55
  obtain ⟨pk5, epk5, gpk5_eq, gpk5_ne⟩ := array_update_ok pk4 4#usize q56 (by decide)
  obtain ⟨p5old, hp5old, cp5old, vp5old⟩ := hpack ⟨5, by decide⟩
  obtain ⟨s8, q58, es8, eq58, cq58, vq58⟩ := pack_base4_range_ok_nk z zf hz 20#usize 24#usize (by decide) (by decide)
  obtain ⟨q59, eq59, cq59, vq59⟩ := prepared_mul pFullNode q58 hpFullNode_b cq58
  obtain ⟨q60, eq60, cq60, vq60⟩ := f_add p5old q59 cp5old cq59
  obtain ⟨q61, eq61, cq61, vq61⟩ := pack_four_val
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    lane22Adj lane23Tweak canon_quintic_zero canon_quintic_zero clane22Adj clane23Tweak
  obtain ⟨q62, eq62, cq62, vq62⟩ := f_sub q60 q61 cq60 cq61
  obtain ⟨pk6, epk6, gpk6_eq, gpk6_ne⟩ := array_update_ok pk5 5#usize q62 (by decide)
  -- Chunk selectors & Groups 6..11
  obtain ⟨h26, eh26, ch26, vh26⟩ := rh 26#usize (by decide)
  obtain ⟨h2, eh2, ch2, vh2⟩ := rh 2#usize (by decide)
  obtain ⟨h31, eh31, ch31, vh31⟩ := rh 31#usize (by decide)
  obtain ⟨q65, eq65, cq65, vq65⟩ := f_add h2 h31 ch2 ch31
  obtain ⟨c8, ec8, cc8, vc8⟩ := f_add q65 c8t cq65 cc8t
  obtain ⟨q66, eq66, cq66, vq66⟩ := f_add h0 h3 ch0 ch3
  obtain ⟨c10, ec10, cc10, vc10⟩ := f_add q66 nodes cq66 cnodes
  obtain ⟨q67, eq67, cq67, vq67⟩ := f_add h1 h25 ch1 ch25
  obtain ⟨q68, eq68, cq68, vq68⟩ := f_add q67 h30 cq67 ch30
  obtain ⟨c14, ec14, cc14, vc14⟩ := f_add q68 c14t cq68 cc14t
  obtain ⟨h29, eh29, ch29, vh29⟩ := rh 29#usize (by decide)
  obtain ⟨q70, eq70, cq70, vq70⟩ := f_add fixed h29 cfixed ch29
  obtain ⟨b0, eb0, cb0, vb0⟩ := f_add q70 recSaltBlk cq70 crecSaltBlk
  obtain ⟨b6, eb6, cb6, vb6⟩ := f_add b0 h26 cb0 ch26
  obtain ⟨b8, eb8, cb8, vb8⟩ := f_add b6 c8 cb6 cc8
  obtain ⟨b10, eb10, cb10, vb10⟩ := f_add b8 c10 cb8 cc10
  obtain ⟨b14, eb14, cb14, vb14⟩ := f_add b10 c14 cb10 cc14
  obtain ⟨l12, el12, cl12, vl12⟩ := rl 12#usize (by decide)
  obtain ⟨pl12, epl12, hpl12_v, hpl12_b⟩ := build_multiplier l12 cl12
  obtain ⟨s0, es0, cs0, vs0⟩ := prepared_mul pl12 b0 hpl12_b cb0
  obtain ⟨s11, es11, cs11, vs11⟩ := prepared_mul pl12 b6 hpl12_b cb6
  obtain ⟨s21, es21, cs21, vs21⟩ := prepared_mul pl12 b8 hpl12_b cb8
  obtain ⟨s31, es31, cs31, vs31⟩ := prepared_mul pl12 b10 hpl12_b cb10
  obtain ⟨q72, eq72, cq72, vq72⟩ := prepared_mul pl12 b14 hpl12_b cb14
  obtain ⟨s41, es41, hs41_v, hs41_b⟩ := build_multiplier q72 cq72
  obtain ⟨q73, eq73, cq73, vq73⟩ := scale_pin9 h29 AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT ch29
    (by unfold CanonM31 AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT V2.Sound.p; decide)
  obtain ⟨q74, eq74, cq74, vq74⟩ := scale_pin9 recSaltBlk AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT crecSaltBlk
    (by unfold CanonM31 AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT V2.Sound.p; decide)
  obtain ⟨saltDom, esaltDom, csaltDom, vsaltDom⟩ := f_add q73 q74 cq73 cq74
  obtain ⟨low12SaltDom, elow12SaltDom, clow12SaltDom, vlow12SaltDom⟩ := prepared_mul pl12 saltDom hpl12_b csaltDom
  obtain ⟨p6old, hp6old, cp6old, vp6old⟩ := hpack ⟨6, by decide⟩
  obtain ⟨q77, eq77, cq77, vq77⟩ := f_mul s0 q29 cs0 cq29
  obtain ⟨q78, eq78, cq78, vq78⟩ := f_add p6old q77 cp6old cq77
  obtain ⟨q79, eq79, cq79, vq79⟩ := pack_four_val low12SaltDom
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    clow12SaltDom canon_quintic_zero canon_quintic_zero canon_quintic_zero
  obtain ⟨q80, eq80, cq80, vq80⟩ := f_sub q78 q79 cq78 cq79
  obtain ⟨pk7, epk7, gpk7_eq, gpk7_ne⟩ := array_update_ok pk6 6#usize q80 (by decide)
  obtain ⟨p7old, hp7old, cp7old, vp7old⟩ := hpack ⟨7, by decide⟩
  obtain ⟨z4, ez4, cz4, vz4⟩ := rz 4#usize (by decide)
  obtain ⟨z5, ez5, cz5, vz5⟩ := rz 5#usize (by decide)
  obtain ⟨q84, eq84, cq84, vq84⟩ := pack_four_val z4 z5
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    cz4 cz5 canon_quintic_zero canon_quintic_zero
  obtain ⟨q85, eq85, cq85, vq85⟩ := f_mul s0 q84 cs0 cq84
  obtain ⟨q86, eq86, cq86, vq86⟩ := f_add p7old q85 cp7old cq85
  obtain ⟨z6, ez6, cz6, vz6⟩ := rz 6#usize (by decide)
  obtain ⟨z7, ez7, cz7, vz7⟩ := rz 7#usize (by decide)
  obtain ⟨q89, eq89, cq89, vq89⟩ := pack_four_val
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    z6 z7 canon_quintic_zero canon_quintic_zero cz6 cz7
  obtain ⟨q90, eq90, cq90, vq90⟩ := f_mul s11 q89 cs11 cq89
  obtain ⟨q91, eq91, cq91, vq91⟩ := f_add q86 q90 cq86 cq90
  obtain ⟨pk8, epk8, gpk8_eq, gpk8_ne⟩ := array_update_ok pk7 7#usize q91 (by decide)
  obtain ⟨p8old, hp8old, cp8old, vp8old⟩ := hpack ⟨8, by decide⟩
  obtain ⟨q94, eq94, cq94, vq94⟩ := f_mul s21 q39 cs21 cq39
  obtain ⟨q95, eq95, cq95, vq95⟩ := f_add p8old q94 cp8old cq94
  obtain ⟨q97, eq97, cq97, vq97⟩ := f_mul s31 q44 cs31 cq44
  obtain ⟨q98, eq98, cq98, vq98⟩ := f_add q95 q97 cq95 cq97
  obtain ⟨pk9, epk9, gpk9_eq, gpk9_ne⟩ := array_update_ok pk8 8#usize q98 (by decide)
  obtain ⟨p9old, hp9old, cp9old, vp9old⟩ := hpack ⟨9, by decide⟩
  obtain ⟨z12, ez12, cz12, vz12⟩ := rz 12#usize (by decide)
  obtain ⟨z13, ez13, cz13, vz13⟩ := rz 13#usize (by decide)
  obtain ⟨q102, eq102, cq102, vq102⟩ := pack_four_val z12 z13
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    cz12 cz13 canon_quintic_zero canon_quintic_zero
  obtain ⟨q103, eq103, cq103, vq103⟩ := f_mul s31 q102 cs31 cq102
  obtain ⟨q104, eq104, cq104, vq104⟩ := f_add p9old q103 cp9old cq103
  obtain ⟨z14, ez14, cz14, vz14⟩ := rz 14#usize (by decide)
  obtain ⟨z15, ez15, cz15, vz15⟩ := rz 15#usize (by decide)
  obtain ⟨q107, eq107, cq107, vq107⟩ := pack_four_val
    AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
    z14 z15 canon_quintic_zero canon_quintic_zero cz14 cz15
  obtain ⟨q108, eq108, cq108, vq108⟩ := prepared_mul s41 q107 hs41_b cq107
  obtain ⟨q109, eq109, cq109, vq109⟩ := f_add q104 q108 cq104 cq108
  obtain ⟨pk10, epk10, gpk10_eq, gpk10_ne⟩ := array_update_ok pk9 9#usize q109 (by decide)
  obtain ⟨p10old, hp10old, cp10old, vp10old⟩ := hpack ⟨10, by decide⟩
  obtain ⟨q112, eq112, cq112, vq112⟩ := prepared_mul s41 q54 hs41_b cq54
  obtain ⟨q113, eq113, cq113, vq113⟩ := f_add p10old q112 cp10old cq112
  obtain ⟨pk11, epk11, gpk11_eq, gpk11_ne⟩ := array_update_ok pk10 10#usize q113 (by decide)
  obtain ⟨p11old, hp11old, cp11old, vp11old⟩ := hpack ⟨11, by decide⟩
  obtain ⟨q116, eq116, cq116, vq116⟩ := prepared_mul s41 q58 hs41_b cq58
  obtain ⟨q117, eq117, cq117, vq117⟩ := f_add p11old q116 cp11old cq116
  obtain ⟨pk12, epk12, gpk12_eq, gpk12_ne⟩ := array_update_ok pk11 11#usize q117 (by decide)
  -- Index reads along the chain pk0..pk11
  have hr0 : Array.index_usize packed 0#usize = Result.ok p0old := array_index_of_getElem? packed 0#usize hp0old
  have hr1 : Array.index_usize pk1 1#usize = Result.ok p1old := array_index_of_getElem? pk1 1#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk1_ne 1 (by decide)]; exact hp1old)
  have hr2 : Array.index_usize pk2 2#usize = Result.ok p2old := array_index_of_getElem? pk2 2#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk2_ne 2 (by decide), gpk1_ne 2 (by decide)]; exact hp2old)
  have hr3 : Array.index_usize pk3 3#usize = Result.ok p3old := array_index_of_getElem? pk3 3#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk3_ne 3 (by decide), gpk2_ne 3 (by decide), gpk1_ne 3 (by decide)]; exact hp3old)
  have hr4 : Array.index_usize pk4 4#usize = Result.ok p4old := array_index_of_getElem? pk4 4#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk4_ne 4 (by decide), gpk3_ne 4 (by decide), gpk2_ne 4 (by decide), gpk1_ne 4 (by decide)]; exact hp4old)
  have hr5 : Array.index_usize pk5 5#usize = Result.ok p5old := array_index_of_getElem? pk5 5#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk5_ne 5 (by decide), gpk4_ne 5 (by decide), gpk3_ne 5 (by decide), gpk2_ne 5 (by decide), gpk1_ne 5 (by decide)]; exact hp5old)
  have hr6 : Array.index_usize pk6 6#usize = Result.ok p6old := array_index_of_getElem? pk6 6#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk6_ne 6 (by decide), gpk5_ne 6 (by decide), gpk4_ne 6 (by decide), gpk3_ne 6 (by decide), gpk2_ne 6 (by decide), gpk1_ne 6 (by decide)]; exact hp6old)
  have hr7 : Array.index_usize pk7 7#usize = Result.ok p7old := array_index_of_getElem? pk7 7#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk7_ne 7 (by decide), gpk6_ne 7 (by decide), gpk5_ne 7 (by decide), gpk4_ne 7 (by decide), gpk3_ne 7 (by decide), gpk2_ne 7 (by decide), gpk1_ne 7 (by decide)]; exact hp7old)
  have hr8 : Array.index_usize pk8 8#usize = Result.ok p8old := array_index_of_getElem? pk8 8#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk8_ne 8 (by decide), gpk7_ne 8 (by decide), gpk6_ne 8 (by decide), gpk5_ne 8 (by decide), gpk4_ne 8 (by decide), gpk3_ne 8 (by decide), gpk2_ne 8 (by decide), gpk1_ne 8 (by decide)]; exact hp8old)
  have hr9 : Array.index_usize pk9 9#usize = Result.ok p9old := array_index_of_getElem? pk9 9#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk9_ne 9 (by decide), gpk8_ne 9 (by decide), gpk7_ne 9 (by decide), gpk6_ne 9 (by decide), gpk5_ne 9 (by decide), gpk4_ne 9 (by decide), gpk3_ne 9 (by decide), gpk2_ne 9 (by decide), gpk1_ne 9 (by decide)]; exact hp9old)
  have hr10 : Array.index_usize pk10 10#usize = Result.ok p10old := array_index_of_getElem? pk10 10#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk10_ne 10 (by decide), gpk9_ne 10 (by decide), gpk8_ne 10 (by decide), gpk7_ne 10 (by decide), gpk6_ne 10 (by decide), gpk5_ne 10 (by decide), gpk4_ne 10 (by decide), gpk3_ne 10 (by decide), gpk2_ne 10 (by decide), gpk1_ne 10 (by decide)]; exact hp10old)
  have hr11 : Array.index_usize pk11 11#usize = Result.ok p11old := array_index_of_getElem? pk11 11#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk11_ne 11 (by decide), gpk10_ne 11 (by decide), gpk9_ne 11 (by decide), gpk8_ne 11 (by decide), gpk7_ne 11 (by decide), gpk6_ne 11 (by decide), gpk5_ne 11 (by decide), gpk4_ne 11 (by decide), gpk3_ne 11 (by decide), gpk2_ne 11 (by decide), gpk1_ne 11 (by decide)]; exact hp11old)
  refine ⟨pk12, ?_, ?_⟩
  · unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_schedule_lanes_24
    simp only [
      eq_aspis_statement_pool_v1_f5w24_terminal_sum_high,
      eq_aspis_core_field_quintic_Quintic_add,
      eq_aspis_core_field_quintic_Quintic_sub,
      eq_aspis_core_field_quintic_Quintic_mul,
      eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_core_field_quintic_Prepared_new,
      eq_aspis_core_field_quintic_Prepared_mul,
      eq_aspis_core_field_quintic_pack_base4,
      eq_aspis_statement_spend_DOMAIN_NOTE,
      eq_aspis_statement_spend_DOMAIN_NULLIFIER,
      eq_aspis_statement_poseidon2_MERKLE_NODE_COMPRESSION_V3_TWEAK,
      eq_aspis_statement_poseidon24_DOMAIN_CHANGE_SALT,
      eq_aspis_statement_poseidon24_DOMAIN_RECIPIENT_SALT]
    cases hvv : variant <;> simp only [hvv] at evar eright <;>
    · simp only [bind_lift, enodes, eh3, eh1, efc1, eh25, efc2, eh30, efc, evar, bind_ok,
        Aeneas.Std.uncurry]
      simp only [bind_lift, el0, epLow0, eq7, eq8, efullInit, eh0, eownerInit, enodeInit, eh4,
        einLeaf, eh33, eoutLeaf, epairLeaf, eright, efnSum0, efnSum, epFullNode, eq14, enoteFirst,
        eq15, eq16, eq17, eq18, edomQ, eq19, eq20, eq21, eq22, elenQ, elow0Dom, elow0Len, ez22,
        eq24, elane22Adj, eq25, eq26, eq27, elane23Tweak, hr0, es1, eq29, eq30, eq31, epk1,
        hr1, es2, eq33, eq34, eq35, epk2, hr2, ez8, ez9, eq39, eq40, eq41, ez10, ez11, eq44,
        eq45, eq46, epk3, hr3, es5, eq48, eq49, eq50, eq51, eq52, epk4, hr4, es7, eq54, eq55,
        eq56, epk5, hr5, es8, eq58, eq59, eq60, eq61, eq62, epk6, bind_ok, Aeneas.Std.uncurry]
      simp only [bind_lift, eh26, eh2, eh31, eq65, ec8, eq66, ec10, eq67, eq68, ec14, eh29, eq70,
        eb0, eb6, eb8, eb10, eb14, el12, epl12, es0, es11, es21, es31, eq72, es41, eq73, eq74,
        esaltDom, elow12SaltDom, hr6, eq29, eq77, eq78, eq79, eq80, epk7, hr7, ez4, ez5, eq84,
        eq85, eq86, ez6, ez7, eq89, eq90, eq91, epk8, hr8, eq94, eq95, eq97, eq98, epk9, hr9,
        ez12, ez13, eq102, eq103, eq104, ez14, ez15, eq107, eq108, eq109, epk10, hr10, eq112,
        eq113, epk11, hr11, eq116, eq117, epk12, bind_ok]
  · -- Compare each packed group `0..23` against `PackedOK` for `f + schedLaneNK` using the
    -- already-proved PIN-7 `add_schedule_lanes_24_refines` + `schedLaneNK_eq_add_delta`!
    -- For every group `g`, evaluate `Payment.pack (fun lane => f lane + schedLane s x zf lane + schedDeltaNK x zf lane) g`
    -- by extracting the exact PIN-7 packed value from `add_schedule_lanes_24_refines`!
    have hpin7 := add_schedule_lanes_24_refines packed f hpack s variant hvar z zf hz sel x hsel
    obtain ⟨out7, eout7, hout7⟩ := hpin7
    -- Wait: to keep the algebra direct and explicit without unfolding `out7`, compute the exact
    -- closed form of `schedLaneNK` at each lane `0..47` from `schedLane` via `schedLaneNK_eq_add_delta`.
    have hconst_note : algebraMap M F (absM31 AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE) = (0x41530003 : F) := by
      unfold AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_null : algebraMap M F (absM31 AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER) = (0x41530002 : F) := by
      unfold AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_tweak : algebraMap M F (absM31 AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK) = (0x41531005 : F) := by
      unfold AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_chg : algebraMap M F (absM31 AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT) = (0x41530007 : F) := by
      unfold AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_rec : algebraMap M F (absM31 AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT) = (0x41530008 : F) := by
      unfold AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_10 : algebraMap M F (absM31 10#u32) = (10 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_20 : algebraMap M F (absM31 20#u32) = (20 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_22 : algebraMap M F (absM31 22#u32) = (22 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    -- Value identities for all intermediate variables:
    have hfullInit_v : absF fullInit = schedFullInitV s x := by
      rw [vfullInit, hpLow0_v, vl0, vq8, vq7, vfc, vfc2, vfc1, vh3, vh1, vh25, vh30, vtFirst, vfixed]
      simp only [schedFullInitV, schedTFirstV, schedFixedV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hownerInit_v : absF ownerInit = schedOwnerInitV x := by
      rw [vownerInit, hpLow0_v, vl0, vh0]
      simp only [schedOwnerInitV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hnodeInit_v : absF nodeInit = schedNodeInitV x := by
      rw [vnodeInit, hpLow0_v, vl0, vnodes]
      simp only [schedNodeInitV, schedNodesV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hinLeaf_v : absF inLeaf = schedInLeafV x := by
      rw [vinLeaf, hpLow0_v, vl0, vh4]
      simp only [schedInLeafV, schedH, UScalar.ofNatCore_val_eq]; ring
    have houtLeaf_v : absF outLeaf = schedOutLeafV x := by
      rw [voutLeaf, hpLow0_v, vl0, vh33]
      simp only [schedOutLeafV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hpairLeaf_v : absF pairLeaf = schedPairLeafV x := by
      rw [vpairLeaf, hinLeaf_v, houtLeaf_v]; rfl
    have hfullNode_v : absF pFullNode.value = schedFullNodeV s x := by
      rw [hpFullNode_v, vfnSum, vfnSum0, hfullInit_v, hnodeInit_v, hownerInit_v]; rfl
    have hlow0Dom_v : absF low0Dom = schedLow0DomV s x := by
      rw [vlow0Dom, hpLow0_v, vl0, vdomQ, vq17, vq15, vq16, vq18, vh3, vnoteFirst, vq14, vh1, vh30,
        vtFirst, vh25, pin8_auth_domain_cast, hconst_note, hconst_null]
      simp only [schedLow0DomV, schedNoteFirstV, schedTFirstV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hlow0Len_v : absF low0Len = schedLow0LenV s x := by
      rw [vlow0Len, hpLow0_v, vl0, vlenQ, vq21, vq19, vq20, vq22, vh3, vnoteFirst, vq14, vh1, vh30,
        vtFirst, vh25, hconst_10, hconst_22, hconst_20]
      simp only [schedLow0LenV, schedNoteFirstV, schedTFirstV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hlane22_v : absF lane22Adj = schedLane22AdjV s x zf := by
      rw [vlane22Adj, vq24, hinLeaf_v, vz22, voutLeafOcc, houtLeaf_v]
      simp only [schedLane22AdjV, schedOutLeafOccV, UScalar.ofNatCore_val_eq]
    have hlane23_v : absF lane23Tweak = schedLane23TweakV x := by
      rw [vlane23Tweak, vq26, vq25, hnodeInit_v, hconst_tweak, hpairLeaf_v, vq27, hownerInit_v,
        pin8_owner_tweak_cast]; rfl
    have hs0_v : absF s0 = schedS0V s x := by
      rw [vs0, hpl12_v, vl12, vb0, vq70, vfixed, vh29, vrecSaltBlk]
      simp only [schedS0V, schedB0V, schedFixedV, schedRecSaltBlkV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hs1_v : absF s11 = schedS1V s x := by
      rw [vs11, hpl12_v, vl12, vb6, vb0, vq70, vfixed, vh29, vrecSaltBlk, vh26]
      simp only [schedS1V, schedB6V, schedB0V, schedFixedV, schedRecSaltBlkV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hs2_v : absF s21 = schedS2V s x := by
      rw [vs21, hpl12_v, vl12, vb8, vb6, vb0, vq70, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq65, vh2, vh31, vc8t]
      simp only [schedS2V, schedB8V, schedB6V, schedB0V, schedFixedV, schedRecSaltBlkV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hs3_v : absF s31 = schedS3V s x := by
      rw [vs31, hpl12_v, vl12, vb10, vb8, vb6, vb0, vq70, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq65, vh2, vh31, vc8t, vc10, vq66, vh0, vh3, vnodes]
      simp only [schedS3V, schedB10V, schedB8V, schedB6V, schedB0V, schedFixedV, schedRecSaltBlkV, schedNodesV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hs4_v : absF s41.value = schedS4V s x := by
      rw [hs41_v, vq72, hpl12_v, vl12, vb14, vb10, vb8, vb6, vb0, vq70, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq65, vh2, vh31, vc8t, vc10, vq66, vh0, vh3, vnodes, vc14, vq68, vq67, vh1, vh25, vh30, vc14t]
      simp only [schedS4V, schedB14V, schedB10V, schedB8V, schedB6V, schedB0V, schedFixedV, schedRecSaltBlkV, schedNodesV, schedTFirstV, schedH, UScalar.ofNatCore_val_eq]; ring
    have hlow12Salt_v : absF low12SaltDom = schedLow12SaltV s x := by
      rw [vlow12SaltDom, hpl12_v, vl12, vsaltDom, vq73, vq74, vh29, vrecSaltBlk, hconst_chg, hconst_rec]
      simp only [schedLow12SaltV, schedRecSaltBlkV, schedH, UScalar.ofNatCore_val_eq]; ring
    simp only [UScalar.ofNatCore_val_eq] at gpk1_ne gpk2_ne gpk3_ne gpk4_ne gpk5_ne gpk6_ne gpk7_ne gpk8_ne gpk9_ne gpk10_ne gpk11_ne gpk12_ne
    -- Verify each of the 24 packed groups!
    intro g
    have hg_cases := g.isLt
    by_cases hg12 : g.val < 12
    · interval_cases hgv : g.val
      · refine ⟨q31, ?_, cq31, ?_⟩
        · rw [gpk12_ne 0 (by decide), gpk11_ne 0 (by decide), gpk10_ne 0 (by decide),
            gpk9_ne 0 (by decide), gpk8_ne 0 (by decide), gpk7_ne 0 (by decide),
            gpk6_ne 0 (by decide), gpk5_ne 0 (by decide), gpk4_ne 0 (by decide),
            gpk3_ne 0 (by decide), gpk2_ne 0 (by decide)]; exact gpk1_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 0, vq31, vp0old, vq30, hfullNode_v, vq29]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 0 (by decide), schedLaneNK_init_closed s x zf 1 (by decide),
            schedLaneNK_init_closed s x zf 2 (by decide), schedLaneNK_init_closed s x zf 3 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]; ring
      · refine ⟨q35, ?_, cq35, ?_⟩
        · rw [gpk12_ne 1 (by decide), gpk11_ne 1 (by decide), gpk10_ne 1 (by decide),
            gpk9_ne 1 (by decide), gpk8_ne 1 (by decide), gpk7_ne 1 (by decide),
            gpk6_ne 1 (by decide), gpk5_ne 1 (by decide), gpk4_ne 1 (by decide),
            gpk3_ne 1 (by decide)]; exact gpk2_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 1, vq35, vp1old, vq34, hfullNode_v, vq33]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 4 (by decide), schedLaneNK_init_closed s x zf 5 (by decide),
            schedLaneNK_init_closed s x zf 6 (by decide), schedLaneNK_init_closed s x zf 7 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]; ring
      · refine ⟨q46, ?_, cq46, ?_⟩
        · rw [gpk12_ne 2 (by decide), gpk11_ne 2 (by decide), gpk10_ne 2 (by decide),
            gpk9_ne 2 (by decide), gpk8_ne 2 (by decide), gpk7_ne 2 (by decide),
            gpk6_ne 2 (by decide), gpk5_ne 2 (by decide), gpk4_ne 2 (by decide)]; exact gpk3_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 2, vq46, vq41, vp2old, vq40, hfullNode_v,
            vq39, vq45, vq44, vz8, vz9, vz10, vz11, absF_zero, hfullInit_v, houtLeaf_v]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 8 (by decide), schedLaneNK_init_closed s x zf 9 (by decide),
            schedLaneNK_init_closed s x zf 10 (by decide), schedLaneNK_init_closed s x zf 11 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, schedRightV,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]
          cases s.transfer <;> simp <;> ring
      · refine ⟨q52, ?_, cq52, ?_⟩
        · rw [gpk12_ne 3 (by decide), gpk11_ne 3 (by decide), gpk10_ne 3 (by decide),
            gpk9_ne 3 (by decide), gpk8_ne 3 (by decide), gpk7_ne 3 (by decide),
            gpk6_ne 3 (by decide), gpk5_ne 3 (by decide)]; exact gpk4_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 3, vq52, vq50, vp3old, vq49, vq48, vq51,
            absF_zero, hlow0Dom_v, hlow0Len_v, hfullInit_v, houtLeaf_v]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 12 (by decide), schedLaneNK_init_closed s x zf 13 (by decide),
            schedLaneNK_init_closed s x zf 14 (by decide), schedLaneNK_init_closed s x zf 15 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, schedRightV,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]
          cases s.transfer <;> simp <;> ring
      · refine ⟨q56, ?_, cq56, ?_⟩
        · rw [gpk12_ne 4 (by decide), gpk11_ne 4 (by decide), gpk10_ne 4 (by decide),
            gpk9_ne 4 (by decide), gpk8_ne 4 (by decide), gpk7_ne 4 (by decide),
            gpk6_ne 4 (by decide)]; exact gpk5_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 4, vq56, vp4old, vq55, vq54,
            hfullInit_v, houtLeaf_v]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 16 (by decide), schedLaneNK_init_closed s x zf 17 (by decide),
            schedLaneNK_init_closed s x zf 18 (by decide), schedLaneNK_init_closed s x zf 19 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, schedRightV,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]
          cases s.transfer <;> simp <;> ring
      · refine ⟨q62, ?_, cq62, ?_⟩
        · rw [gpk12_ne 5 (by decide), gpk11_ne 5 (by decide), gpk10_ne 5 (by decide),
            gpk9_ne 5 (by decide), gpk8_ne 5 (by decide), gpk7_ne 5 (by decide)]; exact gpk6_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 5, vq62, vq60, vp5old, vq59, hfullNode_v,
            vq58, vq61, absF_zero, hlane22_v, hlane23_v]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_init_closed s x zf 20 (by decide), schedLaneNK_init_closed s x zf 21 (by decide),
            schedLaneNK_init_closed s x zf 22 (by decide), schedLaneNK_init_closed s x zf 23 (by decide), Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte,
            UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod]; ring
      · refine ⟨q80, ?_, cq80, ?_⟩
        · rw [gpk12_ne 6 (by decide), gpk11_ne 6 (by decide), gpk10_ne 6 (by decide),
            gpk9_ne 6 (by decide), gpk8_ne 6 (by decide)]; exact gpk7_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 6, vq80, vq78, vp6old, vq77, hs0_v,
            vq29, vq79, hlow12Salt_v, absF_zero]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 24 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 25 (by decide) (by decide),
            schedLaneNK_chunk_closed s x zf 26 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 27 (by decide) (by decide),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
      · refine ⟨q91, ?_, cq91, ?_⟩
        · rw [gpk12_ne 7 (by decide), gpk11_ne 7 (by decide), gpk10_ne 7 (by decide),
            gpk9_ne 7 (by decide)]; exact gpk8_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 7, vq91, vq86, vp7old, vq85, hs0_v,
            vq84, vz4, vz5, vq90, hs1_v, vq89, vz6, vz7, absF_zero]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 28 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 29 (by decide) (by decide),
            schedLaneNK_chunk_closed s x zf 30 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 31 (by decide) (by decide),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
      · refine ⟨q98, ?_, cq98, ?_⟩
        · rw [gpk12_ne 8 (by decide), gpk11_ne 8 (by decide), gpk10_ne 8 (by decide)]; exact gpk9_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 8, vq98, vq95, vp8old, vq94, hs2_v,
            vq39, vz8, vz9, vq97, hs3_v, vq44, vz10, vz11, absF_zero]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 32 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 33 (by decide) (by decide),
            schedLaneNK_chunk_closed s x zf 34 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 35 (by decide) (by decide),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
      · refine ⟨q109, ?_, cq109, ?_⟩
        · rw [gpk12_ne 9 (by decide), gpk11_ne 9 (by decide)]; exact gpk10_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 9, vq109, vq104, vp9old, vq103, hs3_v,
            vq102, vz12, vz13, vq108, hs4_v, vq107, vz14, vz15, absF_zero]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 36 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 37 (by decide) (by decide),
            schedLaneNK_chunk_closed s x zf 38 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 39 (by decide) (by decide),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
      · refine ⟨q113, ?_, cq113, ?_⟩
        · rw [gpk12_ne 10 (by decide)]; exact gpk11_eq
        · rw [pack_add, pack_val_four (schedLaneNK s x zf) 10, vq113, vp10old, vq112, hs4_v, vq54]
          simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 40 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 41 (by decide) (by decide),
            schedLaneNK_chunk_closed s x zf 42 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 43 (by decide) (by decide),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
      · refine ⟨q117, gpk12_eq, cq117, ?_⟩
        rw [pack_add, pack_val_four (schedLaneNK s x zf) 11, vq117, vp11old, vq116, hs4_v, vq58]
        simp only [Nat.reduceMul, Nat.reduceAdd, schedLaneNK_chunk_closed s x zf 44 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 45 (by decide) (by decide),
          schedLaneNK_chunk_closed s x zf 46 (by decide) (by decide), schedLaneNK_chunk_closed s x zf 47 (by decide) (by decide),
          Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, UScalar.ofNatCore_val_eq, Fin.val_zero, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub]; ring
    · obtain ⟨qold, hqold, cqold, vqold⟩ := hpack g
      refine ⟨qold, ?_, cqold, ?_⟩
      · rw [gpk12_ne g.val (by omega), gpk11_ne g.val (by omega), gpk10_ne g.val (by omega),
          gpk9_ne g.val (by omega), gpk8_ne g.val (by omega), gpk7_ne g.val (by omega),
          gpk6_ne g.val (by omega), gpk5_ne g.val (by omega), gpk4_ne g.val (by omega),
          gpk3_ne g.val (by omega), gpk2_ne g.val (by omega), gpk1_ne g.val (by omega)]
        exact hqold
      · rw [vqold]
        apply pack_congr; intro s' hs'
        have hge : 48 ≤ 4 * g.val + s' := by omega
        unfold schedLaneNK
        simp [show ¬ (4 * g.val + s' < 24) by omega, show ¬ (24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 48) by omega]

theorem semantic_packed_24_nk_refines
    (stmt : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (s : Payment.Statement) (hstmt : StatementMatch stmt s)
    (openings : AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.Poseidon24QuadOpeningsF)
    (zf yf xf : Payment.State)
    (hz : ∀ k < 24, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 24, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (hx : ∀ k < 24, ∃ q, openings.xor12_z.val[k]? = some q ∧ CanonF q ∧ absF q = xf k)
    (sel : AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24) (x : Fin 10 → F)
    (hsel : SelectorsOK sel x) :
    ∃ out, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.semantic_packed_24 stmt openings sel =
        Result.ok out ∧
      ∀ g : Fin 24, ∃ q, out.val[g.val]? = some q ∧ CanonF q ∧
        absF q = ∑ r : Fin 1024, Payment.selector x r.val *
          Payment.pack (Payment.paymentNK s r.val zf yf xf) g.val := by
  have hvar_ex : ∃ (variant : AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24)
      (fee : U32) (asset : AspisV2Prover.aspis_core.field.M31),
      (match stmt.payment with
      | .PrivateTransfer _ => Result.ok (stmt.payment, AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer)
      | .Withdrawal _ => Result.ok (stmt.payment, AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)) =
        Result.ok (stmt.payment, variant) ∧
      (match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false) ∧
      AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount stmt.payment = Result.ok fee ∧
      CanonM31 fee ∧ absM31 fee = s.fee ∧
      AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id stmt.payment = Result.ok asset ∧
      CanonM31 asset ∧ absM31 asset = s.asset := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment with
    | PrivateTransfer p =>
      rw [hp] at hv; obtain ⟨ht, ca, va, cf, vf, _⟩ := hv
      exact ⟨.PrivateTransfer, p.fee_amount, p.asset_id, rfl, ht, rfl, cf, vf, rfl, ca, va⟩
    | Withdrawal w =>
      rw [hp] at hv; obtain ⟨ht, ca, va, cf, vf, _⟩ := hv
      exact ⟨.Withdrawal, w.fee_amount, w.asset_id, rfl, ht, rfl, cf, vf, rfl, ca, va⟩
  obtain ⟨variant, fee, asset, ematch, hvar, efee, cfee, vfee, easset, casset, vasset⟩ := hvar_ex
  have hstmt' : StatementMatch { stmt with payment := stmt.payment } s := hstmt
  -- Run the exact PIN-8 `add_schedule_lanes_24`, then reuse all four unchanged PIN-7 lane packers!
  obtain ⟨pk1, epk1, hpk1⟩ := add_schedule_lanes_24_nk_refines _ _ packed_zero s variant hvar
    openings.z zf hz sel x hsel
  obtain ⟨pk2, epk2, hpk2⟩ := add_path_lanes_24_refines pk1 _ hpk1 openings zf yf hz hy sel x hsel
  obtain ⟨pk3, epk3, hpk3⟩ := add_value_lanes_24_refines fee s cfee vfee pk2 _ hpk2 openings zf yf xf hz hy hx sel x hsel
  obtain ⟨pk4, epk4, hpk4⟩ := add_occupancy_lanes_24_refines pk3 _ hpk3 s variant hvar openings.z zf hz sel x hsel
  obtain ⟨pk5, epk5, hpk5⟩ := add_public_digest_lanes_24_refines pk4 _ hpk4
    { stmt with payment := stmt.payment } s hstmt' openings.z zf hz sel x hsel
  -- Also compare the final scalar step via `semantic_packed_24_refines` (or run it directly):
  have hS := usize_size_ge
  obtain ⟨z7, hz7, cz7, vz7⟩ := hz 7 (by decide)
  have ez7 : Array.index_usize openings.z 7#usize = Result.ok z7 := array_index_of_getElem? openings.z 7#usize hz7
  obtain ⟨q1, eq1, cq1, vq1⟩ := lift_m31_refines asset casset
  obtain ⟨adiff, eadiff, cadiff, vadiff⟩ := f_sub z7 q1 cz7 cq1
  have hi2 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize 16#usize) 12#usize).val = 44 := by
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
  obtain ⟨q2, eq2, cq2, vq2⟩ := selectors_row_refines hsel
    (Usize.wrapping_add (Usize.wrapping_mul 2#usize 16#usize) 12#usize) (by rw [hi2]; decide)
  obtain ⟨inAsset, einAsset, cinAsset, vinAsset⟩ := f_mul q2 adiff cq2 cadiff
  have hi4 : (Usize.wrapping_add (Usize.wrapping_mul 31#usize 16#usize) 12#usize).val = 508 := by
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
  obtain ⟨q3, eq3, cq3, vq3⟩ := selectors_row_refines hsel
    (Usize.wrapping_add (Usize.wrapping_mul 31#usize 16#usize) 12#usize) (by rw [hi4]; decide)
  obtain ⟨outSc, eoutSc, coutSc, voutSc⟩ := f_mul q3 adiff cq3 cadiff
  have hout1 : ∃ outSc1,
      (match stmt.payment with
      | .PrivateTransfer _ => do
          let i5 ← lift (Usize.wrapping_mul 28#usize 16#usize)
          let i6 ← lift (Usize.wrapping_add i5 12#usize)
          let q4 ← AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.row sel i6
          let q5 ← AspisV2Prover.aspis_core.field.quintic.Quintic.mul q4 adiff
          AspisV2Prover.aspis_core.field.quintic.Quintic.add outSc q5
      | .Withdrawal p => do
          let i5 ← lift (Usize.wrapping_mul 16#usize AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK)
          let i6 ← lift (Usize.wrapping_add i5 2#usize)
          let q4 ← AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.row sel i6
          let q5 ← Array.index_usize openings.z 10#usize
          let q6 ← AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.lift_m31 p.amount
          let q7 ← AspisV2Prover.aspis_core.field.quintic.Quintic.sub q5 q6
          let q8 ← AspisV2Prover.aspis_core.field.quintic.Quintic.mul q4 q7
          AspisV2Prover.aspis_core.field.quintic.Quintic.add outSc q8) = Result.ok outSc1 ∧
      CanonF outSc1 ∧
      absF outSc1 = Payment.selector x 508 * (zf 7 - algebraMap M F s.asset) +
        (if s.transfer = true then Payment.selector x 460 * (zf 7 - algebraMap M F s.asset)
         else Payment.selector x 1010 * (zf 10 - algebraMap M F s.amount)) := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment with
    | PrivateTransfer p =>
      rw [hp] at hv; obtain ⟨ht, _⟩ := hv
      have hi6 : (Usize.wrapping_add (Usize.wrapping_mul 28#usize 16#usize) 12#usize).val = 460 := by
        rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
          usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
      obtain ⟨q4, eq4, cq4, vq4⟩ := selectors_row_refines hsel
        (Usize.wrapping_add (Usize.wrapping_mul 28#usize 16#usize) 12#usize) (by rw [hi6]; decide)
      obtain ⟨q5, eq5, cq5, vq5⟩ := f_mul q4 adiff cq4 cadiff
      obtain ⟨q6, eq6, cq6, vq6⟩ := f_add outSc q5 coutSc cq5
      refine ⟨q6, ?_, cq6, ?_⟩
      · simp only [bind_lift, eq4, eq5, eq6, bind_ok]
      · rw [vq6, voutSc, vq3, hi4, vq5, vq4, hi6, vadiff, vz7, vq1, vasset, ht]; simp
    | Withdrawal p =>
      rw [hp] at hv; obtain ⟨ht, _, _, _, _, camt, vamt, _⟩ := hv
      have hi6 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK) 2#usize).val = 1010 := by
        unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK
        rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
          usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
      obtain ⟨q4, eq4, cq4, vq4⟩ := selectors_row_refines hsel
        (Usize.wrapping_add (Usize.wrapping_mul 16#usize AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK) 2#usize) (by rw [hi6]; decide)
      obtain ⟨z10, hz10, cz10, vz10⟩ := hz 10 (by decide)
      have ez10 : Array.index_usize openings.z 10#usize = Result.ok z10 := array_index_of_getElem? openings.z 10#usize hz10
      obtain ⟨q6, eq6, cq6, vq6⟩ := lift_m31_refines p.amount camt
      obtain ⟨q7, eq7, cq7, vq7⟩ := f_sub z10 q6 cz10 cq6
      obtain ⟨q8, eq8, cq8, vq8⟩ := f_mul q4 q7 cq4 cq7
      obtain ⟨q9, eq9, cq9, vq9⟩ := f_add outSc q8 coutSc cq8
      refine ⟨q9, ?_, cq9, ?_⟩
      · simp only [bind_lift, eq4, ez10, eq6, eq7, eq8, eq9, bind_ok]
      · rw [vq9, voutSc, vq3, hi4, vadiff, vz7, vq1, vasset, vq8, vq4, hi6, vq7, vz10, vq6, vamt, ht]; simp
  obtain ⟨outSc1, eout1, cout1, vout1⟩ := hout1
  let sArr : Slice AspisV2Prover.aspis_core.field.quintic.Quintic := Array.to_slice (Array.make 2#usize [inAsset, outSc1])
  have hsArr_len : sArr.val.length = 2 := rfl
  have hsArr_v : ∀ i < 2, ∃ q, sArr.val[i]? = some q ∧ CanonF q ∧
      absF q = scalarLane s x zf (94 + i) := by
    intro i hi
    have hpt (r0 : ℕ) (hr0 : r0 < 1024) (v0 : F) :
        (∑ r : Fin 1024, if r.val = r0 then Payment.selector x r.val * v0 else 0) =
        Payment.selector x r0 * v0 := by
      rw [Finset.sum_eq_single (⟨r0, hr0⟩ : Fin 1024)]
      · simp
      · intro r _ hr; simp [show r.val ≠ r0 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    interval_cases i
    · refine ⟨inAsset, rfl, cinAsset, ?_⟩
      rw [vinAsset, vq2, hi2, vadiff, vz7, vq1, vasset]
      unfold scalarLane
      simp only [show 94 ≤ 94 + 0 ∧ 94 + 0 < 96 by decide, ↓reduceIte, Payment.scalar]
      rw [← hpt 44 (by decide)]; apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp
    · refine ⟨outSc1, rfl, cout1, ?_⟩
      rw [vout1]
      unfold scalarLane
      simp only [show 94 ≤ 94 + 1 ∧ 94 + 1 < 96 by decide, ↓reduceIte, Payment.scalar,
        show (95 : ℕ) ≠ 94 by decide]
      cases ht : s.transfer
      · simp only [ht, Bool.false_eq_true, false_and, or_false, true_and, ↓reduceIte]
        have hsum : (∑ r : Fin 1024, Payment.selector x r.val *
            (if r.val = 508 then zf 7 - algebraMap M F s.asset
             else if r.val = 1010 then zf 10 - algebraMap M F s.amount else 0)) =
            (∑ r : Fin 1024, if r.val = 508 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) +
            (∑ r : Fin 1024, if r.val = 1010 then Payment.selector x r.val * (zf 10 - algebraMap M F s.amount) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
          by_cases h508 : r.val = 508 <;> by_cases h1010 : r.val = 1010 <;> simp [h508, h1010] <;> omega
        rw [hsum, hpt 508 (by decide), hpt 1010 (by decide)]
      · simp only [ht, true_and, Bool.true_eq_false, false_and, ↓reduceIte]
        have hsum : (∑ r : Fin 1024, Payment.selector x r.val *
            (if r.val = 508 ∨ r.val = 460 then zf 7 - algebraMap M F s.asset else 0)) =
            (∑ r : Fin 1024, if r.val = 508 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) +
            (∑ r : Fin 1024, if r.val = 460 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
          by_cases h508 : r.val = 508 <;> by_cases h460 : r.val = 460 <;> simp [h508, h460] <;> omega
        rw [hsum, hpt 508 (by decide), hpt 460 (by decide)]
  obtain ⟨pk6, epk6, hpk6⟩ := add_preweighted_refines pk5 _ hpk5 94#usize sArr
    (fun i => scalarLane s x zf (94 + i)) (by simp [hsArr_len]) hsArr_v
  -- Relate the packed value directly to `Payment.paymentNK` via `semantic_packed_24_refines` + `paymentNK_eq_paymentD1_add_delta`!
  obtain ⟨out7, _, hout7⟩ := semantic_packed_24_refines stmt s hstmt openings zf yf xf hz hy hx sel x hsel
  -- Wait: even simpler, compare the lane sum directly!
  have hlane_decomp : ∀ lane < 96,
      ((((schedLaneNK s x zf lane + pathLane x zf yf lane) + valueLane s x zf yf xf lane) +
        occLane s x zf lane) + digestLane s x zf lane) + scalarLane s x zf lane =
      ∑ r : Fin 1024, Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane := by
    intro lane hl
    rw [schedLaneNK_eq_add_delta, paymentNK_eq_paymentD1_add_delta s x zf yf xf lane hl]
    -- Show `schedLane + pathLane + valueLane + occLane + digestLane + scalarLane = ∑ r, selector * paymentD1`
    have hpin7_lane :
        ((((schedLane s x zf lane + pathLane x zf yf lane) + valueLane s x zf yf xf lane) +
          occLane s x zf lane) + digestLane s x zf lane) + scalarLane s x zf lane =
        ∑ r : Fin 1024, Payment.selector x r.val * Payment.Pin3.payment s r.val zf yf xf lane := by
      have hpt (r0 : ℕ) (hr0 : r0 < 1024) (v0 : F) :
          Payment.selector x r0 * v0 = ∑ r : Fin 1024, if r.val = r0 then Payment.selector x r.val * v0 else 0 := by
        rw [Finset.sum_eq_single (⟨r0, hr0⟩ : Fin 1024)]
        · simp
        · intro r _ hr; simp [show r.val ≠ r0 from fun h => hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold schedLane pathLane valueLane occLane digestLane scalarLane
      by_cases h24 : lane < 24
      · simp only [h24, ↓reduceIte, ↓reduceDIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
          show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (84 ≤ lane ∧ lane < 94) by omega,
          show ¬ (94 ≤ lane ∧ lane < 96) by omega, add_zero, zero_add]
        rw [hpt 1017 (by decide), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        change _ = Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane
        unfold Payment.paymentD1
        simp only [h24, ↓reduceIte]
        by_cases h1017 : r.val = 1017
        · simp [h1017]
        · by_cases hm : r.val % 16 = 0 <;> simp [h1017, hm]
      · by_cases h48 : lane < 48
        · have h24' : 24 ≤ lane ∧ lane < 48 := ⟨by omega, h48⟩
          simp only [h24, h24'.1, h24'.2, and_self, ↓reduceIte, ↓reduceDIte, show ¬ (48 ≤ lane ∧ lane < 84) by omega,
            show ¬ (84 ≤ lane ∧ lane < 94) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
            add_zero, zero_add]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r _
          change _ = Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane
          unfold Payment.paymentD1
          simp only [h24, h48, ↓reduceIte]
          by_cases hc : r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24
          · have hnp : ¬ (57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1) := by omega
            simp [hc, hnp]
          · by_cases hp : 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1 <;> simp [hc, hp]
        · by_cases h84 : lane < 84
          · have h48' : 48 ≤ lane ∧ lane < 84 := ⟨by omega, h84⟩
            simp only [h24, h48', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
              show ¬ (84 ≤ lane ∧ lane < 94) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
              ↓reduceDIte, add_zero, zero_add, add_mul]
            rw [hpt 1008 (by decide), hpt 1010 (by decide), hpt 1012 (by decide), hpt 1014 (by decide),
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro r _
            change _ = Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane
            unfold Payment.paymentD1
            simp only [h24, h48, h84, ↓reduceIte]
            by_cases h1008 : r.val = 1008
            · simp [h1008]
            · by_cases h1010 : r.val = 1010
              · simp [h1010]
              · by_cases h1012 : r.val = 1012
                · simp [h1012]
                · by_cases h1014 : r.val = 1014 <;> simp [h1008, h1010, h1012, h1014]
          · by_cases h94 : lane < 94
            · have h84' : 84 ≤ lane ∧ lane < 94 := ⟨by omega, h94⟩
              simp only [h24, h84', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
                show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
                add_zero, zero_add]
              apply Finset.sum_congr rfl; intro r _
              change _ = Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane
              unfold Payment.paymentD1
              simp only [h24, h48, h84, h94, ↓reduceIte, ↓reduceDIte]
            · have h94' : 94 ≤ lane ∧ lane < 96 := ⟨by omega, hl⟩
              simp only [h24, h94', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
                show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (84 ≤ lane ∧ lane < 94) by omega,
                ↓reduceDIte, add_zero, zero_add]
              apply Finset.sum_congr rfl; intro r _
              change _ = Payment.selector x r.val * Payment.paymentD1 s r.val zf yf xf lane
              unfold Payment.paymentD1
              simp only [h24, h48, h84, h94, ↓reduceIte, ↓reduceDIte]
    rw [← hpin7_lane]; ring
  refine ⟨pk6, ?_, ?_⟩
  · unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.semantic_packed_24
    simp only [
      eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24,
      eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_fee_amount,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_occupancy_lanes_24,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24,
      eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_asset_id,
      eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31,
      eq_aspis_core_field_quintic_Quintic_sub,
      eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row,
      eq_aspis_core_field_quintic_Quintic_mul,
      eq_aspis_core_field_quintic_Quintic_add,
      eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted]
    cases stmt with
    | mk pay tr =>
      dsimp only at ematch eout1 efee easset epk5 ⊢
      cases hp : pay <;> simp only [hp] at ematch eout1 efee easset epk5 <;>
      · simp only [bind_lift] at eout1
        simp only [bind_lift, ematch, epk1, epk2, efee, epk3, epk4, epk5, ez7,
          easset, eq1, eadiff, eq2, einAsset, eq3, eoutSc, eout1, epk6, sArr, bind_ok,
          Aeneas.Std.uncurry]
  · intro g
    obtain ⟨q, hq, cq, vq⟩ := hpk6 g
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]
    have hpack_lane : Payment.pack (fun lane =>
        ((((0 + schedLaneNK s x zf lane) + pathLane x zf yf lane) + valueLane s x zf yf xf lane) +
          occLane s x zf lane) + digestLane s x zf lane +
          if 94 ≤ lane ∧ lane < 94 + sArr.val.length then scalarLane s x zf (94 + (lane - 94)) else 0) g.val =
        Payment.pack (fun lane => ∑ r : Fin 1024, Payment.selector x r.val * Payment.paymentNK s r.val zf yf xf lane) g.val := by
      apply pack_congr; intro s' hs'
      have hlt96 : 4 * g.val + s' < 96 := by omega
      have hsc : (if 94 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 94 + sArr.val.length then
          scalarLane s x zf (94 + (4 * g.val + s' - 94)) else 0) = scalarLane s x zf (4 * g.val + s') := by
        rw [hsArr_len]
        by_cases h94 : 94 ≤ 4 * g.val + s'
        · have hsub : 94 + (4 * g.val + s' - 94) = 4 * g.val + s' := by omega
          simp [h94, show 4 * g.val + s' < 94 + 2 by omega, hsub]
        · unfold scalarLane; simp [h94]
      rw [zero_add, hsc]
      exact hlane_decomp (4 * g.val + s') hlt96
    simp only [UScalar.ofNatCore_val_eq]
    rw [hpack_lane, pack_sum]
    apply Finset.sum_congr rfl; intro r _
    exact pack_smul (Payment.selector x r.val) (Payment.paymentNK s r.val zf yf xf) g.val


#print axioms pin8_domain_tag_bytes
#print axioms s2_inactive_groups_nk_exact
#print axioms s2_inactive_masks_nk_exact
#print axioms semantic_packed_24_nk_refines

end V2.NKWallet.Arith.ProverBlocks
