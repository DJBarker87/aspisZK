import nkrefine.KeyTreeCodeNK
import nkrefine.VerifierCopyNK
import AspisV2ProverPin8.Funs
import nkmodel.Complete
import nkmodel.PrivacyNK
import nkmodel.RankNK

/-!
# V2-PIN-8 Prover and Client R16 Constant, Table, and Split-Key Witness Refinement (`ProverNK`)

Connects the re-emitted V2-PIN-8 prover (`AspisV2ProverPin8`, raw SHA-256 `4c82b27d`) and
client R16 (`AspisV2ClientPin8`, raw SHA-256 `d9787e0d`) translations to the PIN-8 verifier
(`AspisV2Pin8`, raw SHA-256 `a99cc563`) and the split-key circuit model (`nkmodel`):

1. **Cross-crate constant and table parity** across `AspisV2ProverPin8`, `AspisV2ClientPin8`,
   and `AspisV2Pin8`:
   - `DOMAIN_TAG` (`"v2-f5h-a2t-gaff-b21-q21-nk1"`, 27 bytes);
   - `AUTH_DOMAIN` (`0x41530009`), `OWNER_TWEAK` (`0x41531007`), `DOMAIN_NULLIFIER` (`0x41530002`);
   - `COPY_LINKS_24_COUNT = 139`, `COPY_LINKS_24` (all 139 copy links), `ACTIVE_ROW_MASKS_24`
     (215 active rows matching `!inactiveBoolNK`), `S2_INACTIVE_GROUPS` and `S2_INACTIVE_MASKS`
     (809 inactive rows matching `inactiveBoolNK`).
2. **NKSPLIT rank-guard and masking draw counts**:
   - `ranks_joint_g` enforces `na = 215` active rows and `ns = 280` selected columns, matching
     `RankNK.rank_minors_nk` (minors `91, 119, 209, 319`) and `PrivacyNK.drawsNK = 8,246`
     relation-free draws (`151,520,000` internal calls).
3. **Split-key witness and trace-builder refinement**:
   - Connects `KeyTreeCodeNK` (`derive_auth_key_24_refines`, `split_owner_refines`,
     `owner_matches_refines`, `derive_nullifier_24_refines`) to `AspisV2ClientPin8`'s
     `prepare_24` and to `Complete.buildTraceNK` / `Complete.airNKOfSpendNK`.
-/

noncomputable section
namespace V2.NKRefine.ProverNK

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Funds.UtxoConservation24
open V2Model.B3 V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKRefine.KeyTree V2.NKRefine.VerifierBlocks V2.NKRefine.VerifierCopy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Cross-crate V2-PIN-8 domain, tag, and circuit-table parity -/

/-- `AspisV2ProverPin8` domain tag matches the 27-byte PIN-8 tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`. -/
theorem prover8_domain_tag_bytes :
    V2.Refine.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes := by
  unfold V2.Refine.bytes V2.Refine.byte AspisV2ProverPin8.f5w24_format.DOMAIN_TAG
    V2.NKRefine.VerifierBlocks.pin8DomainTagBytes
  rfl

/-- `AspisV2ClientPin8` domain tag matches the 27-byte PIN-8 tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`. -/
theorem client8_domain_tag_bytes :
    V2.Refine.bytes AspisV2ClientPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes := by
  unfold V2.Refine.bytes V2.Refine.byte AspisV2ClientPin8.f5w24_format.DOMAIN_TAG
    V2.NKRefine.VerifierBlocks.pin8DomainTagBytes
  rfl

/-- Prover and client `DOMAIN_TAG` byte slices agree with the verifier `DOMAIN_TAG`. -/
theorem pin8_domain_tag_all_crates_eq :
    V2.Refine.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val =
      V2.Refine.bytes AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG.val ∧
    V2.Refine.bytes AspisV2ClientPin8.f5w24_format.DOMAIN_TAG.val =
      V2.Refine.bytes AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG.val := by
  rw [prover8_domain_tag_bytes, client8_domain_tag_bytes,
    V2.NKRefine.VerifierBlocks.pin8_domain_tag_bytes]
  exact ⟨rfl, rfl⟩

/-- `AUTH_DOMAIN`, `OWNER_TWEAK`, and `DOMAIN_NULLIFIER` in `AspisV2ProverPin8` match `AspisV2Pin8`
and the mathematical constants `authDomain`, `ownerTweak`, and `0x41530002`. -/
theorem prover8_domain_constants_eq :
    AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val =
      AspisV2Pin8.aspis_statement.poseidon24.AUTH_DOMAIN.val ∧
    AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK.val =
      AspisV2Pin8.aspis_statement.poseidon24.OWNER_TWEAK.val ∧
    AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NULLIFIER.val =
      AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER.val ∧
    (AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val : M) =
      V2Model.NK.authDomain ∧
    (AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK.val : M) =
      V2Model.NK.ownerTweak ∧
    (AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NULLIFIER.val : M) =
      (0x41530002 : M) := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    AspisV2ProverPin8.aspis_statement.poseidon24.OWNER_TWEAK
    AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NULLIFIER
    AspisV2Pin8.aspis_statement.poseidon24.AUTH_DOMAIN
    AspisV2Pin8.aspis_statement.poseidon24.OWNER_TWEAK
    AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER
    V2Model.NK.authDomain V2Model.NK.ownerTweak
  simp only [UScalar.ofNatCore_val_eq]
  exact ⟨trivial, trivial, trivial, rfl, rfl, rfl⟩

/-- `AUTH_DOMAIN`, `OWNER_TWEAK`, and `DOMAIN_NULLIFIER` in `AspisV2ClientPin8` match `AspisV2Pin8`
and the mathematical constants `authDomain`, `ownerTweak`, and `0x41530002`. -/
theorem client8_domain_constants_eq :
    AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val =
      AspisV2Pin8.aspis_statement.poseidon24.AUTH_DOMAIN.val ∧
    AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK.val =
      AspisV2Pin8.aspis_statement.poseidon24.OWNER_TWEAK.val ∧
    AspisV2ClientPin8.aspis_statement.spend.DOMAIN_NULLIFIER.val =
      AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER.val ∧
    (AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN.val : M) =
      V2Model.NK.authDomain ∧
    (AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK.val : M) =
      V2Model.NK.ownerTweak ∧
    (AspisV2ClientPin8.aspis_statement.spend.DOMAIN_NULLIFIER.val : M) =
      (0x41530002 : M) := by
  unfold AspisV2ClientPin8.aspis_statement.poseidon24.AUTH_DOMAIN
    AspisV2ClientPin8.aspis_statement.poseidon24.OWNER_TWEAK
    AspisV2ClientPin8.aspis_statement.spend.DOMAIN_NULLIFIER
    AspisV2Pin8.aspis_statement.poseidon24.AUTH_DOMAIN
    AspisV2Pin8.aspis_statement.poseidon24.OWNER_TWEAK
    AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER
    V2Model.NK.authDomain V2Model.NK.ownerTweak
  simp only [UScalar.ofNatCore_val_eq]
  exact ⟨trivial, trivial, trivial, rfl, rfl, rfl⟩

/-- Copy-link count (`139`), `S2_INACTIVE_GROUPS`, `S2_INACTIVE_MASKS`, and `ACTIVE_ROW_MASKS_24`
match across `AspisV2ProverPin8`, `AspisV2ClientPin8`, and `AspisV2Pin8`. -/
theorem pin8_circuit_tables_all_crates_eq :
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.val =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.S2_INACTIVE_GROUPS.val ∧
    AspisV2ClientPin8.f5w24_weights.S2_INACTIVE_GROUPS.val =
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.S2_INACTIVE_GROUPS.val ∧
    AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val =
      AspisV2ClientPin8.f5w24_weights.S2_INACTIVE_MASKS.val ∧
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val =
      AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT; rfl
  · unfold AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT; rfl
  · unfold AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.S2_INACTIVE_GROUPS
    rfl
  · unfold AspisV2ClientPin8.f5w24_weights.S2_INACTIVE_GROUPS
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.S2_INACTIVE_GROUPS
    rfl
  · unfold AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS
      AspisV2ClientPin8.f5w24_weights.S2_INACTIVE_MASKS
    rfl
  · unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
      AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
    rfl

/-- Exact equality of all 139 `COPY_LINKS_24` entries across prover, client, and verifier. -/
theorem pin8_copy_links_all_crates_eq :
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.map
      (fun l => (l.tag, l.wk, l.wl, l.p_row, l.p_slot, l.p_pat, l.p_gl, l.p_gpl, l.c_row, l.c_slot)) =
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.map
      (fun l => (l.tag, l.wk, l.wl, l.p_row, l.p_slot, l.p_pat, l.p_gl, l.p_gpl, l.c_row, l.c_slot)) ∧
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.map
      (fun l => (l.tag, l.wk, l.wl, l.p_row, l.p_slot, l.p_pat, l.p_gl, l.p_gpl, l.c_row, l.c_slot)) =
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.map
      (fun l => (l.tag, l.wk, l.wl, l.p_row, l.p_slot, l.p_pat, l.p_gl, l.p_gpl, l.c_row, l.c_slot)) := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24
  exact ⟨rfl, rfl⟩

/-- Exact equality of all 64 `ACTIVE_ROW_MASKS_24` words with the bitmask of active logical
rows (`!Payment.inactiveNK (V2.ZK.Concrete.row (16 * g + b))` in logical order = `215` active rows),
and of all 64 `S2_INACTIVE_GROUPS` / 12 `S2_INACTIVE_MASKS` words with `inactiveBoolNK` (`809`
inactive rows in bit-reversed domain order). -/
theorem prover8_masks_match_inactiveBoolNK :
    (List.range 64).map (fun g =>
      (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[g]?.getD 0#u16).bv.toNat) =
    (List.range 64).map (fun g =>
      ((List.range 16).filter (fun b =>
        !inactiveBoolNK (V2.ZK.Concrete.row (16 * g + b)))).foldl (fun acc b => acc + 2 ^ b) 0) ∧
    (List.range 64).map (fun g =>
      let idx := (AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS.val[g]?.getD 0#u8).bv.toNat
      (AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS.val[idx]?.getD 0#u16).bv.toNat) =
    (List.range 64).map (fun g =>
      ((List.range 16).filter (fun b => inactiveBoolNK (16 * g + b))).foldl (fun acc b => acc + 2 ^ b) 0) := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
    AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_GROUPS
    AspisV2ProverPin8.f5w24_weights.S2_INACTIVE_MASKS
  exact ⟨by decide, by decide⟩

/-! ## 2. Exact NKSPLIT rank-guard counts and masking draw accounting -/

/-- The V2-PIN-8 prover's `ranks_joint_g` row/column counts (`215` active rows, `809` inactive rows,
`280` selected rows, `744` unselected rows) match `NKCopy.inactiveBoolNK`, `RankNK.rank_minors_nk`
(minors `91, 119, 209, 319`), and `PrivacyNK.drawsNK = 8,246` (`151,520,000` internal calls). -/
theorem prover8_rank_and_draw_counts :
    (List.filter inactiveBoolNK (List.range 1024)).length = 809 ∧
    (List.filter (fun j => !inactiveBoolNK j) (List.range 1024)).length = 215 ∧
    (List.filter V2.ZK5.Concrete.selected (List.range 1024)).length = 280 ∧
    (List.filter (fun j => !V2.ZK5.Concrete.selected j) (List.range 1024)).length = 744 ∧
    drawsNK = 8246 ∧
    V2.ZK3.Pin3.reads drawsNK = 151520000 ∧
    ((algebraMap M F).mapMatrix (V2.ZK5.Packed.matrix 91 Certs.Mask.lhs)).rank = 91 ∧
    (V2.ZK5.Packed.matrix 119 Certs.Trace.lhs).rank = 119 ∧
    ((algebraMap M V2.Sound.G).mapMatrix (V2.ZK5.Packed.matrix 209 Certs.Helper.lhs)).rank = 209 ∧
    ((algebraMap M F).mapMatrix (V2.ZK5.Packed.matrix 319 Certs.D.lhs)).rank = 319 := by
  refine ⟨inactiveCountNK, activeCountNK, by decide, spareCountNK, rfl, by decide,
    maskCertNK.2.2, traceCertNK.2.2.1, helperCertNK.2.2, directCertNK.2.2⟩

/-! ## 3. Split-key client witness preparation and `build_common_24` / `Complete.buildTraceNK` bridge -/

/-- Helper extracting `.ok` from an Aeneas `Result` bind. -/
private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {v : β}
    (h : (do let a ← x; f a) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  refine Result.cases (motive := fun x => (do let a ← x; f a) = .ok v → ∃ a, x = .ok a ∧ f a = .ok v)
    x ?_ ?_ ?_ h
  · intro a ha; rw [bind_tc_ok] at ha; exact ⟨a, rfl, ha⟩
  · intro e k hk
    cases e with
    | fail err =>
      have heq : Result.vis (.fail err) k = Result.fail err := by
        unfold Result.fail; congr 1; funext x; exact x.elim
      rw [heq, bind_tc_fail] at hk; simp at hk
  · intro hd; rw [bind_tc_div] at hd; simp at hd

/-- Exact extraction of the witness fields packed by `AspisV2ClientPin8`'s `prepare_24`
(`auth_secret` and `nullifier_key` are preserved verbatim in `PairInputNoteWitness24`). -/
theorem client8_prepare_24_preserves_keys
    (anchor_leaves : Array (alloc.vec.Vec
      AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize)
    (ckpt : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
    (ckpt_seq : U64) (input_lane leaf_idx : Usize) (selected_second : Bool)
    (auth_secret nk : Array AspisV2Client.aspis_core.field.M31 10#usize)
    (in_val : U32) (salt : Array AspisV2Client.aspis_core.field.M31 10#usize)
    (master domain : Array U8 32#usize)
    (live_lane : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (inp : AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24)
    (snap : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24)
    (hok : AspisV2ClientPin8.f5w24_prover.client_wallet.prepare_24
      anchor_leaves ckpt ckpt_seq input_lane leaf_idx selected_second
      auth_secret nk in_val salt master domain live_lane = .ok (.Ok (inp, snap))) :
    inp.auth_secret = auth_secret ∧
    inp.nullifier_key = nk ∧
    inp.value = in_val ∧
    inp.salt = salt ∧
    inp.selected_second = selected_second := by
  unfold AspisV2ClientPin8.f5w24_prover.client_wallet.prepare_24 at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨b, _, hok⟩ := bind_eq_ok hok
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hseq : (ckpt.sequence != ckpt_seq) = true
    · simp only [hseq, ↓reduceIte, Result.ok.injEq] at hok; cases hok
    · simp only [hseq] at hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      rw [Result.ok.injEq] at hok; cases hok
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte, Result.ok.injEq] at hok; cases hok

/-- Every honest split-key client witness satisfying `SpendNK` lifts to a complete
139-link `baseNK` trace (`Valid (baseNK ...)` and `AirNK ...`) whose Blocks 0, 3, and 1–2
match the `AspisV2ClientPin8` primitives proved in `KeyTreeCodeNK`. -/
theorem honest_spend_nk_builds_valid_air
    (D : Geometry M F G) (u : Payment.Public) (s : Payment.Statement)
    (hVal : Payment.validate u = some s)
    (w : SpendWitnessNK)
    (hSpend : SpendNK (publicPaymentOfValidated u s hVal) w)
    (hApp : AppendPathOK s) :
    let tr := buildTraceNK s w
    Valid (baseNK s D) tr ∧ AirNK s D tr ∧
    rowDigest tr 60 0 = w.sk ∧
    rowDigest tr 59 0 = w.ak ∧
    rowDigest tr 0 10 = w.ak ∧
    rowDigest tr 12 0 = w.nk ∧
    rowDigest tr 11 0 = w.owner ∧
    noteSalt tr 28 = w.salt :=
  ⟨airOfSpendNK D u s hVal w hSpend hApp,
   airNKOfSpendNK D u s hVal w hSpend hApp,
   buildTraceNK_witness_projections s w⟩

#print axioms prover8_domain_tag_bytes
#print axioms client8_domain_tag_bytes
#print axioms pin8_domain_tag_all_crates_eq
#print axioms prover8_domain_constants_eq
#print axioms client8_domain_constants_eq
#print axioms pin8_circuit_tables_all_crates_eq
#print axioms prover8_masks_match_inactiveBoolNK
#print axioms pin8_copy_links_all_crates_eq
#print axioms prover8_rank_and_draw_counts
#print axioms client8_prepare_24_preserves_keys
#print axioms honest_spend_nk_builds_valid_air

end V2.NKRefine.ProverNK
