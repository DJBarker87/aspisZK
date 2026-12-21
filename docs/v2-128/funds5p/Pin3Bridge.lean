import funds5p.PrepVault
import model.Bridge.Batch
import model.Bridge.Spend

/-!
# Funds Pass 6 — PIN-3 Wire Grammar (`ASPIS5FG`, 73-Byte Header), 139-Link Extraction & Tied Return-Data Bridge

Repairs `REFEREE-FUNDS5P.md` Conditions 1 and 2 on frozen V2-PIN-3:

1. **`poseidon24Ops_eq_modelPoseidon24Ops`**: proves exact equality of Pool-matched Plonky3
   width-24 Poseidon2 (`V2.Funds3.Poseidon24Match.poseidon24Ops`, matched to frozen
   `AspisV2Pool` `d9243c1d`) and pure model `V2Model.modelPoseidon24Ops`.

2. **Frozen PIN-3 wire grammar (`pin3_wire_constants`, `pin3_accepts_rejects_pin2_magic`)**:
   compiled against the PIN-3 wire-specialized modules staged via `model4/profile4.py`
   (`P5.Grammar`, `P9.Wire`, `Cost2.Decode`, `Cost3.ByteReplay`, `Cost3.ByteExtractor`,
   `fwd8.TraceFromClean`, `Transfer`, `Transfer3`, `model.Bridge.{Ordered,Book,Batch}`),
   proves that `V2.Sound.RO.Exchange.header` has the 73-byte PIN-3 domain tag
   (`v2-f5h-a2t-gaff-b21-q21-fg`, initial input 2,142 bytes), `V2.Cost3.magicPrefix` has
   `ASPIS5FG`, the metered byte-extractor costs remain `906,120` and `99,014,419,355`, and
   `V2.Campaign.Pin3.accepts` rejects any proof bearing the superseded PIN-2 `ASPIS5BG` magic.

3. **Tied `RecordedPin3Asq2CpiRecord24` (`recordedPin3_return_data_sound`,
   `recordedPin3_rejects_mismatched_pool_ret`)**: binds `hPoolRet` (`verify_return_data_w24` on
   frozen `d9243c1d`) directly to `pub` (`pub = poolPayment poolReq.payment (payment_of_return hPoolRet)`),
   to `offer.pay` (`poolPayment ... = publicPaymentOfValidated offer.pay ...`), to the exact
   316-byte serialized payment (`PaymentPublic24.encode poolReq.payment` matching
   `Exchange.Strict.Run.payment offer.pay offer.env`), and to `checkpoint_sequence`, `appendIndex`,
   `nextIdx`, and `nextRoot`. Proves that unrelated `verify_return_data_w24` executions cannot
   be substituted into `RecordedPin3Asq2CpiRecord24`, and consumes `hPoolRet` directly in
   `o5_pin3_multi_statement_proved` and `pin3_conditional_funds_Q96`.

4. **`pin3_conditional_funds_Q96`**: proves the full `Q = 2^96` funds conservation & solvency
   bound `< (661 / 1000) * 2^(-37)` on `PrepFreeImageRun` together with full PIN-3 Faerie Gold
   `ProfileSpendRelation` extraction and Pool return-data binding verification, with zero stale
   `d43f8547` verifier axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

namespace V2.Funds5P.Pin3Bridge

open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost2.Security V2.Cost3.Security
open V2.ZK.P15
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AirToSpend24 V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24
open V2.Funds4.Cost3Soundness24
open V2.Funds5P

/-! ## 1. Exact Equivalence of `poseidon24Ops` and `V2Model.modelPoseidon24Ops` -/

private theorem extLinear24_eq_externalM (z : State24) (s : StateM)
    (h : ∀ i : Fin 24, z i = s i.val) :
    ∀ i : Fin 24, extLinear24 z i = externalM s i.val := by
  have hm : ∀ k : Fin 24,
      (let j := 4 * (k.val / 4)
       let a : M := z ⟨j, by omega⟩
       let b : M := z ⟨j + 1, by omega⟩
       let c : M := z ⟨j + 2, by omega⟩
       let d : M := z ⟨j + 3, by omega⟩
       match k.val % 4 with
       | 0 => 2 * a + 3 * b + c + d
       | 1 => a + 2 * b + 3 * c + d
       | 2 => a + b + 2 * c + 3 * d
       | _ => 3 * a + b + c + 2 * d) =
      (let j := 4 * (k.val / 4)
       let a : M := s j
       let b : M := s (j + 1)
       let c : M := s (j + 2)
       let d : M := s (j + 3)
       match k.val % 4 with
       | 0 => 2 * a + 3 * b + c + d
       | 1 => a + 2 * b + 3 * c + d
       | 2 => a + b + 2 * c + 3 * d
       | _ => 3 * a + b + c + 2 * d) := by
    intro k
    dsimp only
    rw [h ⟨4 * (k.val / 4), by omega⟩, h ⟨4 * (k.val / 4) + 1, by omega⟩,
      h ⟨4 * (k.val / 4) + 2, by omega⟩, h ⟨4 * (k.val / 4) + 3, by omega⟩]
  intro i
  unfold extLinear24 externalM
  dsimp only
  refine congrArg₂ (· + ·) (hm i) ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  exact hm ⟨4 * g.val + i.val % 4, by omega⟩

private theorem fullRound24_eq_fullM (r : Nat) (z : State24) (s : StateM)
    (h : ∀ i : Fin 24, z i = s i.val) :
    ∀ i : Fin 24, fullRound24 (extRc24 r) z i = fullM r s i.val := by
  intro i
  unfold fullRound24 fullM extRc24
  exact extLinear24_eq_externalM _ _ (fun j => by rw [h j]; rfl) i

private theorem internalRound24_eq_partialRoundM (r : Nat) (z : State24) (s : StateM)
    (h : ∀ i : Fin 24, z i = s i.val) :
    ∀ i : Fin 24, internalRound24 (intRc24 r) z i = partialRoundM r s (s 0) i.val := by
  intro i
  unfold internalRound24 intLinear24 intRc24 partialRoundM
  dsimp only
  have hy : ∀ j : Fin 24,
      (if j.val = 0 then (z j + ((Payment.partialConstants[r]?.getD 0 : Nat) : M24)) ^ 5 else z j) =
      (if j.val = 0 then (s 0 + ((Payment.partialConstants[r]?.getD 0 : Nat) : M)) ^ 5 else s j.val) := by
    intro j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by decide⟩ := Fin.ext hj
      subst hj0
      simp only [↓reduceIte]
      have h0 : z ⟨0, by decide⟩ = s 0 := h ⟨0, by decide⟩
      rw [h0]; rfl
    · simp only [hj, ↓reduceIte]
      exact h j
  have hsum :
      (∑ j : Fin 24, if j.val = 0 then (z j + ((Payment.partialConstants[r]?.getD 0 : Nat) : M24)) ^ 5 else z j) =
      (∑ j : Fin 24, if j.val = 0 then (s 0 + ((Payment.partialConstants[r]?.getD 0 : Nat) : M)) ^ 5 else s j.val) :=
    Finset.sum_congr rfl fun j _ => hy j
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, hsum]
    have h0 := hy ⟨0, by decide⟩
    simp only [↓reduceIte] at h0
    rw [h0]; rfl
  · simp only [hi, ↓reduceIte, hsum]
    rw [h i]; rfl

private theorem applyInternal4_eq_quadNext (r0 : Nat) (z : State24) (s : StateM)
    (h : ∀ i : Fin 24, z i = s i.val) :
    ∀ i : Fin 24, applyInternalRounds24 r0 4 z i = quadNext r0 s i.val := by
  unfold applyInternalRounds24 quadNext
  have h1 := internalRound24_eq_partialRoundM r0 z s h
  have h2 := internalRound24_eq_partialRoundM (r0 + 1) _ _ h1
  have h3 := internalRound24_eq_partialRoundM (r0 + 2) _ _ h2
  exact internalRound24_eq_partialRoundM (r0 + 3) _ _ h3

private theorem applyInternal2_eq_pairNext (r0 : Nat) (z : State24) (s : StateM)
    (h : ∀ i : Fin 24, z i = s i.val) :
    ∀ i : Fin 24, applyInternalRounds24 r0 2 z i = pairNext r0 s i.val := by
  unfold applyInternalRounds24 pairNext
  have h1 := internalRound24_eq_partialRoundM r0 z s h
  exact internalRound24_eq_partialRoundM (r0 + 1) _ _ h1

private theorem applyInternalRounds24_add (start m n : Nat) (z : State24) :
    applyInternalRounds24 start (m + n) z =
      applyInternalRounds24 (start + m) n (applyInternalRounds24 start m z) := by
  induction m generalizing start z with
  | zero => simp [applyInternalRounds24]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [applyInternalRounds24]
    rw [ih (start + 1) (internalRound24 (intRc24 start) z)]
    congr 1; omega

/-- Core 30-round Plonky3 width-24 Poseidon2 equivalence between `permute24` (proved equal to
frozen `AspisV2Pool` `d9243c1d`) and `V2.ZK.P15.blockState _ _ 11` (used in `modelPoseidon24Ops`
and the 139-link PIN-3 AIR). -/
theorem permute24_eq_blockState11 (init abs : StateM) (z : State24)
    (hz : ∀ i : Fin 24, z i = if i.val < 14 then init i.val + abs i.val else init i.val) :
    ∀ i : Fin 24, permute24 z i = blockState init abs 11 i.val := by
  unfold permute24
  let s0 := extLinear24 z
  let s2 := applyFullRounds24 0 4 s0
  let s3 := applyInternalRounds24 0 4 s2
  let s4 := applyInternalRounds24 4 4 s3
  let s5 := applyInternalRounds24 8 4 s4
  let s6 := applyInternalRounds24 12 4 s5
  let s7 := applyInternalRounds24 16 2 s6
  let s8 := applyInternalRounds24 18 2 s7
  let s9 := applyInternalRounds24 20 2 s8
  have h0 : ∀ i : Fin 24, s0 i =
      externalM (fun k => if k < 14 then init k + abs k else init k) i.val :=
    extLinear24_eq_externalM z _ hz
  have hf0 := fullRound24_eq_fullM 0 s0 _ h0
  have hf1 : ∀ i : Fin 24,
      fullRound24 (extRc24 1) (fullRound24 (extRc24 0) s0) i = blockState init abs 1 i.val := by
    intro i; rw [blockState]; exact fullRound24_eq_fullM 1 _ _ hf0 i
  have hf2 := fullRound24_eq_fullM 2 _ _ hf1
  have hf3 : ∀ i : Fin 24, s2 i = blockState init abs 2 i.val := by
    intro i; rw [blockState]; exact fullRound24_eq_fullM 3 _ _ hf2 i
  have hi3 : ∀ i : Fin 24, s3 i = blockState init abs 3 i.val := by
    intro i; rw [blockState]; exact applyInternal4_eq_quadNext 0 s2 _ hf3 i
  have hi4 : ∀ i : Fin 24, s4 i = blockState init abs 4 i.val := by
    intro i; rw [blockState]; exact applyInternal4_eq_quadNext 4 s3 _ hi3 i
  have hi5 : ∀ i : Fin 24, s5 i = blockState init abs 5 i.val := by
    intro i; rw [blockState]; exact applyInternal4_eq_quadNext 8 s4 _ hi4 i
  have hi6 : ∀ i : Fin 24, s6 i = blockState init abs 6 i.val := by
    intro i; rw [blockState]; exact applyInternal4_eq_quadNext 12 s5 _ hi5 i
  have hi7 : ∀ i : Fin 24, s7 i = blockState init abs 7 i.val := by
    intro i; rw [blockState]; exact applyInternal2_eq_pairNext 16 s6 _ hi6 i
  have hi8 : ∀ i : Fin 24, s8 i = blockState init abs 8 i.val := by
    intro i; rw [blockState]; exact applyInternal2_eq_pairNext 18 s7 _ hi7 i
  have hi9 : ∀ i : Fin 24, s9 i = blockState init abs 9 i.val := by
    intro i; rw [blockState]; exact applyInternal2_eq_pairNext 20 s8 _ hi8 i
  have hInt22 : ∀ i : Fin 24, applyInternalRounds24 0 22 s2 i = blockState init abs 9 i.val := by
    intro i
    have hsplit : applyInternalRounds24 0 22 s2 = s9 := by
      rw [show (22 : Nat) = 4 + 18 by rfl, applyInternalRounds24_add]
      rw [show (18 : Nat) = 4 + 14 by rfl, applyInternalRounds24_add]
      rw [show (14 : Nat) = 4 + 10 by rfl, applyInternalRounds24_add]
      rw [show (10 : Nat) = 4 + 6 by rfl, applyInternalRounds24_add]
      rw [show (6 : Nat) = 2 + 4 by rfl, applyInternalRounds24_add]
      rw [show (4 : Nat) = 2 + 2 by rfl, applyInternalRounds24_add]
    rw [hsplit]
    exact hi9 i
  have hf4 := fullRound24_eq_fullM 4 _ _ hInt22
  have hf5 : ∀ i : Fin 24,
      fullRound24 (extRc24 5) (fullRound24 (extRc24 4) (applyInternalRounds24 0 22 s2)) i =
        blockState init abs 10 i.val := by
    intro i; rw [blockState]; exact fullRound24_eq_fullM 5 _ _ hf4 i
  have hf6 := fullRound24_eq_fullM 6 _ _ hf5
  intro i
  rw [blockState]
  exact fullRound24_eq_fullM 7 _ _ hf6 i

/-- **Exact HashOps24 equality**: Pool-matched `poseidon24Ops` (`V2.Funds3.Poseidon24Match`) equals
pure model-level `V2Model.modelPoseidon24Ops` across all four operations (`ownerKey`,
`nullifierHash`, `noteCommitment`, `nodeCompress`). -/
theorem poseidon24Ops_eq_modelPoseidon24Ops :
    poseidon24Ops = V2Model.modelPoseidon24Ops := by
  cases h1 : poseidon24Ops with
  | mk ok1 nf1 nc1 nd1 =>
    cases h2 : V2Model.modelPoseidon24Ops with
    | mk ok2 nf2 nc2 nd2 =>
      congr 1
      · -- ownerKey
        have hok1 : ok1 = poseidon24Ops.ownerKey := by rw [h1]
        have hok2 : ok2 = V2Model.modelPoseidon24Ops.ownerKey := by rw [h2]
        rw [hok1, hok2]
        funext sk i
        unfold poseidon24Ops V2Model.modelPoseidon24Ops V2.Redirect2.owner digestOfState24
        dsimp only
        refine permute24_eq_blockState11 _ _ _ (fun j => ?_) ⟨i.val, by omega⟩
        by_cases hj10 : j.val < 10
        · simp only [hj10, show j.val < 14 by omega, show j.val ≠ 14 by omega,
            show j.val ≠ 15 by omega, ↓reduceDIte, ↓reduceIte]
          exact (zero_add _).symm
        · by_cases hj14 : j.val < 14
          · simp only [hj10, hj14, show j.val ≠ 14 by omega, show j.val ≠ 15 by omega,
              ↓reduceDIte, ↓reduceIte]
            exact (add_zero _).symm
          · simp only [hj10, hj14, ↓reduceDIte, ↓reduceIte]
            split_ifs <;> rfl
      · -- nullifierHash
        have hnf1 : nf1 = poseidon24Ops.nullifierHash := by rw [h1]
        have hnf2 : nf2 = V2Model.modelPoseidon24Ops.nullifierHash := by rw [h2]
        rw [hnf1, hnf2]
        funext sk salt i
        unfold poseidon24Ops V2Model.modelPoseidon24Ops V2.Redirect.nf digestOfState24
        dsimp only
        have hMid : ∀ j : Fin 24,
            permute24 (fun k : Fin 24 =>
              if h : k.val < 10 then sk ⟨k.val, h⟩
              else if h2 : k.val < 14 then salt ⟨k.val - 10, by omega⟩
              else if k.val = 14 then (0x41530002 : M24)
              else if k.val = 15 then (20 : M24)
              else 0) j =
            blockState V2.Redirect.initial25 (V2.Redirect.first (V2Model.joinInput sk salt)) 11 j.val := by
          refine permute24_eq_blockState11 _ _ _ (fun k => ?_)
          unfold V2.Redirect.initial25 V2.Redirect.first V2Model.joinInput
          by_cases hk10 : k.val < 10
          · simp only [hk10, show k.val < 14 by omega, show k.val ≠ 14 by omega,
              show k.val ≠ 15 by omega, ↓reduceDIte, ↓reduceIte]
            exact (zero_add _).symm
          · by_cases hk14 : k.val < 14
            · simp only [hk10, hk14, show k.val ≠ 14 by omega, show k.val ≠ 15 by omega,
                ↓reduceDIte, ↓reduceIte]
              exact (zero_add _).symm
            · simp only [hk10, hk14, ↓reduceDIte, ↓reduceIte]
              split_ifs <;> rfl
        refine permute24_eq_blockState11 _ _ _ (fun k => ?_) ⟨i.val, by omega⟩
        unfold V2.Redirect.second
        by_cases hk6 : k.val < 6
        · simp only [hk6, show k.val < 14 by omega, ↓reduceDIte, ↓reduceIte, hMid k, V2Model.joinInput,
            show ¬ (14 + k.val < 10) by omega, show 14 + k.val - 10 = k.val + 4 by omega]; rfl
        · by_cases hk14 : k.val < 14
          · simp only [hk6, hk14, ↓reduceDIte, ↓reduceIte, hMid k]
            exact (add_zero _).symm
          · simp only [hk6, hk14, ↓reduceDIte, ↓reduceIte, hMid k]; rfl
      · -- noteCommitment
        have hnc1 : nc1 = poseidon24Ops.noteCommitment := by rw [h1]
        have hnc2 : nc2 = V2Model.modelPoseidon24Ops.noteCommitment := by rw [h2]
        rw [hnc1, hnc2]
        funext owner value assetId salt i
        unfold poseidon24Ops V2Model.modelPoseidon24Ops digestOfState24
        dsimp only
        have hMid : ∀ j : Fin 24,
            permute24 (fun k : Fin 24 =>
              if h : k.val < 10 then owner ⟨k.val, h⟩
              else if h2 : k.val < 14 then salt ⟨k.val - 10, by omega⟩
              else if k.val = 14 then (0x41530003 : M24)
              else if k.val = 15 then (22 : M24)
              else 0) j =
            blockState
              (fun k => if k = 14 then (0x41530003 : M) else if k = 15 then (22 : M) else 0)
              (fun k => if hk : k < 10 then owner ⟨k, hk⟩
                else if hk2 : k < 14 then salt ⟨k - 10, by omega⟩ else 0) 11 j.val := by
          refine permute24_eq_blockState11 _ _ _ (fun k => ?_)
          by_cases hk10 : k.val < 10
          · simp only [hk10, show k.val < 14 by omega, show k.val ≠ 14 by omega,
              show k.val ≠ 15 by omega, ↓reduceDIte, ↓reduceIte]
            exact (zero_add _).symm
          · by_cases hk14 : k.val < 14
            · simp only [hk10, hk14, show k.val ≠ 14 by omega, show k.val ≠ 15 by omega,
                ↓reduceDIte, ↓reduceIte]
              exact (zero_add _).symm
            · simp only [hk10, hk14, ↓reduceDIte, ↓reduceIte]
              split_ifs <;> rfl
        refine permute24_eq_blockState11 _ _ _ (fun k => ?_) ⟨i.val, by omega⟩
        by_cases hk6 : k.val < 6
        · simp only [hk6, show k.val < 14 by omega, ↓reduceDIte, ↓reduceIte, hMid k]; rfl
        · by_cases hk6eq : k.val = 6
          · simp only [hk6, show k.val < 14 by omega, ↓reduceDIte, ↓reduceIte, hMid k]
            simp only [hk6eq, ↓reduceIte]; rfl
          · by_cases hk7eq : k.val = 7
            · simp only [hk6, hk6eq, show k.val < 14 by omega, ↓reduceDIte, ↓reduceIte, hMid k]
              simp only [hk7eq, ↓reduceIte]; rfl
            · by_cases hk14 : k.val < 14
              · simp only [hk6, hk6eq, hk7eq, hk14, ↓reduceDIte, ↓reduceIte, hMid k]
                exact (add_zero _).symm
              · simp only [hk6, hk6eq, hk7eq, hk14, ↓reduceDIte, ↓reduceIte, hMid k]; rfl
      · -- nodeCompress
        have hnd1 : nd1 = poseidon24Ops.nodeCompress := by rw [h1]
        have hnd2 : nd2 = V2Model.modelPoseidon24Ops.nodeCompress := by rw [h2]
        rw [hnd1, hnd2]
        funext left right i
        unfold poseidon24Ops V2Model.modelPoseidon24Ops digestOfState24
        dsimp only
        refine permute24_eq_blockState11 _ _ _ (fun k => ?_) ⟨i.val, by omega⟩
        by_cases hk10 : k.val < 10
        · simp only [hk10, show k.val < 14 by omega, ↓reduceDIte, ↓reduceIte]
          exact (add_zero _).symm
        · by_cases hk14 : k.val < 14
          · simp only [hk10, hk14, show k.val < 20 by omega, ↓reduceDIte, ↓reduceIte]
            exact (add_zero _).symm
          · by_cases hk20 : k.val < 20
            · simp only [hk10, hk14, hk20, ↓reduceDIte, ↓reduceIte]
            · by_cases hk23 : k.val = 23
              · simp [hk23]; rfl
              · simp [hk10, hk14, hk20, hk23]; rfl

/-! ## 1b. Frozen V2-PIN-3 Wire Grammar Verification (`ASPIS5FG`, 73-Byte Header, 2,142-Byte Input) -/

/-- Direct kernel check that the active wire grammar compiled into `V2.Campaign.Pin3.accepts`
and `V2.Cost3` is frozen V2-PIN-3 (`ASPIS5FG`, `v2-f5h-a2t-gaff-b21-q21-fg`, 73-byte header,
2,142-byte initial hash input, unchanged metered transcript/acceptance costs). -/
theorem pin3_wire_constants :
    V2.Sound.RO.Exchange.header =
      "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg".toUTF8.data.toList ++
        [0, 245, 7, 0, 0] ∧
    V2.Sound.RO.Exchange.header.length = 73 ∧
    V2.Sound.RO.Exchange.header.length + 2037 + 32 = 2142 ∧
    V2.Cost3.magicPrefix = "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    V2.Cost3.replayByteTranscriptCost.total = 906120 ∧
    V2.Cost3.perAcceptanceCostByte.total = 99014419355 := by
  refine ⟨rfl, by decide, by decide, by decide,
    V2.Cost3.replayByteTranscriptCost_exact.2.2, V2.Cost3.perAcceptanceCostByte_exact.2.2⟩

/-- `V2.Campaign.Pin3.accepts` rejects any offer whose proof bears the superseded PIN-2
`ASPIS5BG` magic prefix. -/
theorem pin3_accepts_rejects_pin2_magic {Q : Nat} {z : Exchange.Trace} {offer : V2.Campaign.Offer}
    (hOld : offer.proof.take 16 = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) :
    ¬ V2.Campaign.Pin3.accepts Q z offer := by
  rintro ⟨⟨_, l, rec, ok, leaves, hParsed, _, _, _, _, _⟩, _, _⟩
  have hNoFmt : ¬ ((Exchange.Strict.Run.publicBytes offer.pay offer.env).length = 2037 ∧
      Exchange.Strict.Sequential.format offer.proof) := by
    intro hOk
    exact (by decide : "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ≠
      "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) (hOld.symm.trans hOk.2.2.1)
  have hNone : Exchange.Strict.Sequential.parseProof z (Exchange.Strict.Run.script rec)
      offer.proof offer.claims offer.counters
      (Exchange.Strict.Run.publicBytes offer.pay offer.env) = none := by
    simp only [Exchange.Strict.Sequential.parseProof, _root_.guard, hNoFmt, ↓reduceIte]
    rfl
  exact hParsed hNone

/-! ## 2. Frozen PIN-3 Recorded Verifier CPI Record (Tied `hPoolRet`) & 139-Link Multi-Statement Extraction -/

/-- **Frozen PIN-3 `ASQ2` Verifier CPI Record (`RecordedPin3Asq2CpiRecord24`)**:
pairs the frozen PIN-3 Pool return-data verification (`AspisV2Pool` `d9243c1d`) with the
139-link PIN-3 verifier acceptance predicate (`V2.Campaign.Pin3.accepts` on the PIN-3
`ASPIS5FG` 73-byte wire grammar).

Every return-data quantity checked by `verify_return_data_w24` is explicitly tied to `offer`
and `pub`:
- `hPoolPub` derives `pub` directly from `hPoolRet` via `V2.Funds5.payment_of_return hPoolRet`;
- `hOfferPayEq` equates that Pool payment with `V2Model.Bridge.publicPaymentOfValidated offer.pay ...`;
- `hPayBytesEq` equates the 316-byte `PaymentPublic24.encode poolReq.payment` fed into
  `binding_24` with `Exchange.Strict.Run.payment offer.pay offer.env`;
- `hSeqEq`, `hAppendIdxEq`, `hNextIdxEq`, and `hNextRootEq` tie the Pool request's anchor
  sequence, live lane leaf index, and verified return-data afterstate (`nextIdx`, `nextRoot`)
  to `offer.env.anchorSequence`, `offer.pay.appendIndex`, `offer.pay.next`, and `offer.pay.nextRoot`. -/
structure RecordedPin3Asq2CpiRecord24
    (Q : Nat) (z : Exchange.Trace) (offer : V2.Campaign.Offer) (pub : PublicPayment24) where
  /-- Frozen PIN-3 Pool return-data verification inputs & outputs (`AspisV2Pool.pair_forest_w24` `d9243c1d`). -/
  poolReq : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24
  masterKey : solana_pubkey.Pubkey
  lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24
  retBytes : Slice U8
  encLane : Array U8 928#usize
  nextRoot : Array AspisV2Pool.aspis_core.field.M31 10#usize
  nextIdx : U64
  hPoolRet : AspisV2Pool.pair_forest_w24.verify_return_data_w24
    poolReq masterKey lane retBytes = .ok (.Ok (encLane, nextRoot, nextIdx))
  /-- 139-link PIN-3 verifier acceptance (PIN-3 `ASPIS5FG` wire format, Faerie Gold links 133–138, sentinels). -/
  hPin3Accepts : V2.Campaign.Pin3.accepts Q z offer
  /-- Public payment validated by `offer` and derived directly from `hPoolRet`. -/
  hPayVal : Payment.validate offer.pay = some offer.pay.toStatement
  hPoolPub : pub = V2.Funds5.poolPayment poolReq.payment (V2.Funds5.payment_of_return hPoolRet)
  hOfferPayEq :
    V2.Funds5.poolPayment poolReq.payment (V2.Funds5.payment_of_return hPoolRet) =
      V2Model.Bridge.publicPaymentOfValidated offer.pay offer.pay.toStatement hPayVal
  /-- Exact byte-level and afterstate binding between `hPoolRet` and `offer`. -/
  hPayBytesEq : ∀ payBytes : Array U8 316#usize,
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode poolReq.payment =
      .ok (.Ok payBytes) →
    payBytes.val.map (fun b => b.val.toUInt8) = Exchange.Strict.Run.payment offer.pay offer.env
  hSeqEq : poolReq.checkpoint_sequence.val = offer.env.anchorSequence.val
  hAppendIdxEq : lane.tree.next_leaf_index.val = offer.pay.appendIndex
  hNextIdxEq : nextIdx.val = offer.pay.next
  hNextRootEq : digest24OfArray nextRoot = offer.pay.nextRoot

/-- Unfold frozen PIN-3 Pool return-data binding check directly from `RecordedPin3Asq2CpiRecord24`,
confirming that the verified `retBytes` decode to an afterstate and `binding_24` matching
`Exchange.Strict.Run.payment offer.pay offer.env`, `offer.pay.nextRoot`, `offer.pay.next`, and `pub`. -/
theorem recordedPin3_return_data_sound
    {Q : Nat} {z : Exchange.Trace} {offer : V2.Campaign.Offer} {pub : PublicPayment24}
    (rec : RecordedPin3Asq2CpiRecord24 Q z offer pub) :
    ∃ (res : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
      (payBytes : Array U8 316#usize) (dom : Array U8 32#usize)
      (expectedBinding : Array U8 32#usize),
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode rec.retBytes =
        .ok (.Ok res) ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode rec.poolReq.payment =
        .ok (.Ok payBytes) ∧
      payBytes.val.map (fun b => b.val.toUInt8) = Exchange.Strict.Run.payment offer.pay offer.env ∧
      AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain rec.poolReq.payment =
        .ok dom ∧
      AspisV2Pool.pair_forest_w24.binding_24 rec.poolReq.verifier_profile rec.poolReq.verifier_release
        rec.poolReq.pool dom rec.poolReq.output_lane rec.poolReq.checkpoint_sequence rec.lane.tree.next_leaf_index
        (Array.to_slice payBytes) = .ok expectedBinding ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        res.binding_hash expectedBinding = .ok false ∧
      rec.nextRoot = res.afterstate.next_root ∧
      digest24OfArray res.afterstate.next_root = offer.pay.nextRoot ∧
      rec.nextIdx = res.afterstate.next_pair_index ∧
      res.afterstate.next_pair_index.val = offer.pay.next ∧
      pub = V2.Funds5.poolPayment rec.poolReq.payment (V2.Funds5.payment_of_return rec.hPoolRet) := by
  obtain ⟨res, payBytes, dom, expectedBinding, hDec, hEnc, hDom, hBind, hNe, hRoot, hIdx⟩ :=
    V2.Funds3.CpiBridgeO5.verify_return_data_w24_sound
      rec.poolReq rec.masterKey rec.lane rec.retBytes rec.encLane rec.nextRoot rec.nextIdx rec.hPoolRet
  refine ⟨res, payBytes, dom, expectedBinding, hDec, hEnc, rec.hPayBytesEq payBytes hEnc, hDom,
    hBind, hNe, hRoot, by rw [← hRoot]; exact rec.hNextRootEq,
    hIdx, by rw [← hIdx]; exact rec.hNextIdxEq, rec.hPoolPub⟩

/-- Negative check (refuting `probe_recordedPin3_swap_unrelated_pool_ret`): no
`RecordedPin3Asq2CpiRecord24` can carry an unrelated `verify_return_data_w24` execution whose
payment, afterstate root, or afterstate index disagrees with `pub` or `offer`. -/
theorem recordedPin3_rejects_mismatched_pool_ret
    {Q : Nat} {z : Exchange.Trace} {offer : V2.Campaign.Offer} {pub : PublicPayment24}
    (rec : RecordedPin3Asq2CpiRecord24 Q z offer pub) :
    ¬ (V2.Funds5.poolPayment rec.poolReq.payment (V2.Funds5.payment_of_return rec.hPoolRet) ≠ pub ∨
       digest24OfArray rec.nextRoot ≠ offer.pay.nextRoot ∨
       rec.nextIdx.val ≠ offer.pay.next ∨
       rec.poolReq.checkpoint_sequence.val ≠ offer.env.anchorSequence.val ∨
       rec.lane.tree.next_leaf_index.val ≠ offer.pay.appendIndex) := by
  rintro (h1 | h2 | h3 | h4 | h5)
  · exact h1 rec.hPoolPub.symm
  · exact h2 rec.hNextRootEq
  · exact h3 rec.hNextIdxEq
  · exact h4 rec.hSeqEq
  · exact h5 rec.hAppendIdxEq

/-- Number of terminal (`ASQ2`) events in a `LedgerEvent24` list (pure local definition so
`funds5p.Pin3Bridge` never imports unported PIN-2 `funds4.AdaptiveCpiBridge24` / `refine/`). -/
def pin3TerminalCount24 : List LedgerEvent24 → ℕ
  | [] => 0
  | .terminal _ _ :: rest => pin3TerminalCount24 rest + 1
  | _ :: rest => pin3TerminalCount24 rest

private theorem build_pin3_batch {Q : Nat} {z : Exchange.Trace} (evs : List LedgerEvent24)
    (hCpi : ∀ (i : Nat) (hi : i < evs.length) (laneId : Fin 8) (pub : PublicPayment24),
      evs[i]'hi = .terminal laneId pub →
      ∃ offer : V2.Campaign.Offer, Nonempty (RecordedPin3Asq2CpiRecord24 Q z offer pub)) :
    ∃ b : Fin (pin3TerminalCount24 evs) → V2.Campaign.Offer,
      ∀ k : Fin (pin3TerminalCount24 evs), V2.Campaign.Pin3.accepts Q z (b k) := by
  induction evs with
  | nil => exact ⟨Fin.elim0, fun k => Fin.elim0 k⟩
  | cons e rest ih =>
    have hTail : ∀ (i : Nat) (hi : i < rest.length) (laneId : Fin 8) (pub : PublicPayment24),
        rest[i]'hi = .terminal laneId pub →
        ∃ offer : V2.Campaign.Offer, Nonempty (RecordedPin3Asq2CpiRecord24 Q z offer pub) :=
      fun i hi l pub hev => hCpi (i + 1) (Nat.succ_lt_succ hi) l pub hev
    obtain ⟨bRest, hbRest⟩ := ih hTail
    cases e with
    | deposit _ _ _ _ _ | checkpoint _ =>
      exact ⟨bRest, hbRest⟩
    | terminal l pub =>
      obtain ⟨offer0, ⟨rec0⟩⟩ := hCpi 0 (Nat.zero_lt_succ _) l pub rfl
      refine ⟨Fin.cases offer0 bRest, fun k => ?_⟩
      refine Fin.cases ?_ ?_ k
      · exact rec0.hPin3Accepts
      · exact hbRest

/-- **139-Link PIN-3 Multi-Statement Extraction (`o5_pin3_multi_statement_proved`)**:
on any `V2.Campaign.Pin3.covered u Q z` trace (under the PIN-3 `ASPIS5FG` wire grammar, which
fails with probability `≤ Q * (RO.factor * readLimit) + J Q`), EVERY terminal event carrying a
`RecordedPin3Asq2CpiRecord24` yields:
1. an extracted witness satisfying the **full PIN-3 Faerie Gold
   `ProfileSpendRelation (pin3Profile poseidon24Ops v2FaerieSaltSpec)`** (transported directly
   through `recI.hPoolRet` via `recI.hOfferPayEq` and `recI.hPoolPub`),
2. the unfolded frozen PIN-3 Pool `verify_return_data_w24` binding and afterstate match tied to
   that exact offer and `pub`, and
3. total batch extractor cost `≤ 5912 * Q + 99014419355 * pin3TerminalCount24 evs`. -/
theorem o5_pin3_multi_statement_proved
    {Q : Nat} {u : Exchange.User} {z : Exchange.Trace}
    (hCov : V2.Campaign.Pin3.covered u Q z)
    (evs : List LedgerEvent24)
    (hCpi : ∀ (i : Nat) (hi : i < evs.length) (laneId : Fin 8) (pub : PublicPayment24),
      evs[i]'hi = .terminal laneId pub →
      ∃ offer : V2.Campaign.Offer, Nonempty (RecordedPin3Asq2CpiRecord24 Q z offer pub)) :
    (∀ (i : Nat) (hi : i < evs.length) (laneId : Fin 8) (pub : PublicPayment24),
      evs[i]'hi = .terminal laneId pub →
      ∃ w : SpendWitness24,
        V2Model.ProfileSpendRelation (V2Model.pin3Profile poseidon24Ops V2Model.v2FaerieSaltSpec) pub w ∧
        SpendRelation24 poseidon24Ops pub w ∧
        (∃ offer : V2.Campaign.Offer,
          ∃ rec : RecordedPin3Asq2CpiRecord24 Q z offer pub,
            ∃ (res : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24)
              (payBytes : Array U8 316#usize) (dom expectedBinding : Array U8 32#usize),
              AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalResult24.decode rec.retBytes =
                .ok (.Ok res) ∧
              payBytes.val.map (fun b => b.val.toUInt8) = Exchange.Strict.Run.payment offer.pay offer.env ∧
              AspisV2Pool.pair_forest_w24.binding_24 rec.poolReq.verifier_profile rec.poolReq.verifier_release
                rec.poolReq.pool dom rec.poolReq.output_lane rec.poolReq.checkpoint_sequence
                rec.lane.tree.next_leaf_index (Array.to_slice payBytes) = .ok expectedBinding ∧
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                res.binding_hash expectedBinding = .ok false ∧
              digest24OfArray res.afterstate.next_root = offer.pay.nextRoot ∧
              res.afterstate.next_pair_index.val = offer.pay.next)) ∧
    (∃ (b : Fin (pin3TerminalCount24 evs) → V2.Campaign.Offer),
      (V2.Campaign.runBatch z b).cost.total ≤ 5912 * Q + 99014419355 * pin3TerminalCount24 evs) := by
  obtain ⟨offers, hAccAll⟩ := build_pin3_batch evs hCpi
  have hRecovered := V2.Campaign.Pin3.recoverBatch hCov offers hAccAll
  refine ⟨?_, offers, hRecovered.2⟩
  intro i hi laneId pub hev
  let offerI := Classical.choose (hCpi i hi laneId pub hev)
  have hRecNonempty : Nonempty (RecordedPin3Asq2CpiRecord24 Q z offerI pub) :=
    Classical.choose_spec (hCpi i hi laneId pub hev)
  obtain ⟨recI⟩ := hRecNonempty
  have hSing : V2.Campaign.Pin3.recovered Q z (fun (_ : Fin 1) => offerI) :=
    V2.Campaign.Pin3.recoverBatch hCov _ (fun _ => recI.hPin3Accepts)
  obtain ⟨_, wAirI, _, hAirI, _⟩ := hSing.1 0
  obtain ⟨wI, hProfI, _⟩ :=
    V2Model.Bridge.spendOfAir v2Geometry _ _ wAirI recI.hPayVal hAirI
  have hPubViaPoolRet :
      V2Model.Bridge.publicPaymentOfValidated offerI.pay offerI.pay.toStatement recI.hPayVal = pub :=
    recI.hOfferPayEq.symm.trans recI.hPoolPub.symm
  rw [hPubViaPoolRet, ← poseidon24Ops_eq_modelPoseidon24Ops] at hProfI
  obtain ⟨res, payBytes, dom, expectedBinding, hDec, _, hPayB, _, hBind, hNe, _, hRootEq, _, hIdxEq, _⟩ :=
    recordedPin3_return_data_sound recI
  exact ⟨wI, hProfI, hProfI.1, offerI, recI, res, payBytes, dom, expectedBinding,
    hDec, hPayB, hBind, hNe, hRootEq, hIdxEq⟩

/-- **Deterministic Failure Inclusion**: missing any spend witness in `canonicalSpendExtractor24`
implies `¬ V2.Campaign.Pin3.covered u Q (Exchange.byteRun u Q [] y)`. -/
theorem o5_pin3_missing_imp_not_covered
    {Q : Nat} {u : Exchange.User} {y : Exchange.Words Q}
    {evs : List LedgerEvent24}
    (hCpi : ∀ (i : Nat) (hi : i < evs.length) (laneId : Fin 8) (pub : PublicPayment24),
      evs[i]'hi = .terminal laneId pub →
      ∃ offer : V2.Campaign.Offer, Nonempty (RecordedPin3Asq2CpiRecord24 Q (Exchange.byteRun u Q [] y) offer pub))
    (hMiss : MissingSpendWitness24 poseidon24Ops evs (canonicalSpendExtractor24 poseidon24Ops evs)) :
    ¬ V2.Campaign.Pin3.covered u Q (Exchange.byteRun u Q [] y) := by
  intro hCov
  obtain ⟨hAll, _⟩ := o5_pin3_multi_statement_proved hCov evs hCpi
  obtain ⟨i, hi, laneId, pub, hev, hNoW⟩ :=
    (canonicalSpendExtractor24_missing_iff poseidon24Ops evs).mp hMiss
  obtain ⟨w, _, hSpend, _⟩ := hAll i hi laneId pub hev
  exact hNoW ⟨w, hSpend⟩

/-! ## 3. Headline Frozen PIN-3 Conditional Funds Theorem at `Q = 2^96` -/

private theorem prob_event_le_of_or_pin3 {Q : ℕ}
    {P A B : Exchange.Words Q → Prop} {pA pB : ℚ}
    (hA : V2.Sound.prob (V2.Sound.event A) ≤ pA)
    (hB : V2.Sound.prob (V2.Sound.event B) ≤ pB)
    (hImp : ∀ y, P y → A y ∨ B y) :
    V2.Sound.prob (V2.Sound.event P) ≤ pA + pB := by
  have hSub : V2.Sound.event P ⊆ V2.Sound.event A ∪ V2.Sound.event B := by
    intro y hy
    simp only [V2.Sound.occurs, Finset.mem_union] at hy ⊢
    exact hImp y hy
  have hCard : (V2.Sound.event P).card ≤ (V2.Sound.event A).card + (V2.Sound.event B).card :=
    (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hPos : (0 : ℚ) < (Fintype.card (Exchange.Words Q) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Exchange.Words Q)
  have hLe : V2.Sound.prob (V2.Sound.event P) ≤
      V2.Sound.prob (V2.Sound.event A) + V2.Sound.prob (V2.Sound.event B) := by
    unfold V2.Sound.prob
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hCard) (le_of_lt hPos)
  linarith

/-- **Headline Frozen PIN-3 Conditional Funds Theorem (`pin3_conditional_funds_Q96`)**:
combines:
1. Frozen PIN-3 `AspisV2Pool/Funs.lean` (`d9243c1d`),
2. Preparation-free `PrepFreeImageRun` (ZERO `hPagePrepVaultSame`, ZERO `hMarkerPrepVaultSame`,
   ZERO new runtime rows),
3. 139-link PIN-3 verifier extraction (`RecordedPin3Asq2CpiRecord24`, `V2.Campaign.Pin3.recoverBatch` +
   `V2.Campaign.Pin3.missing_le` + `V2Model.Bridge.spendOfAir`, ZERO stale `d43f8547` verifier), and
4. Bounded Poseidon2 collision allowance (`CollisionBound24`),

to prove BOTH:
- **Funds conservation & solvency**: `Pr[¬ FundsConservedAndSolvent24] < (661 / 1000) * 2^(-37)` at `Q = 2^96`;
- **Full PIN-3 Faerie Gold extraction**: outside the `≤ 2^96 * (RO.factor * readLimit) + J (2^96)`
  extractor failure event, EVERY terminal event satisfies `ProfileSpendRelation (pin3Profile poseidon24Ops v2FaerieSaltSpec)`
  (derived change/recipient salts + non-empty commitment sentinels + `SpendRelation24`). -/
theorem pin3_conditional_funds_Q96
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (u : Exchange.User)
    (trs : Exchange.Words (2 ^ 96) →
      PrepFreeImageRun program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (prepFreeTraceEvents24 (trs y).txs).length ≤ 2 ^ 20)
    (hCpi : ∀ (y : Exchange.Words (2 ^ 96)) (i : Nat) (hi : i < (prepFreeTraceEvents24 (trs y).txs).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (prepFreeTraceEvents24 (trs y).txs)[i]'hi = .terminal laneId pub →
      ∃ offer : V2.Campaign.Offer,
        Nonempty (RecordedPin3Asq2CpiRecord24 (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y) offer pub))
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20) + 5912 * 2 ^ 96 + 99014419355 * 2 ^ 20)
      (f1CollisionAllowance24 (2 ^ 20))
      (fun y => ledgerQueries24 poseidon24Ops (prepFreeTraceEvents24 (trs y).txs)
        (canonicalSpendExtractor24 poseidon24Ops (prepFreeTraceEvents24 (trs y).txs)))) :
    let runs := fun y => prepFreeTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (prepFreeTraceEvents24 (trs y).txs)
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) ∧
    (∀ y : Exchange.Words (2 ^ 96),
      V2.Campaign.Pin3.covered u (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y) →
      ∀ (i : Nat) (hi : i < (prepFreeTraceEvents24 (trs y).txs).length)
        (laneId : Fin 8) (pub : PublicPayment24),
        (prepFreeTraceEvents24 (trs y).txs)[i]'hi = .terminal laneId pub →
        ∃ w : SpendWitness24,
          V2Model.ProfileSpendRelation (V2Model.pin3Profile poseidon24Ops V2Model.v2FaerieSaltSpec) pub w) := by
  intro runs extWs
  constructor
  · have hO5 : V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
        MissingSpendWitness24 poseidon24Ops (runs y).events (extWs y)) ≤
        (2 ^ 96 : ℕ) * (RO.factor * readLimit) + J (2 ^ 96) := by
      have hSub : (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
            MissingSpendWitness24 poseidon24Ops (runs y).events (extWs y)) ⊆
          (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
            ¬ V2.Campaign.Pin3.covered u (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) := by
        intro y hy
        rw [V2.Sound.occurs] at hy ⊢
        exact o5_pin3_missing_imp_not_covered (hCpi y) hy
      exact (V2.Sound.prob_mono hSub).trans (V2.Campaign.Pin3.missing_le u (2 ^ 96))
    have hO6 : V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
        SeqPoseidon2Break24 poseidon24Ops (runs y).events (extWs y)) ≤
        epsP2Coll24 (v2FundsFullByteWork3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20)) :=
      o6_reduction_fullByte3
        (fun P => V2.Sound.prob (V2.Sound.event P))
        (fun A B hAB => V2.Sound.prob_mono (by
          intro y hy; rw [V2.Sound.occurs] at hy ⊢; exact hAB y hy))
        poseidon24Ops (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20)
        (fun y => prepFreeTraceEvents24 (trs y).txs) extWs hLen
        (fun y ls hMem =>
          (genesis_forestTrace_checkpoint_leaves_le poseidon24Ops (prepFreeTraceForestSteps (trs y).txs) ls hMem).trans (hLen y))
        hColl
    have hSum :
        V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
          ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
        v2FundsFullByteBound3 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20) := by
      unfold v2FundsFullByteBound3
      refine prob_event_le_of_or_pin3 hO5 hO6 (fun y hy => ?_)
      by_contra hNeither
      push Not at hNeither
      exact hy ((theoremA5_V2_pin2_deterministic sdk.hPoolNeSys (runs y) (extWs y)).2.2.2.2.2.2
        hNeither.1 hNeither.2)
    exact lt_of_le_of_lt hSum v2_funds_cost3_fullByte_Q96_k20_N20.2.1
  · intro y hCov i hi laneId pub hev
    obtain ⟨w, hProf, _, _⟩ := (o5_pin3_multi_statement_proved hCov (prepFreeTraceEvents24 (trs y).txs) (hCpi y)).1
      i hi laneId pub hev
    exact ⟨w, hProf⟩

#print axioms poseidon24Ops_eq_modelPoseidon24Ops
#print axioms pin3_wire_constants
#print axioms pin3_accepts_rejects_pin2_magic
#print axioms recordedPin3_return_data_sound
#print axioms recordedPin3_rejects_mismatched_pool_ret
#print axioms o5_pin3_multi_statement_proved
#print axioms pin3_conditional_funds_Q96

end V2.Funds5P.Pin3Bridge
