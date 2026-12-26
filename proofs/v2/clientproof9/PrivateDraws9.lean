import AttemptRefine5
import Seed
import B12Reorder

noncomputable section
namespace V2.ClientProof.PrivateDraws9
open Aeneas Aeneas.Std AspisV2Prover
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online
open V2.MultiRho3 V2.Coupling V2.Stopping3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

/-! ## Private Draw Identification (`B12Seeds` / `B12Counter` ↔ `AttemptRefine5`)

Under any oracle `H : MultiRho3.Hash` with `O := Coupling.block ∘ H`, this module identifies
every private draw of `f5w24_prover.prove_f5w24_attempt` (fixture secrets, context, binding,
salt root, tree salts, noise seed, helper seed, sequential running-counter noise draws, and
the three 1,024-row helper column draws) with the exact model draws in `B12Seeds` / `B12Reorder`,
and proves unconditionally (zero external axioms) that `W.ok i = true` implies every private-draw
precondition of `AttemptComposeRefine.prove_f5w24_attempt_refines_wire`. -/

/-- `Coupling.block` converts a `Digest` into its 32-byte `Block` representation, whose
`ProverRefine2.bytes` recovers `octets s`. -/
theorem bytes_block_eq_octets (s : Digest) :
    ProverRefine2.bytes (Coupling.block s).val = octets s := by
  rw [← ProverRefine2.octets_value, Coupling.roundtrip]

/-- `ProverRefine2.value zeroBlk = 0`. -/
theorem value_zeroBlk : ProverRefine2.value zeroBlk = 0 := by
  have h1 : octets (ProverRefine2.value zeroBlk) = octets 0 := by
    rw [ProverRefine2.octets_value]; decide
  have h2 := congrArg (fun bs => digest bs 0) h1
  simpa only [List.nil_append, List.append_nil, List.length_nil] using
    (ZK3.Hybrid.Lazy.Forest.recover [] [] (ProverRefine2.value zeroBlk)).symm.trans
      (h2.trans (ZK3.Hybrid.Lazy.Forest.recover [] [] 0))

/-- `Coupling.block s ≠ zeroBlk` whenever `s ≠ 0`. -/
theorem block_ne_zeroBlk {s : Digest} (hs : s ≠ 0) :
    Coupling.block s ≠ zeroBlk := by
  intro h
  apply hs
  have hv := congrArg ProverRefine2.value h
  rw [Coupling.roundtrip, value_zeroBlk] at hv
  exact hv

/-- Byte-level agreement of the six Rust domain tags with `Forest.Derivation` / `P9.Expanders`. -/
theorem fixtureMaskNonceDom_bytes :
    ProverRefine2.bytes fixtureMaskNonceDom.val = Derivation.nonce := by
  decide

theorem fixtureFieldEntropyDom_bytes :
    ProverRefine2.bytes fixtureFieldEntropyDom.val = Derivation.entropy := by
  decide

theorem fixtureLeafSeedDom_bytes :
    ProverRefine2.bytes fixtureLeafSeedDom.val = Derivation.secret := by
  decide

theorem privateAttemptDom_bytes :
    ProverRefine2.bytes privateAttemptDom.val = Derivation.pre := by
  decide

theorem h1PadDom_bytes :
    ProverRefine2.bytes h1PadDom.val = Schedule.seedDomain 2 := by
  decide

theorem h2PadDom_bytes :
    ProverRefine2.bytes h2PadDom.val = Schedule.seedDomain 3 := by
  decide

theorem maskDDomain_bytes :
    ProverRefine2.bytes maskDDomain.val = Schedule.seedDomain 4 := by
  decide

theorem traceNoiseDomain_eq_noise :
    traceNoiseDomain = Schedule.noise := by
  decide

section FixedAttempt
variable (H : MultiRho3.Hash) (p : Derivation.Public)
  (pub_bytes : alloc.vec.Vec U8)
  (hpub : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn p.bytes)
  (hfp : p.fingerprints = pinnedFingerprints)
  (s : Digest) (i : Fin 8)

local notation "O" => Coupling.block ∘ H
local notation "d" => H (List.ofFn p.bytes)
local notation "attSeed" => Coupling.block (MultiRho3.attemptSeed H s i)
local notation "stmt_digest" => O (ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val)
local notation "mask_nonce" =>
  O (ProverRefine2.bytes fixtureMaskNonceDom.val ++ ProverRefine2.bytes (attSeed).val ++
    ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2])
local notation "field_entropy" =>
  O (ProverRefine2.bytes fixtureFieldEntropyDom.val ++ ProverRefine2.bytes (attSeed).val ++
    ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2])
local notation "leaf_seed" =>
  O (ProverRefine2.bytes fixtureLeafSeedDom.val ++ ProverRefine2.bytes (attSeed).val ++
    ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2])
local notation "ctxBytes" =>
  [1] ++ octets (ProverRefine2.value stmt_digest) ++
    (octets (ProverRefine2.value mask_nonce) ++ List.ofFn pinnedFingerprints)
local notation "binding" =>
  O (ProverRefine2.bytes privateAttemptDom.val ++
    ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val ++ [2] ++ ctxBytes)

include hpub in
theorem stmt_digest_eq : stmt_digest = Coupling.block d := by
  simp only [Function.comp_apply, hpub]

include hpub in
theorem mask_nonce_eq : mask_nonce = Coupling.block (MultiRho3.row H p d s i 1) := by
  simp only [Function.comp_apply, fixtureMaskNonceDom_bytes, bytes_block_eq_octets, hpub,
    MultiRho3.row, Derivation.fixture, List.append_assoc]
  rfl

include hpub in
theorem field_entropy_eq : field_entropy = Coupling.block (MultiRho3.row H p d s i 2) := by
  simp only [Function.comp_apply, fixtureFieldEntropyDom_bytes, bytes_block_eq_octets, hpub,
    MultiRho3.row, Derivation.fixture, List.append_assoc]
  rfl

include hpub in
theorem leaf_seed_eq : leaf_seed = Coupling.block (MultiRho3.row H p d s i 3) := by
  simp only [Function.comp_apply, fixtureLeafSeedDom_bytes, bytes_block_eq_octets, hpub,
    MultiRho3.row, Derivation.fixture, List.append_assoc]
  rfl

include hpub hfp in
theorem ctxBytes_eq :
    ctxBytes = Forest.context (Derivation.values p d (MultiRho3.oldTape H p d s)) i := by
  rw [stmt_digest_eq H p pub_bytes hpub, mask_nonce_eq H p pub_bytes hpub s i,
    Coupling.roundtrip, Coupling.roundtrip]
  simp only [Forest.context, Derivation.values, MultiRho3.rowAt, hfp]

include hpub hfp in
theorem binding_eq : binding = Coupling.block (MultiRho3.row H p d s i 4) := by
  rw [ctxBytes_eq H p pub_bytes hpub hfp s i]
  simp only [Function.comp_apply, privateAttemptDom_bytes, hpub, MultiRho3.row,
    Forest.context, Derivation.values, MultiRho3.rowAt, hfp, List.append_assoc]
  rfl

include hpub hfp in
theorem salt_root_eq :
    modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32 =
      Coupling.block (MultiRho3.row H p d s i 6) := by
  rw [binding_eq H p pub_bytes hpub hfp s i, stmt_digest_eq H p pub_bytes hpub,
    mask_nonce_eq H p pub_bytes hpub s i, leaf_seed_eq H p pub_bytes hpub s i]
  unfold modelLeafSalt
  simp only [Function.comp_apply, Coupling.roundtrip, MultiRho3.row, Forest.master,
    Forest.context, hfp, List.append_assoc]
  rfl

include hpub hfp in
theorem noise_seed_eq :
    modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32 =
      Coupling.block (MultiRho3.tagWord H p d s (i, 0)) := by
  rw [binding_eq H p pub_bytes hpub hfp s i, stmt_digest_eq H p pub_bytes hpub,
    mask_nonce_eq H p pub_bytes hpub s i, leaf_seed_eq H p pub_bytes hpub s i]
  unfold modelLeafSalt MultiRho3.tagWord Extended.extra Extended.tagged
  simp only [Function.comp_apply, Coupling.roundtrip, MultiRho3.row, Derivation.values,
    MultiRho3.rowAt, Forest.context, hfp, List.append_assoc]
  rfl

include hpub hfp in
theorem helper_seed_eq :
    modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32 =
      Coupling.block (MultiRho3.tagWord H p d s (i, 1)) := by
  rw [binding_eq H p pub_bytes hpub hfp s i, stmt_digest_eq H p pub_bytes hpub,
    mask_nonce_eq H p pub_bytes hpub s i, leaf_seed_eq H p pub_bytes hpub s i]
  unfold modelLeafSalt MultiRho3.tagWord Extended.extra Extended.tagged
  simp only [Function.comp_apply, Coupling.roundtrip, MultiRho3.row, Derivation.values,
    MultiRho3.rowAt, Forest.context, hfp, List.append_assoc]
  rfl

private theorem row_salt_eq (t : Fin 3) :
    MultiRho3.row H p d s i ⟨7 + t.val, by omega⟩ =
      H (Forest.leafDomain ++
        octets (MultiRho3.row H p d s i 6) ++
        ([1] ++ octets d ++ (octets (MultiRho3.row H p d s i 1) ++ List.ofFn p.fingerprints)) ++
        [Forest.tag (i, t)]) := by
  fin_cases t <;>
  · unfold MultiRho3.row Forest.seed Forest.context
    rfl

include hpub hfp in
theorem c1_salt_eq :
    O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++
        octets (ProverRefine2.value (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)) ++
        ctxBytes ++ [ProverRefine2.byte aspis_core.r0.merkle.C1_TAG]) =
      Coupling.block (MultiRho3.row H p d s i 7) := by
  rw [salt_root_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    Coupling.roundtrip]
  have hdom : V2.ZK.Hybrid.Lazy.Forest.leafDomain = Forest.leafDomain := by decide
  have htag : ProverRefine2.byte aspis_core.r0.merkle.C1_TAG = Forest.tag (i, 0) := by
    simp only [aspis_core.r0.merkle.C1_TAG, Forest.tag, ↓reduceIte]; decide
  rw [hdom, htag, show (7 : Fin 10) = ⟨7 + (0 : Fin 3).val, by omega⟩ from rfl,
    row_salt_eq H p s i 0]
  simp only [Function.comp_apply, Forest.context, Derivation.values, MultiRho3.rowAt]

include hpub hfp in
theorem c2_salt_eq :
    O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++
        octets (ProverRefine2.value (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)) ++
        ctxBytes ++ [ProverRefine2.byte aspis_core.r0.merkle.C2_TAG]) =
      Coupling.block (MultiRho3.row H p d s i 8) := by
  rw [salt_root_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    Coupling.roundtrip]
  have hdom : V2.ZK.Hybrid.Lazy.Forest.leafDomain = Forest.leafDomain := by decide
  have htag : ProverRefine2.byte aspis_core.r0.merkle.C2_TAG = Forest.tag (i, 1) := by
    simp only [aspis_core.r0.merkle.C2_TAG, Forest.tag, Fin.isValue, Fin.reduceEq, ↓reduceIte]; decide
  rw [hdom, htag, show (8 : Fin 10) = ⟨7 + (1 : Fin 3).val, by omega⟩ from rfl,
    row_salt_eq H p s i 1]
  simp only [Function.comp_apply, Forest.context, Derivation.values, MultiRho3.rowAt]

include hpub hfp in
theorem fold_salt_eq :
    O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++
        octets (ProverRefine2.value (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 125#u8 0#u32)) ++
        ctxBytes ++ [ProverRefine2.byte 114#u8]) =
      Coupling.block (MultiRho3.row H p d s i 9) := by
  rw [salt_root_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    Coupling.roundtrip]
  have hdom : V2.ZK.Hybrid.Lazy.Forest.leafDomain = Forest.leafDomain := by decide
  have htag : ProverRefine2.byte 114#u8 = Forest.tag (i, 2) := by
    simp only [Forest.tag, Fin.isValue, Fin.reduceEq, ↓reduceIte]; decide
  rw [hdom, htag, show (9 : Fin 10) = ⟨7 + (2 : Fin 3).val, by omega⟩ from rfl,
    row_salt_eq H p s i 2]
  simp only [Function.comp_apply, Forest.context, Derivation.values, MultiRho3.rowAt]

include hpub hfp in
theorem h1_seed_eq :
    O (ProverRefine2.bytes h1PadDom.val ++
        ProverRefine2.bytes (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32).val ++
        ctxBytes) =
      Coupling.block (MultiRho3.expandSeed H p d s (i, 2)) := by
  rw [helper_seed_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    h1PadDom_bytes, bytes_block_eq_octets]
  simp only [Function.comp_apply, MultiRho3.expandSeed, List.append_assoc]
  rfl

include hpub hfp in
theorem h2_seed_eq :
    O (ProverRefine2.bytes h2PadDom.val ++
        ProverRefine2.bytes (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32).val ++
        ctxBytes) =
      Coupling.block (MultiRho3.expandSeed H p d s (i, 3)) := by
  rw [helper_seed_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    h2PadDom_bytes, bytes_block_eq_octets]
  simp only [Function.comp_apply, MultiRho3.expandSeed, List.append_assoc]
  rfl

include hpub hfp in
theorem d_seed_eq :
    O (ProverRefine2.bytes maskDDomain.val ++
        ProverRefine2.bytes (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32).val ++
        ctxBytes) =
      Coupling.block (MultiRho3.expandSeed H p d s (i, 4)) := by
  rw [helper_seed_eq H p pub_bytes hpub hfp s i, ctxBytes_eq H p pub_bytes hpub hfp s i,
    maskDDomain_bytes, bytes_block_eq_octets]
  simp only [Function.comp_apply, MultiRho3.expandSeed, List.append_assoc]
  rfl

/-- Unpack `W.ok i = true` into the four explicit predicates of `permSeed`. -/
theorem ok_unpack (e : Fin RO.orderF ≃ Sound.F)
    (hok : (MultiRho3.permSeed traceOrder e p d H s).ok i = true) :
    MultiRho3.row H p d s i 1 ≠ 0 ∧
    MultiRho3.row H p d s i 2 ≠ 0 ∧
    MultiRho3.row H p d s i 3 ≠ 0 ∧
    usable e (traceOrder (fun j => MultiRho3.expansionWord H p d s (i, j))) := by
  unfold MultiRho3.permSeed at hok
  dsimp only at hok
  split_ifs at hok with h
  exact h

include hpub in
theorem nonzero_of_ok (e : Fin RO.orderF ≃ Sound.F)
    (hok : (MultiRho3.permSeed traceOrder e p d H s).ok i = true) :
    mask_nonce ≠ zeroBlk ∧ field_entropy ≠ zeroBlk ∧ leaf_seed ≠ zeroBlk := by
  obtain ⟨h1, h2, h3, _⟩ := ok_unpack H p s i e hok
  rw [mask_nonce_eq H p pub_bytes hpub s i,
    field_entropy_eq H p pub_bytes hpub s i,
    leaf_seed_eq H p pub_bytes hpub s i]
  exact ⟨block_ne_zeroBlk h1, block_ne_zeroBlk h2, block_ne_zeroBlk h3⟩

private theorem zk_first_eq_zk3_first {α β : Type} (f g : α → Option β) (hfg : ∀ x, f x = g x) :
    ∀ n (xs ys : Fin n → α), (∀ j, xs j = ys j) →
      V2.ZK.Hybrid.Lazy.PrivateDraws.first f n xs =
        V2.ZK3.Hybrid.Lazy.PrivateDraws.first g n ys := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro xs ys hxy
    unfold V2.ZK.Hybrid.Lazy.PrivateDraws.first V2.ZK3.Hybrid.Lazy.PrivateDraws.first
    rw [hxy 0, hfg (ys 0)]
    cases g (ys 0) with
    | some v => rfl
    | none => exact ih (Fin.tail xs) (Fin.tail ys) (fun j => hxy j.succ)

private theorem limbs32_val (b : Block) (j : Fin 8) :
    ((PrivateDraws.limbs32 (ProverRefine2.value b)) j).val = Payload.word (ProverRefine2.bytes b.val) (4 * j.val) := by
  have h : (ProverRefine2.value b).val = ∑ i : Fin 8, (Payload.word (ProverRefine2.bytes b.val) (4 * i.val)) * (2^32) ^ i.val := by
    have hv : (ProverRefine2.value b).val = ∑ i : Fin 32, ((ProverRefine2.bytes b.val)[i.val]?.getD 0).toNat * 256 ^ i.val := by
      simp only [ProverRefine2.value, digest, finFunctionFinEquiv_apply, Nat.zero_add]
    rw [hv]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Payload.word, add_zero]
    ring
  have hlt (i : Fin 8) : Payload.word (ProverRefine2.bytes b.val) (4 * i.val) < 2^32 := by
    unfold Payload.word
    have h0 := UInt8.toNat_lt ((ProverRefine2.bytes b.val)[4 * i.val]?.getD 0)
    have h1 := UInt8.toNat_lt ((ProverRefine2.bytes b.val)[4 * i.val + 1]?.getD 0)
    have h2 := UInt8.toNat_lt ((ProverRefine2.bytes b.val)[4 * i.val + 2]?.getD 0)
    have h3 := UInt8.toNat_lt ((ProverRefine2.bytes b.val)[4 * i.val + 3]?.getD 0)
    omega
  let v : Fin 8 → Fin (2^32) := fun i => ⟨Payload.word (ProverRefine2.bytes b.val) (4 * i.val), hlt i⟩
  have heq : (finFunctionFinEquiv (m := 2^32) (n := 8) v : Digest) = ProverRefine2.value b := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply]
    exact h.symm
  have hsymm : PrivateDraws.limbs32 (ProverRefine2.value b) = v := by
    unfold PrivateDraws.limbs32
    rw [← heq]
    exact Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2^32) (n := 8)) v
  rw [hsymm]

/-- `blockLowWords (Coupling.block d)` matches the 8 low 31-bit limbs used by `Stopping3.first8Digest d`. -/
theorem firstBlockDraw_eq_first8Digest (seed_d : Digest) (k : ℕ) :
    firstBlockDraw O (Coupling.block seed_d) k =
      Stopping3.first8Digest (H (Schedule.noise ++ octets seed_d ++ Schedule.le64 k)) := by
  have hkey : traceNoiseKey (Coupling.block seed_d) k =
      Schedule.noise ++ octets seed_d ++ Schedule.le64 k := by
    unfold traceNoiseKey
    rw [traceNoiseDomain_eq_noise, Coupling.roundtrip]
    rfl
  unfold firstBlockDraw Stopping3.first8Digest
  rw [hkey]
  apply zk_first_eq_zk3_first
  · intro w
    unfold V2.ZK.draw V2.ZK3.draw V2.ZK.Hybrid.Lazy.PrivateDraws.baseEquiv
      V2.ZK3.Hybrid.Lazy.PrivateDraws.baseEquiv
    rfl
  · intro j
    apply Fin.ext
    change Payload.word (ProverRefine2.bytes (Coupling.block _).val) (4 * j.val) % 2^31 =
      (PrivateDraws.limbs32 _ j).val % 2^31
    have hl := limbs32_val (Coupling.block (H (Schedule.noise ++ octets seed_d ++ Schedule.le64 k))) j
    rw [Coupling.roundtrip] at hl
    rw [hl]

/-- Bridge from `Stopping3.rustRunningTape` on a `Fin L → Digest` tape to `rustRunningSeq` on an oracle
starting at counter `cnt`. -/
theorem rustRunningSeq_of_tape (seed_d : Digest) :
    ∀ (n L : ℕ) (hL : 2 * n ≤ L) (cnt : ℕ) (f : Fin n → M),
      Stopping3.rustRunningTape n L hL (fun k => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + k.val))) = some f →
      ∃ cnt_end, rustRunningSeq O (Coupling.block seed_d) n cnt = some (List.ofFn f, cnt_end) := by
  intro n
  induction n with
  | zero =>
    intro L hL cnt f _
    refine ⟨cnt, ?_⟩
    have hf : List.ofFn f = [] := by simp
    rw [hf]; rfl
  | succ n ih =>
    intro L hL cnt f h
    unfold Stopping3.rustRunningTape at h
    dsimp only at h
    simp only [Nat.add_zero] at h
    unfold rustRunningSeq rustRunningStep
    rw [firstBlockDraw_eq_first8Digest]
    cases hd0 : Stopping3.first8Digest (H (Schedule.noise ++ octets seed_d ++ Schedule.le64 cnt)) with
    | some m =>
      rw [hd0] at h
      cases ht : Stopping3.rustRunningTape n (L - 1) (by omega)
          (fun k => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + (k.val + 1)))) with
      | none => rw [ht] at h; cases h
      | some g =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have harg : (fun k : Fin (L - 1) => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 ((cnt + 1) + k.val))) =
            (fun k : Fin (L - 1) => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + (k.val + 1)))) := by
          funext k; congr 3; omega
        obtain ⟨cnt_end, hseq⟩ := ih (L - 1) (by omega) (cnt + 1) g (harg ▸ ht)
        refine ⟨cnt_end, ?_⟩
        dsimp only
        rw [hseq, ← h, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
    | none =>
      rw [hd0] at h
      rw [firstBlockDraw_eq_first8Digest]
      cases hd1 : Stopping3.first8Digest (H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + 1))) with
      | none => rw [hd1] at h; cases h
      | some m =>
        rw [hd1] at h
        cases ht : Stopping3.rustRunningTape n (L - 2) (by omega)
            (fun k => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + (k.val + 2)))) with
        | none => rw [ht] at h; cases h
        | some g =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have harg : (fun k : Fin (L - 2) => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 ((cnt + 2) + k.val))) =
              (fun k : Fin (L - 2) => H (Schedule.noise ++ octets seed_d ++ Schedule.le64 (cnt + (k.val + 2)))) := by
            funext k; congr 3; omega
          obtain ⟨cnt_end, hseq⟩ := ih (L - 2) (by omega) (cnt + 2) g (harg ▸ ht)
          refine ⟨cnt_end, ?_⟩
          dsimp only
          rw [hseq, ← h, List.ofFn_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]

/-- `collect` succeeds whenever every pair succeeds. -/
theorem collect_isSome_of_forall : ∀ (n : ℕ) (x : Fin n → PrivateDraws.Pair),
    (∀ j, (PrivateDraws.baseWord (x j)).isSome) →
    (MultiRho3.collect n x).isSome := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx
    unfold MultiRho3.collect
    cases h0 : PrivateDraws.baseWord (x 0) with
    | none => have := hx 0; simp [h0] at this
    | some m =>
      have htail := ih (Fin.tail x) (fun j => hx j.succ)
      cases ht : MultiRho3.collect n (Fin.tail x) with
      | none => simp [ht] at htail
      | some g => simp [Option.bind_some]

include hpub hfp in
/-- `W.ok i = true` implies `rustRunningSeq O noise_seed 8246 0 = some (ms, cnt_end)`
with `ms` matching the exact 8,246 model noise draws of `traceOrder`. -/
theorem rustRunningSeq_of_ok (e : Fin RO.orderF ≃ Sound.F)
    (hok : (MultiRho3.permSeed traceOrder e p d H s).ok i = true) :
    ∃ (ms : List M) (cnt_end : ℕ),
      rustRunningSeq O (modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 126#u8 0#u32) 8246 0 =
        some (ms, cnt_end) ∧
      ms.length = 8246 := by
  obtain ⟨_, _, _, husable⟩ := ok_unpack H p s i e hok
  have hcol := collect_isSome_of_forall 8246 _ husable.2.1
  rw [MultiRho3.traceOrderLaw] at hcol
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hcol
  have hflat : MultiRho3.flattenPairs 8246
      (Forest.tapes (fun j => MultiRho3.expansionWord H p d s (i, j))).2.1 =
      fun k : Fin (8246 * 2) =>
        H (Schedule.noise ++ octets (MultiRho3.tagWord H p d s (i, 0)) ++ Schedule.le64 (0 + k.val)) := by
    funext k
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hcnt : Schedule.counter (a, b) = (finProdFinEquiv (a, b)).val := by
      unfold Schedule.counter
      change 2 * a.val + b.val = b.val + 2 * a.val
      omega
    have hfin : finProdFinEquiv (a, b) = ⟨Schedule.counter (a, b), by rw [hcnt]; exact (finProdFinEquiv (a, b)).isLt⟩ :=
      Fin.ext hcnt.symm
    rw [hfin, MultiRho3.counterIndex]
    have htap : (Forest.tapes (fun j => MultiRho3.expansionWord H p d s (i, j))).2.1 a b =
        MultiRho3.expansionWord H p d s (i, .inr (.inl (a, b))) := rfl
    rw [htap]
    simp only [MultiRho3.expansionWord, Schedule.blockPrefix, Schedule.suffix, Nat.zero_add]
  rw [hflat] at hf
  obtain ⟨cnt_end, hseq⟩ := rustRunningSeq_of_tape H (MultiRho3.tagWord H p d s (i, 0))
    8246 (8246 * 2) (by decide) 0 f hf
  rw [noise_seed_eq H p pub_bytes hpub hfp s i]
  exact ⟨List.ofFn f, cnt_end, hseq, List.length_ofFn⟩

/-- `samplePair` is independent of the bijection `Fin orderF ≃ F` (and `ZK3` vs `ZK`) on `.isSome`
(both check `< orderF = p^5`). -/
theorem samplePair_isSome_iff (e1 : Fin RO.orderF ≃ Sound.F) (e2 : Fin (Sound.p ^ 5) ≃ Sound.F)
    (a b : Digest) :
    (V2.ZK3.Hybrid.Lazy.samplePair (U := RO.radix) e1 (a, b)).isSome ↔
    (V2.ZK.Hybrid.Lazy.samplePair (U := RO.radix) e2 (a, b)).isSome := by
  have hcard : RO.orderF = Sound.p ^ 5 := by
    rw [RO.orderF, ← Nat.card_eq_fintype_card, V2.Sound.card_f]
  simp only [V2.ZK3.Hybrid.Lazy.samplePair, V2.ZK.Hybrid.Lazy.samplePair, V2.ZK3.draw, V2.ZK.draw]
  by_cases ha : a.val < RO.radix - RO.radix % RO.orderF
  · have ha2 : a.val < RO.radix - RO.radix % (Sound.p ^ 5) := hcard ▸ ha
    simp [ha, ha2]
  · have ha2 : ¬ a.val < RO.radix - RO.radix % (Sound.p ^ 5) := hcard ▸ ha
    by_cases hb : b.val < RO.radix - RO.radix % RO.orderF
    · have hb2 : b.val < RO.radix - RO.radix % (Sound.p ^ 5) := hcard ▸ hb
      simp [ha, ha2, hb, hb2]
    · have hb2 : ¬ b.val < RO.radix - RO.radix % (Sound.p ^ 5) := hcard ▸ hb
      simp [ha, ha2, hb, hb2]

include hpub hfp in
/-- `W.ok i = true` implies all three 1,024-row helper column samplers (`h1_pad`, `h2_pad`, `D`)
succeed on every row `j : Fin 1024`. -/
theorem helper_draws_of_ok (e : Fin RO.orderF ≃ Sound.F)
    (hok : (MultiRho3.permSeed traceOrder e p d H s).ok i = true) :
    let helper_seed := modelLeafSalt O binding stmt_digest mask_nonce leaf_seed 127#u8 0#u32
    (∀ j : Fin 1024, (colRowDraw O (O (ProverRefine2.bytes h1PadDom.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome) ∧
    (∀ j : Fin 1024, (colRowDraw O (O (ProverRefine2.bytes h2PadDom.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome) ∧
    (∀ j : Fin 1024, (colRowDraw O (O (ProverRefine2.bytes maskDDomain.val ++ ProverRefine2.bytes helper_seed.val ++ ctxBytes)) j).isSome) := by
  obtain ⟨_, _, _, husable⟩ := ok_unpack H p s i e hok
  have hpair := husable.2.2
  have hcol_ok : ∀ (c : Fin 3) (j : Fin 1024),
      (colRowDraw O (Coupling.block (MultiRho3.expandSeed H p d s (i, ⟨2 + c.val, by omega⟩))) j).isSome := by
    intro c j
    let idx : Fin 3072 := ⟨1024 * c.val + j.val, by omega⟩
    have hpr := hpair idx
    have ht_eq : (Forest.tapes (traceOrder (fun k => MultiRho3.expansionWord H p d s (i, k)))).2.2 idx =
        (Forest.tapes (fun k => MultiRho3.expansionWord H p d s (i, k))).2.2 idx := by
      simp only [traceOrder, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
      rfl
    rw [ht_eq] at hpr
    unfold PrivateDraws.pairRead at hpr
    rw [samplePair_isSome_iff e sampleBasis] at hpr
    have hmod : idx.val % 1024 = j.val := by dsimp [idx]; omega
    have hcol_eq : Schedule.col idx = ⟨2 + c.val, by omega⟩ := by
      apply Fin.ext; unfold Schedule.col; dsimp only [idx]; omega
    have hk0 : fRowKey0 (Coupling.block (MultiRho3.expandSeed H p d s (i, ⟨2 + c.val, by omega⟩)))
        (UScalar.ofNatCore j.val (by change j.val < 2^32; have := j.isLt; omega)) =
        Schedule.blockPrefix (.inr (.inr (idx, 0))) ++
          octets (MultiRho3.expandSeed H p d s (i, Schedule.col idx)) ++
          Schedule.suffix (.inr (.inr (idx, 0))) := by
      rw [hcol_eq]
      unfold fRowKey0 Schedule.blockPrefix Schedule.suffix
      rw [bytes_block_eq_octets]
      simp only [hmod]
      rfl
    have hk1 : fRowKey1 (Coupling.block (MultiRho3.expandSeed H p d s (i, ⟨2 + c.val, by omega⟩)))
        (UScalar.ofNatCore j.val (by change j.val < 2^32; have := j.isLt; omega)) =
        Schedule.blockPrefix (.inr (.inr (idx, 1))) ++
          octets (MultiRho3.expandSeed H p d s (i, Schedule.col idx)) ++
          Schedule.suffix (.inr (.inr (idx, 1))) := by
      rw [hcol_eq]
      unfold fRowKey1 Schedule.blockPrefix Schedule.suffix
      rw [bytes_block_eq_octets]
      simp only [hmod]
      rfl
    have hpair0 : ((finTwoArrowEquiv Digest) ((Forest.tapes (fun k => MultiRho3.expansionWord H p d s (i, k))).2.2 idx)).1 =
        MultiRho3.expansionWord H p d s (i, .inr (.inr (idx, 0))) := rfl
    have hpair1 : ((finTwoArrowEquiv Digest) ((Forest.tapes (fun k => MultiRho3.expansionWord H p d s (i, k))).2.2 idx)).2 =
        MultiRho3.expansionWord H p d s (i, .inr (.inr (idx, 1))) := rfl
    rw [hpair0, hpair1] at hpr
    unfold colRowDraw
    dsimp only
    rw [hk0, hk1]
    simpa only [Function.comp_apply, Coupling.roundtrip, MultiRho3.expansionWord] using hpr
  dsimp only
  rw [h1_seed_eq H p pub_bytes hpub hfp s i,
    h2_seed_eq H p pub_bytes hpub hfp s i,
    d_seed_eq H p pub_bytes hpub hfp s i]
  exact ⟨hcol_ok 0, hcol_ok 1, hcol_ok 2⟩

end FixedAttempt

#print axioms bytes_block_eq_octets
#print axioms block_ne_zeroBlk
#print axioms stmt_digest_eq
#print axioms mask_nonce_eq
#print axioms field_entropy_eq
#print axioms leaf_seed_eq
#print axioms ctxBytes_eq
#print axioms binding_eq
#print axioms salt_root_eq
#print axioms noise_seed_eq
#print axioms helper_seed_eq
#print axioms c1_salt_eq
#print axioms c2_salt_eq
#print axioms fold_salt_eq
#print axioms h1_seed_eq
#print axioms h2_seed_eq
#print axioms d_seed_eq
#print axioms nonzero_of_ok
#print axioms rustRunningSeq_of_ok
#print axioms helper_draws_of_ok
end V2.ClientProof.PrivateDraws9
