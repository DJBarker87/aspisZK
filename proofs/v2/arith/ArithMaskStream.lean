import ArithMasks
import MaskOrder
import FieldValues
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Lean in
run_cmd do
  let nm := mkPrivateNameCore `TraceNoise `V2.ProverRefine2.limbs32_val
  let info ← getConstInfo nm
  Lean.Elab.Command.liftCoreM do
    addDecl (.thmDecl ⟨⟨`V2.Coupling.Fifteen.Arith.limbs32_word,[],info.type⟩,mkConst nm,[`V2.Coupling.Fifteen.Arith.limbs32_word]⟩)

private theorem seek_shift (k : ℕ) (f g : Route.Stream) (h : ∀ j < k, f j = g j) :
    (Route.seek k f = none ∧ Route.seek k g = none) ∨
    ∃ v m, 1 ≤ m ∧ m ≤ k ∧
      Route.seek k f = some (v, fun j => f (m + j)) ∧
      Route.seek k g = some (v, fun j => g (m + j)) := by
  induction k generalizing f g with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    unfold Route.seek
    rw [h 0 (Nat.zero_lt_succ k)]
    cases hs : Route.sample (g 0) with
    | some v =>
      right
      refine ⟨v, 1, le_rfl, Nat.succ_pos _, ?_, ?_⟩
      · dsimp only; congr 2; funext j; simp only [Route.tail]; congr 1; omega
      · dsimp only; congr 2; funext j; simp only [Route.tail]; congr 1; omega
    | none =>
      rcases ih (Route.tail f) (Route.tail g) (fun j hj => h (j + 1) (by omega)) with
        ⟨hf, hg⟩ | ⟨v, m, hm1, hmk, hf, hg⟩
      · exact Or.inl ⟨hf, hg⟩
      · right
        refine ⟨v, m + 1, by omega, by omega, ?_, ?_⟩
        · dsimp only; rw [hf]; congr 2; funext j; simp only [Route.tail]; congr 1; omega
        · dsimp only; rw [hg]; congr 2; funext j; simp only [Route.tail]; congr 1; omega

/-- Two streams agreeing on the first `16 * n` entries have identical `Route.consecutive n`. -/
theorem consecutive_congr (n : ℕ) (f g : Route.Stream) (h : ∀ j < 16 * n, f j = g j) :
    Route.consecutive n f = Route.consecutive n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    unfold Route.consecutive
    rcases seek_shift 16 f g (fun j hj => h j (by omega)) with
      ⟨hf, hg⟩ | ⟨v, m, hm1, hm16, hf, hg⟩
    · rw [hf, hg]
    · rw [hf, hg]
      simp only [Option.bind_some]
      congr 1
      exact ih (fun j => f (m + j)) (fun j => g (m + j)) (fun j hj => h (m + j) (by omega))

private def maskDigestAt (H : MultiRho3.Hash) (d : Digest) (k : ℕ) : Digest :=
  H (legacy ++ octets d ++ ProverRefine2.le64 k)

private def maskPairs (H : MultiRho3.Hash) (d : Digest) (i : Fin 21345) : PrivateDraws.Pair :=
  fun j => maskDigestAt H d (2 * i.val + j.val)

private theorem mask_refill (H : MultiRho3.Hash) (d : Digest) (c : U64) :
    maskExpanderBlockSpec (block ∘ H) (block d) c = block (maskDigestAt H d c.val) := by
  have dom : ProverRefine2.bytes MASK_EXPAND_DOMAIN.val = legacy := by
    rw [mask_expand_domain_eq]; rfl
  rw [maskExpanderBlockSpec, key_three]
  simp only [Array.val_to_slice, dom, ← octets_value, roundtrip, u64_word_bytes]
  rfl

/-- `expanderStream (block ∘ H) (block d)` agrees with `Route.flatten (maskPairs H d)`
on all `16 * 21345` positions of the legacy mask tape. -/
theorem expanderStream_eq_flatten (H : MultiRho3.Hash) (d : Digest) (pos : ℕ)
    (hpos : pos < 16 * 21345) :
    expanderStream (block ∘ H) (block d) pos = Route.flatten (maskPairs H d) pos := by
  unfold expanderStream
  dsimp only
  have hmod : (pos / 8) % 2 ^ 64 = pos / 8 := Nat.mod_eq_of_lt (by omega)
  rw [mask_refill H d (UScalar.ofNatCore ((pos / 8) % 2 ^ 64) (Nat.mod_lt _ (by decide)))]
  simp only [UScalar.ofNatCore_val_eq, hmod]
  let k := pos / 8
  let j : Fin 8 := ⟨pos % 8, Nat.mod_lt _ (by decide)⟩
  let i : Fin 21345 := ⟨k / 2, by omega⟩
  let u : Fin 2 := ⟨k % 2, by omega⟩
  have heq : pos = 16 * i.val + (finProdFinEquiv (u, j)).val := by
    change pos = 16 * (pos / 8 / 2) + (pos % 8 + 8 * (pos / 8 % 2))
    omega
  have hpair : maskPairs H d i u = maskDigestAt H d k := by
    unfold maskPairs
    rw [show 2 * i.val + u.val = k from Nat.div_add_mod k 2]
  have hdiv : (16 * i.val + (finProdFinEquiv (u, j)).val) / 8 = k := by rw [← heq]
  have hrem : (16 * i.val + (finProdFinEquiv (u, j)).val) % 8 = j.val := by rw [← heq]
  rw [heq, Route.flattenAt]
  apply Fin.ext
  rw [PrivateDraws.low, hpair]
  simp only [blockLowWords, hdiv, hrem]
  rw [← limbs32_word, roundtrip]
  rfl

private theorem collect_of_all_isSome (n : ℕ) (x : Fin n → PrivateDraws.Pair)
    (ok : ∀ j, (PrivateDraws.baseWord (x j)).isSome) :
    ∃ u, MultiRho3.collect n x = some u := by
  induction n with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (ok 0)
    obtain ⟨y, hy⟩ := ih (Fin.tail x) (fun j => ok j.succ)
    exact ⟨Fin.cons (α := fun _ => M) m y, by rw [MultiRho3.collect, hm, Option.bind_some, hy]; rfl⟩

/-- Under `R3.FieldOrder.layout`, any attempt whose private draws pass `permSeed.ok`
satisfies `Route.consecutive 21345` on the Rust `SeedExpander` stream. -/
theorem mask_consecutive_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (e : Fin orderF ≃ F)
    (ok : (MultiRho3.permSeed layout e p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let D := H (List.ofFn p.bytes)
    let key := MultiRho3.expandSeed H p D s (i, 0)
    ∃ v, Route.consecutive 21345 (expanderStream (block ∘ H) (block key)) = some v := by
  intro D key
  let raw : Observer.Expansion := fun j => MultiRho3.expansionWord H p D s (i, j)
  have husable : usable e (layout raw) := by
    simp only [MultiRho3.permSeed] at ok
    split at ok
    next h => exact h.2.2.2
    next => contradiction
  have haligned : usable e (MultiRho3.aligned raw) := (sameTest e raw).mp husable
  obtain ⟨v, hv⟩ := collect_of_all_isSome 21345 (Forest.tapes (MultiRho3.aligned raw)).1 haligned.1
  refine ⟨v, ?_⟩
  have htape : (Forest.tapes raw).1 = maskPairs H key := by
    funext j u; rfl
  rw [consecutive_congr 21345 _ (Route.flatten (maskPairs H key)) (expanderStream_eq_flatten H key),
    ← htape, MultiRho3.maskLaw raw]
  exact hv

/-- Composing `mask_consecutive_of_ok` with `ArithMasks.build_mask_material_generic`:
under `R3.FieldOrder.layout` and `LegacyGeometry`, the translated mask-material builder
succeeds and consumes the pre-reserved nonce for EVERY canonical input with `permSeed.ok`. -/
theorem build_mask_material_of_ok
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (e : Fin orderF ≃ F)
    (hgeom : LegacyGeometry)
    (fp : p.fingerprints = pinnedFingerprints)
    (ok : (MultiRho3.permSeed layout e p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let D := H (List.ofFn p.bytes)
    let stmt_digest := block D
    let mask_nonce := block (MultiRho3.row H p D s i 1)
    let field_entropy := block (MultiRho3.row H p D s i 2)
    let binding := block (MultiRho3.row H p D s i 4)
    ∃ m, build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
      (pureDigest32 (block ∘ H))
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext stmt_digest mask_nonce) field_entropy
      { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
      Result.ok (.Ok m, { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := true }) := by
  intro D stmt_digest mask_nonce field_entropy binding
  have hnz : field_entropy ≠ zeroBlk := by
    intro h
    have z : value zeroBlk = 0 := by decide +kernel
    simp only [MultiRho3.permSeed] at ok
    split at ok
    next yes =>
      apply yes.2.1
      rw [← roundtrip (MultiRho3.row H p D s i 2)]
      exact (congrArg value h).trans z
    next => contradiction
  obtain ⟨enc, _, henc, hbytes⟩ := context_encode_refines stmt_digest mask_nonce
  obtain ⟨v, hv⟩ := mask_consecutive_of_ok H p s i e ok
  have hseed_eq :
      (block ∘ H) (keyBytes (Array.to_slice (Array.make 4#usize [
        MASK_SEED_DOMAIN, Array.to_slice binding, Array.to_slice enc, Array.to_slice field_entropy ]))) =
      block (MultiRho3.expandSeed H p D s (i, 0)) := by
    have dom : ProverRefine2.bytes MASK_SEED_DOMAIN.val = seedDomain 0 := by
      rw [mask_seed_domain_eq]; rfl
    simp only [key_four, Array.val_to_slice, hbytes, dom, ← octets_value,
      stmt_digest, mask_nonce, field_entropy, binding, roundtrip,
      MultiRho3.expandSeed, ZK3.Hybrid.Lazy.Forest.Derivation.values,
      MultiRho3.rowAt, Function.comp_apply, ← fp]
    rfl
  apply build_mask_material_generic (pureDigest32 (block ∘ H)) () (block ∘ H)
    (pureDigest32_spec _) binding stmt_digest mask_nonce field_entropy hnz hgeom enc henc v
  simpa only [hseed_eq] using hv

#print axioms consecutive_congr
#print axioms expanderStream_eq_flatten
#print axioms mask_consecutive_of_ok
#print axioms build_mask_material_of_ok
end V2.Coupling.Fifteen.Arith
