import nkwallet.arith.CheckpointsNK
import nkwallet.arith.CopyHelperProverNK
import nkwallet.arith.SumcheckDriverProverNK
import nkwallet.arith.ArithNoiseNK
import nkwallet.arith.Pin9ProverHelpers
import CommitHelpersRefine

/-!
# V2-PIN-8 Commit-Helpers Prover Refinement (`CommitHelpersProverNK`)

Refines `AspisV2ProverPin8.f5w24_prover.commit_helpers` (rows `0..27`, `139`-link
`build_copy_helper_f5w24`, `commit_c2_f5`, `empty_rows`, `cube_sum_f`, `prove_sumcheck_f5`,
`terminal_f5w24`, `claim_payload`, `sample_ood_f_simul`) under the V2-PIN-8 transcript
domain tag `v2-f5h-a2t-gaff-b21-q21-nk1`, landing directly on
`AspisV2ProverPin8.f5w24_prover.prove_opening` (or `Err Rejected` when OOD rejects).
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.f5w24_prover AspisV2Prover.f5w24_format AspisV2Prover.f5w24_verify AspisV2Prover.r1_wire
open V2.ZK3.Honest.Trial V2.ProverRefine5 V2.Helper3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local irreducible] fullMerkleLayer

/-- NKSPLIT initial transcript state absorbing the V2-PIN-8 domain tag (`v2-f5h-a2t-gaff-b21-q21-nk1`),
`public_bytes`, and `c1_root`. -/
def semInitStateNK (O : Bytes → Block) (public_bytes : Slice U8) (c1_root : Block) : Block :=
  O (ProverRefine2.bytes r1_wire.DOMAIN.val ++
     ProverRefine2.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val ++
     [0] ++ le32 public_bytes.val.length ++ ProverRefine2.bytes public_bytes.val ++ octets (value c1_root))

/-- Real NKSPLIT base trace `freeMapNK x + t` lifted to `IOP.Trace F` (columns `0..26`,
with row `1023` balanced over the 809 inactive rows). -/
def realTraceNK (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246) : V2.Sound.IOP.Trace F :=
  fun c r => if h : c.val < 27 then algebraMap M F ((freeMapNK x + t) ⟨c.val, h⟩ r) else 0

private theorem array1024_len {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property
private theorem array17_len {α : Type} (a : Array α 17#usize) : a.val.length = 17 := a.property
private theorem array10_len {α : Type} (a : Array α 10#usize) : a.val.length = 10 := a.property

private theorem array_index_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_index_mut_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_mut_usize a i = Result.ok (a.val[i.val]'hi, fun v => Aeneas.Std.Array.set a i v) := by
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_update_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x := by
  refine ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem array_repeat_get {α : Type} {n : Usize} (x : α) (i : ℕ) (hi : i < (Array.repeat n x).val.length) :
    (Array.repeat n x).val[i]'hi = x := by
  have h : (Array.repeat n x).val[i]? = some x := by
    rw [Array.repeat_val, List.getElem?_replicate, ite_eq_left (by simpa [Array.repeat_val] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private theorem vec_deref_val' {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

private theorem bind_step {α β : Type} {e : Result α} {v : α} {k : α → Result β} {r : Result β}
    (he : e = Result.ok v) (hk : k v = r) : Std.bind e k = r := by
  rw [he, bind_ok]; exact hk

private theorem lift_step {α β : Type} {v : α} {k : α → Result β} {r : Result β}
    (hk : k v = r) : Std.bind (lift v) k = r := by
  rw [bind_lift]; exact hk

private theorem row_shape_empty_lo (row : U8) (h : row.val ≤ 3) :
    AspisV2Prover.f5w24_format.row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := by
  unfold AspisV2Prover.f5w24_format.row_shape_f5
  rw [ite_eq_left (show 0#u8 ≤ row from Nat.zero_le _), ite_eq_left (show row ≤ 3#u8 from h)]

private theorem row_shape_4 : AspisV2Prover.f5w24_format.row_shape_f5 4#u8 = Result.ok (some (1#u8, 32#usize)) := by
  unfold AspisV2Prover.f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 4#u8), ite_eq_right (by decide : ¬ 4#u8 ≤ 3#u8),
      ite_eq_right (by decide : ¬ 5#u8 ≤ 4#u8)]
  rfl

private theorem row_shape_16 : AspisV2Prover.f5w24_format.row_shape_f5 16#u8 = Result.ok (some (2#u8, 20#usize)) := by
  unfold AspisV2Prover.f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 16#u8), ite_eq_right (by decide : ¬ 16#u8 ≤ 15#u8)]
  change Result.ok (some (2#u8, AspisV2Prover.f5w24_format.F_BYTES)) = Result.ok (some (2#u8, 20#usize))
  rw [AspisV2Prover.f5w24_format.F_BYTES]

private theorem row_shape_27 : AspisV2Prover.f5w24_format.row_shape_f5 27#u8 = Result.ok (some (3#u8, 2400#usize)) := by
  unfold AspisV2Prover.f5w24_format.row_shape_f5
  rw [ite_eq_left (by decide : 0#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 3#u8),
      ite_eq_left (by decide : 5#u8 ≤ 27#u8), ite_eq_right (by decide : ¬ 27#u8 ≤ 15#u8)]
  change (do let i ← lift (Usize.wrapping_mul 4#usize AspisV2Prover.f5w24_format.COLS)
             let i1 ← lift (Usize.wrapping_mul i AspisV2Prover.f5w24_format.F_BYTES)
             Result.ok (some (3#u8, i1))) = Result.ok (some (3#u8, 2400#usize))
  rw [bind_lift, bind_lift]
  refine congrArg (fun x => Result.ok (some (3#u8, x))) (UScalar.val_eq_imp _ _ ?_)
  rw [AspisV2Prover.f5w24_format.COLS, AspisV2Prover.f5w24_format.F_BYTES]
  have h1 : (Usize.wrapping_mul 4#usize 30#usize).val = 120 := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big 120 (by decide))
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h1]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big 2400 (by decide))

/-! ### 4. Whole `commit_helpers` refinement to `prove_opening` (or `Err Rejected`) -/

private theorem semantic_bytes_eq : AspisV2Prover.f5w24_format.SEMANTIC_BYTES = Result.ok 8024#usize := by
  have hle : ∀ (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30),
      a + b = Result.ok (UScalar.ofNatCore (a.val + b.val) (usize_lt_pow_big _ h)) := by
    intro a b h
    have hlt : a.val + b.val < 2 ^ System.Platform.numBits := usize_lt_pow_big _ h
    have hcb : UScalar.check_bounds UScalarTy.Usize (Add.add a.val b.val) = true := by
      simp [UScalar.check_bounds]; exact hlt
    simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    rw [dite_eq_left hcb]; rfl
  have hmul : ∀ (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30),
      a * b = Result.ok (UScalar.ofNatCore (a.val * b.val) (usize_lt_pow_big _ h)) := by
    intro a b h
    have hlt : a.val * b.val < 2 ^ System.Platform.numBits := usize_lt_pow_big _ h
    have hcb : UScalar.check_bounds UScalarTy.Usize (Mul.mul a.val b.val) = true := by
      simp [UScalar.check_bounds]; exact hlt
    simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt]
    rw [dite_eq_left hcb]; rfl
  unfold AspisV2Prover.f5w24_format.SEMANTIC_BYTES AspisV2Prover.f5w24_format.SEMANTIC_PREFIX_BYTES
    AspisV2Prover.f5w24_format.SEM_ROUND_COEFFS AspisV2Prover.f5w24_format.F_BYTES AspisV2Prover.f5w24_format.COLS
  rw [hmul 28#usize 5#usize (by decide), bind_ok,
      hle 32#usize _ (by decide), bind_ok,
      hle _ 32#usize (by decide), bind_ok,
      hle _ 20#usize (by decide), bind_ok,
      hmul 27#usize 20#usize (by decide), bind_ok,
      hmul 10#usize _ (by decide), bind_ok,
      hle _ _ (by decide), bind_ok,
      hmul 4#usize 30#usize (by decide), bind_ok,
      hmul _ 20#usize (by decide), bind_ok,
      hle _ _ (by decide)]
  exact congrArg Result.ok (UScalar.val_eq_imp _ _ rfl)

private theorem limbs_of_canonF (q : Quintic) (hq : CanonF q) :
    ∀ k : Fin 5, CanonM31 (q.val[k.val]'(by rw [q.property]; exact k.isLt)) := fun k => by
  have hl : q.val[k.val]'(by rw [q.property]; exact k.isLt) = limb q k.val := by
    unfold limb; rw [List.getElem?_eq_getElem (by rw [q.property]; exact k.isLt)]; rfl
  rw [hl]; fin_cases k
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2.1
  · exact hq.2.2.2.1
  · exact hq.2.2.2.2

/-- Bundled outputs of `AspisV2Prover.f5w24_prover.commit_helpers` prior to `sample_ood_f_simul` / `prove_opening`. -/
structure CommitHelpersOutNK where
  c2_tree : AspisV2Prover.f5w24_prover.PrunedArityTree
  a1 : Array Quintic 1024#usize
  a2 : Array Quintic 1024#usize
  h1_rows : Array Quintic 1024#usize
  h2_rows : Array Quintic 1024#usize
  wide7 : Array Quintic 17#usize
  state8 : Block
  sem_bytes9 : alloc.vec.Vec U8
  r27_rec : alloc.vec.Vec U8
  alpha : Array Quintic 10#usize

/-- Bundled outputs of the `some` (OOD accepted) branch of `commit_helpers`. -/
structure CommitHelpersOodOutNK where
  z0 : QuinticCirclePoint
  z1 : QuinticCirclePoint
  z2 : QuinticCirclePoint
  state31 : Block
  sem_bytes10 : alloc.vec.Vec U8

private theorem cubeSumF_eq_sum_maskEval (df : Fin 1024 → F) :
    cubeSumF df = ∑ a ∈ Finset.range 1024,
      maskEval df (fun c : Fin 10 => if a.testBit (9 - c.val) then 1 else 0) := by
  have hbit_cnt : ∀ (k : ℕ), k < 10 →
      ((Finset.range 1024).filter (fun a => a.testBit k = true)).card = 512 := by
    intro k hk
    let S := (Finset.range 1024).filter (fun a => a.testBit k = true)
    let T := (Finset.range 1024).filter (fun a => a.testBit k = false)
    have hst : S.card = T.card := by
      refine Finset.card_bij (fun a _ => a ^^^ (1 <<< k)) ?_ ?_ ?_
      · intro a ha
        simp only [S, T, Finset.mem_filter, Finset.mem_range] at ha ⊢
        refine ⟨?_, by simp [Nat.testBit_xor, Nat.testBit_shiftLeft, ha.2]⟩
        have ha' : a < 2 ^ 10 := ha.1
        have hk' : 1 <<< k < 2 ^ 10 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
        exact Nat.xor_lt_two_pow ha' hk'
      · intro a₁ _ a₂ _ h; have := congrArg (· ^^^ (1 <<< k)) h; simpa using this
      · intro b hb
        refine ⟨b ^^^ (1 <<< k), ?_, by simp⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_range] at hb ⊢
        refine ⟨?_, by simp [Nat.testBit_xor, Nat.testBit_shiftLeft, hb.2]⟩
        have hb' : b < 2 ^ 10 := hb.1
        have hk' : 1 <<< k < 2 ^ 10 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk
        exact Nat.xor_lt_two_pow hb' hk'
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.range 1024 := by
      ext a; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases a.testBit k <;> simp
    have htot : S.card + T.card = 1024 := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]
    change S.card = 512; omega
  have hpow_sum : ∀ (i : Fin 10) (j : Fin 28),
      ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val =
        (512 : F) * (1 + if j.val = 0 then (1 : F) else 0) := by
    intro i j
    let S := (Finset.range 1024).filter (fun a => a.testBit (9 - i.val) = true)
    let T := (Finset.range 1024).filter (fun a => a.testBit (9 - i.val) = false)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [S, T, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hun : S ∪ T = Finset.range 1024 := by
      ext a; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases a.testBit (9 - i.val) <;> simp
    have hcS : S.card = 512 := hbit_cnt (9 - i.val) (by omega)
    have hcT : T.card = 512 := by
      have htot : S.card + T.card = 1024 := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]
      omega
    have hsplit : ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val =
        (∑ a ∈ S, (1 : F)) + (∑ a ∈ T, (0 : F) ^ j.val) := by
      rw [← hun, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [S, Finset.mem_filter] at ha; simp [ha.2]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [T, Finset.mem_filter] at ha; simp [ha.2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, hcS, hcT, nsmul_eq_mul, nsmul_eq_mul]
    by_cases hj0 : j.val = 0
    · simp [hj0]; norm_num
    · simp [hj0, zero_pow hj0]
  unfold cubeSumF
  symm
  calc ∑ a ∈ Finset.range 1024, maskEval df (fun c => if a.testBit (9 - c.val) then 1 else 0)
      = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ∑ a ∈ Finset.range 1024, (if a.testBit (9 - i.val) then (1 : F) else 0) ^ j.val := by
        unfold maskEval
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin 10, ∑ j : Fin 28,
          df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
            ((512 : F) * (1 + if j.val = 0 then (1 : F) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hpow_sum]
    _ = (512 : F) * ∑ i : Fin 10,
          ((∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
            df ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have h0 : ∑ j : Fin 28,
            df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
              (if j.val = 0 then (1 : F) else 0) =
            df ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩ := by
          rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · simp
          · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
                ((512 : F) * (1 + if j.val = 0 then (1 : F) else 0))
            = (512 : F) * ((∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
                ∑ j : Fin 28, df ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ *
                  (if j.val = 0 then (1 : F) else 0)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [h0]

private theorem sumcheckTrace_bytes_length (O : Bytes → Block)
    (cols : AspisV2Prover.f5w24_prover.ColumnsRef) (df : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wf : Fin 17 → F) (st0 : Block) :
    ∀ (k : ℕ) (hk : k ≤ 10), (sumcheckTrace O cols df termFn wf st0 k hk).2.1.length = 545 * k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := sumcheckTrace_bytes_length O cols df termFn wf st0 k (by omega)
    have henc : ∀ x : F, (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis x i).val)).flatten.length = 20 := by
      intro x; rw [List.length_flatten]; simp [le32]
    change ((sumcheckTrace O cols df termFn wf st0 k (by omega)).2.1 ++
      ([2] ++ le32 540 ++ _)).length = 545 * (k + 1)
    rw [List.length_append, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, le32, List.length_flatten,
      List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have _ := henc
    omega

attribute [local irreducible] sumcheckTrace

theorem commit_helpers_nk_refines_to_prove_opening {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : OraclePair inst hash O)
    (hopt : OptionTrySpec) (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec)
    (hclr : VecClearSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (hdrop : CoreMemDropSpec)
    (pub : AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (s : V2.Sound.IOP.Payment.Statement) (t : V2.Sound.IOP.Witness M) (x : V2.ZK3.V M 8246)
    (hvar : match pub.payment with
      | .PrivateTransfer _ => rustVariantOf s = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
      | .Withdrawal _ => rustVariantOf s = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal)
    (happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (hterm : TerminalF5W24SpecNK pub termFn)
    (shared1024 shared256 : f5w24_prover.SharedLoPoints)
    (hsh1024 : SharedLoPointsInv 1024 shared1024)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Block)
    (c1_tree : f5w24_prover.PrunedArityTree) (c1_leaves : ℕ → Block)
    (hc1 : TreeCommitted O c1_leaves c1_tree)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hbase_c : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[l.val]'(by rw [base_coeffs.property]; exact l.isLt)).val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hd_c : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (public_bytes : alloc.vec.Vec U8) (hpub_len : public_bytes.val.length < 2 ^ 30)
    (noised : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (htr_ref : TraceStateRefines noised.state (V2.Sound.IOP.Payment.base (realTraceNK t x)))
    (base_rows : Array (Array M31 1024#usize) 27#usize)
    (d_rows h1_pad_rows h2_pad_rows : Array Quintic 1024#usize)
    (hbase_r : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_rows.val[l.val]'(by rw [base_rows.property]; exact l.isLt)).val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hd_r : ∀ j : Fin 1024, CanonF (d_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hh1_p : ∀ r : ℕ, (hr : r < 1024) → CanonF (h1_pad_rows.val[r]'(by rw [array1024_len]; exact hr)))
    (hh2_p : ∀ r : ℕ, (hr : r < 1024) → CanonF (h2_pad_rows.val[r]'(by rw [array1024_len]; exact hr)))
    (hh1_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24NK r = true →
      absF (h1_pad_rows.val[r]'(by rw [array1024_len]; exact hr)) = 0)
    (hh2_z : ∀ r : ℕ, (hr : r < 1024) → isActiveMask24NK r = true →
      absF (h2_pad_rows.val[r]'(by rw [array1024_len]; exact hr)) = 0)
    (hsum_zero : SumAt termFn (AspisV2ProverPin8.beforeSumNK inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows)) :
    let c1_root := fullMerkleLayer O c1_leaves 21 0
    let st0 := semInitStateNK O (alloc.vec.Vec.deref public_bytes) c1_root
    let bs0 := octets (value c1_root)
    let eRec : Bytes := [0] ++ le32 0
    let s1 := semAbsorbSampleStep O 0 eRec st0 bs0
    let s2 := semAbsorbSampleStep O 1 eRec s1.1 s1.2.1
    let s3 := semAbsorbSampleStep O 2 eRec s2.1 s2.2.1
    let s4 := semAbsorbSampleStep O 3 eRec s3.1 s3.2.1
    ∃ out : CommitHelpersOutNK,
      (∀ j : Fin 1024, CanonF (out.h1_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt))) ∧
      (∀ j : Fin 1024, CanonF (out.h2_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt))) ∧
      (∀ j : Fin 1024, CanonF (out.a1.val[j.val]'(by rw [array1024_len]; exact j.isLt))) ∧
      (∀ j : Fin 1024, CanonF (out.a2.val[j.val]'(by rw [array1024_len]; exact j.isLt))) ∧
      (∀ j : Fin 1024, out.a1.val[j.val]'(by rw [array1024_len]; exact j.isLt) =
        out.h1_rows.val[tauRowNat j.val]'(by rw [array1024_len]; exact tauRowNat_lt j.val j.isLt)) ∧
      (∀ j : Fin 1024, out.a2.val[j.val]'(by rw [array1024_len]; exact j.isLt) =
        out.h2_rows.val[tauRowNat j.val]'(by rw [array1024_len]; exact tauRowNat_lt j.val j.isLt)) ∧
      (∀ r : Fin 1024,
        absF (out.h1_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
          rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (s1.2.2, s2.2.2) r.val +
            absF (h1_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) ∧
        absF (out.h2_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
          rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (s3.2.2, s4.2.2) r.val +
            absF (h2_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt))) ∧
      TreeCommitted O (c2LeafDigest O c2_salt_seed (c2Col10 out.a1 out.a2)) out.c2_tree ∧
      (∀ i : Fin 10, CanonF (out.alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
      out.sem_bytes9.val.length = 5619 ∧ out.r27_rec.val.length = 2405 ∧
      let d27 := O (oodRow27Key out.state8 (alloc.vec.Vec.deref out.r27_rec))
      (sample_ood_f_simul inst out.state8 (alloc.vec.Vec.deref out.r27_rec) hash = Result.ok none ∧
        AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
          c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
          public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
            Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected)) ∨
      ∃ ood : CommitHelpersOodOutNK,
        sample_ood_f_simul inst out.state8 (alloc.vec.Vec.deref out.r27_rec) hash =
          Result.ok (some (Array.make 3#usize [ood.z0, ood.z1, ood.z2], ood.state31)) ∧
        CanonF ood.z0.x ∧ CanonF ood.z0.y ∧ CanonF ood.z1.x ∧ CanonF ood.z1.y ∧ CanonF ood.z2.x ∧ CanonF ood.z2.y ∧
        (∃ a b c : F, OnCircleF a ood.z0 ∧ OnCircleF b ood.z1 ∧ OnCircleF c ood.z2) ∧
        AspisV2ProverPin8.beforeOpeningNK inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
          Result.ok (core.result.Result.Ok ⟨out.c2_tree, out.a1, out.a2, ood.sem_bytes10,
            ood.state31, out.alpha, ood.z0, ood.z1, ood.z2⟩) ∧
        ood.sem_bytes10.val.length = 8024 ∧
        ProverRefine2.bytes ood.sem_bytes10.val =
          ProverRefine2.bytes out.sem_bytes9.val ++ ProverRefine2.bytes out.r27_rec.val ∧
        (∃ a b c : U8, ood.state31 = O (oodStateKey d27 a b c)) ∧
        AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
          c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
          public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
            AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash true shared1024 shared256
              c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
              out.c2_tree out.a1 out.a2 ood.sem_bytes10 ood.state31 out.alpha ood.z0 ood.z1 ood.z2 := by
  dsimp only
  let c1_root := fullMerkleLayer O c1_leaves 21 0
  have hc1_root : f5w24_prover.PrunedArityTree.root c1_tree = Result.ok c1_root :=
    tree_root_refines O c1_leaves c1_tree hc1
  let sem0 := alloc.vec.Vec.with_capacity U8 8024#usize
  obtain ⟨sem1, hsem1_ext, hsem1_v⟩ := vec_extend_u8 sem0 (Array.to_slice c1_root)
    (by simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, c1_root.property])
  have hsem1_len : sem1.val.length = 32 := by
    rw [hsem1_v]; simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, c1_root.property]
  have hsem1_b : ProverRefine2.bytes sem1.val = octets (value c1_root) := by
    rw [hsem1_v]; simp [sem0, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Array.val_to_slice, octets_value]
  let st0 := semInitStateNK O (alloc.vec.Vec.deref public_bytes) c1_root
  have hst0_dig : inst.digest hash (Array.to_slice (Array.make 6#usize
      [r1_wire.DOMAIN, AspisV2ProverPin8.f5w24_format.DOMAIN_TAG, Array.to_slice (Array.make 1#usize [0#u8]),
       Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))),
       alloc.vec.Vec.deref public_bytes, Array.to_slice c1_root])) = Result.ok st0 := by
    rw [hO.digest.1]
    have hkey6 : keyBytes (Array.to_slice (Array.make 6#usize
        [r1_wire.DOMAIN, AspisV2ProverPin8.f5w24_format.DOMAIN_TAG, Array.to_slice (Array.make 1#usize [0#u8]),
         Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))),
         alloc.vec.Vec.deref public_bytes, Array.to_slice c1_root])) =
        ProverRefine2.bytes r1_wire.DOMAIN.val ++ ProverRefine2.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val ++
        [0] ++ le32 (alloc.vec.Vec.deref public_bytes).val.length ++
        ProverRefine2.bytes (alloc.vec.Vec.deref public_bytes).val ++ octets (value c1_root) := by
      simp only [keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, octets_value]
      have hlen_u32 : (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes)).val = public_bytes.val.length :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change public_bytes.val.length < 2 ^ 32; omega)
      have h0 : ProverRefine2.bytes [0#u8] = [0] := rfl
      have hle' : ProverRefine2.bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len public_bytes))).val =
          le32 (alloc.vec.Vec.deref public_bytes).val.length := by
        rw [ProverRefine2.word_bytes, hlen_u32, vec_deref_val']
      rw [h0, hle']
    rw [hkey6]; rfl
  -- Rows 0..3: four empty records → lam1, chi1, lam2, chi2
  let empty_sl := Array.to_slice (Std.Array.empty U8)
  have hempty_rec : ∀ (row : U8), row.val ≤ 3 →
      ∃ rv : alloc.vec.Vec U8, encode_record_f5 row empty_sl = Result.ok (core.result.Result.Ok rv) ∧
        rv.val.length = 5 ∧ ProverRefine2.bytes rv.val = [0] ++ le32 0 := by
    intro row hrow
    have hsh : row_shape_f5 row = Result.ok (some (0#u8, 0#usize)) := row_shape_empty_lo row hrow
    obtain ⟨rv, hok, hb⟩ := encode_record_f5_refines row 0#u8 0#usize empty_sl hsh rfl (by decide) (usize_max_ge_big 5 (by decide))
    refine ⟨rv, hok, ?_, ?_⟩
    · have hbl : (ProverRefine2.bytes rv.val).length = rv.val.length := by simp [ProverRefine2.bytes]
      rw [← hbl, hb]; simp [le32, empty_sl, Array.val_to_slice, Std.Array.empty, ProverRefine2.bytes]
    · rw [hb]; have hb0 : ProverRefine2.byte 0#u8 = 0 := rfl
      simp [hb0, empty_sl, Array.val_to_slice, Std.Array.empty, ProverRefine2.bytes]
  obtain ⟨r0v, hr0_ok, hr0_len, hr0_b⟩ := hempty_rec 0#u8 (by decide)
  obtain ⟨sem2, hsem2_ext, hsem2_v⟩ := vec_extend_u8 sem1 (alloc.vec.Vec.deref r0v) (by rw [vec_deref_val', hr0_len, hsem1_len]; decide)
  obtain ⟨q_lam1, hlam1_ok, clam1, alam1⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 0#u8 empty_sl st0 sem1 r0v hr0_ok sem2 hsem2_ext
  let st1 := (semAbsorbSampleStep O 0 ([0] ++ le32 0) st0 (octets (value c1_root))).1
  have hst1_eq : O (octets (value (O (octets (value st0) ++ [0, (160 + (0#u8).val).toUInt8] ++ ProverRefine2.bytes r0v.val))) ++ [2]) = st1 := by
    rw [hr0_b]; rfl
  have halam1_eq : absF q_lam1 = (semAbsorbSampleStep O 0 ([0] ++ le32 0) st0 (octets (value c1_root))).2.2 := by
    rw [alam1, hr0_b]; rfl
  obtain ⟨r1v, hr1_ok, hr1_len, hr1_b⟩ := hempty_rec 1#u8 (by decide)
  obtain ⟨sem3, hsem3_ext, hsem3_v⟩ := vec_extend_u8 sem2 (alloc.vec.Vec.deref r1v) (by rw [vec_deref_val', hr1_len, hsem2_v, List.length_append, vec_deref_val', hr0_len, hsem1_len]; decide)
  obtain ⟨q_chi1, hchi1_ok, cchi1, achi1⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 1#u8 empty_sl st1 sem2 r1v hr1_ok sem3 hsem3_ext
  let bs1 := (semAbsorbSampleStep O 0 ([0] ++ le32 0) st0 (octets (value c1_root))).2.1
  let st2 := (semAbsorbSampleStep O 1 ([0] ++ le32 0) st1 bs1).1
  have hst2_eq : O (octets (value (O (octets (value st1) ++ [0, (160 + (1#u8).val).toUInt8] ++ ProverRefine2.bytes r1v.val))) ++ [2]) = st2 := by
    rw [hr1_b]; rfl
  have hachi1_eq : absF q_chi1 = (semAbsorbSampleStep O 1 ([0] ++ le32 0) st1 bs1).2.2 := by
    rw [achi1, hr1_b]; rfl
  obtain ⟨r2v, hr2_ok, hr2_len, hr2_b⟩ := hempty_rec 2#u8 (by decide)
  obtain ⟨sem4, hsem4_ext, hsem4_v⟩ := vec_extend_u8 sem3 (alloc.vec.Vec.deref r2v) (by rw [vec_deref_val', hr2_len, hsem3_v, List.length_append, hsem2_v, List.length_append, vec_deref_val', vec_deref_val', hr1_len, hr0_len, hsem1_len]; decide)
  obtain ⟨q_lam2, hlam2_ok, clam2, alam2⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 2#u8 empty_sl st2 sem3 r2v hr2_ok sem4 hsem4_ext
  let bs2 := (semAbsorbSampleStep O 1 ([0] ++ le32 0) st1 bs1).2.1
  let st3 := (semAbsorbSampleStep O 2 ([0] ++ le32 0) st2 bs2).1
  have hst3_eq : O (octets (value (O (octets (value st2) ++ [0, (160 + (2#u8).val).toUInt8] ++ ProverRefine2.bytes r2v.val))) ++ [2]) = st3 := by
    rw [hr2_b]; rfl
  have halam2_eq : absF q_lam2 = (semAbsorbSampleStep O 2 ([0] ++ le32 0) st2 bs2).2.2 := by
    rw [alam2, hr2_b]; rfl
  obtain ⟨r3v, hr3_ok, hr3_len, hr3_b⟩ := hempty_rec 3#u8 (by decide)
  obtain ⟨sem5, hsem5_ext, hsem5_v⟩ := vec_extend_u8 sem4 (alloc.vec.Vec.deref r3v) (by rw [vec_deref_val', hr3_len, hsem4_v, List.length_append, hsem3_v, List.length_append, hsem2_v, List.length_append, vec_deref_val', vec_deref_val', vec_deref_val', hr2_len, hr1_len, hr0_len, hsem1_len]; decide)
  obtain ⟨q_chi2, hchi2_ok, cchi2, achi2⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 3#u8 empty_sl st3 sem4 r3v hr3_ok sem5 hsem5_ext
  let bs3 := (semAbsorbSampleStep O 2 ([0] ++ le32 0) st2 bs2).2.1
  let st4 := (semAbsorbSampleStep O 3 ([0] ++ le32 0) st3 bs3).1
  have hst4_eq : O (octets (value (O (octets (value st3) ++ [0, (160 + (3#u8).val).toUInt8] ++ ProverRefine2.bytes r3v.val))) ++ [2]) = st4 := by
    rw [hr3_b]; rfl
  have hachi2_eq : absF q_chi2 = (semAbsorbSampleStep O 3 ([0] ++ le32 0) st3 bs3).2.2 := by
    rw [achi2, hr3_b]; rfl
  have hsem5_len : sem5.val.length = 52 := by
    rw [hsem5_v, List.length_append, hsem4_v, List.length_append, hsem3_v, List.length_append, hsem2_v, List.length_append,
        vec_deref_val', vec_deref_val', vec_deref_val', vec_deref_val', hr3_len, hr2_len, hr1_len, hr0_len, hsem1_len]
  -- wide4 with slots 13..16 populated
  let wide0 := Array.repeat 17#usize Quintic.ZERO
  let wide1 := Aeneas.Std.Array.set wide0 13#usize q_lam1
  let wide2 := Aeneas.Std.Array.set wide1 14#usize q_chi1
  let wide3 := Aeneas.Std.Array.set wide2 15#usize q_lam2
  let wide4 := Aeneas.Std.Array.set wide3 16#usize q_chi2
  have hw4_val : ∀ (j : ℕ) (hj : j < 17),
      wide4.val[j]'(by rw [array17_len]; exact hj) =
        if j = 16 then q_chi2 else if j = 15 then q_lam2 else if j = 14 then q_chi1
        else if j = 13 then q_lam1 else Quintic.ZERO := by
    intro j hj
    dsimp only [wide4, wide3, wide2, wide1]
    simp only [Aeneas.Std.Array.set_val_eq]
    by_cases h16 : j = 16
    · subst h16; simp
    · rw [ite_eq_right h16, List.getElem_set_ne (by change 16 ≠ j; omega) _]
      by_cases h15 : j = 15
      · subst h15; simp
      · rw [ite_eq_right h15, List.getElem_set_ne (by change 15 ≠ j; omega) _]
        by_cases h14 : j = 14
        · subst h14; simp
        · rw [ite_eq_right h14, List.getElem_set_ne (by change 14 ≠ j; omega) _]
          by_cases h13 : j = 13
          · subst h13; simp
          · rw [ite_eq_right h13, List.getElem_set_ne (by change 13 ≠ j; omega) _]
            exact array_repeat_get Quintic.ZERO j _
  have hw4_13 : Array.index_usize wide4 13#usize = Result.ok q_lam1 := by
    rw [array_index_ok' wide4 13#usize (by rw [array17_len]; decide)]; exact congrArg Result.ok (hw4_val 13 (by decide))
  have hw4_14 : Array.index_usize wide4 14#usize = Result.ok q_chi1 := by
    rw [array_index_ok' wide4 14#usize (by rw [array17_len]; decide)]; exact congrArg Result.ok (hw4_val 14 (by decide))
  have hw4_15 : Array.index_usize wide4 15#usize = Result.ok q_lam2 := by
    rw [array_index_ok' wide4 15#usize (by rw [array17_len]; decide)]; exact congrArg Result.ok (hw4_val 15 (by decide))
  have hw4_16 : Array.index_usize wide4 16#usize = Result.ok q_chi2 := by
    rw [array_index_ok' wide4 16#usize (by rw [array17_len]; decide)]; exact congrArg Result.ok (hw4_val 16 (by decide))
  -- 139-link NK copy helpers + padding + S2 coefficients + commit_c2_f5
  obtain ⟨h1_act, eh1_act, hh1_act_s⟩ := build_copy_helper_f5w24_nk_refines
    s (V2.Sound.IOP.Payment.base (realTraceNK t x)) noised.state htr_ref
    pub.transition.live_snapshot.next_pair_index happ
    q_lam1 q_chi1 clam1 cchi1
  obtain ⟨h2_act, eh2_act, hh2_act_s⟩ := build_copy_helper_f5w24_nk_refines
    s (V2.Sound.IOP.Payment.base (realTraceNK t x)) noised.state htr_ref
    pub.transition.live_snapshot.next_pair_index happ
    q_lam2 q_chi2 clam2 cchi2
  obtain ⟨h1_rows, eh1_pad, hh1_rs⟩ := add_padding_refines h1_act h1_pad_rows (fun r hr => (hh1_act_s r hr).1) hh1_p
  obtain ⟨h2_rows, eh2_pad, hh2_rs⟩ := add_padding_refines h2_act h2_pad_rows (fun r hr => (hh2_act_s r hr).1) hh2_p
  have hh1_rc : ∀ j : Fin 1024, CanonF (h1_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    (hh1_rs j.val j.isLt).1
  have hh2_rc : ∀ j : Fin 1024, CanonF (h2_rows.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j =>
    (hh2_rs j.val j.isLt).1
  have hrust_act : ∀ r : Fin 1024,
      absF (h1_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
        rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (absF q_lam1, absF q_chi1) r.val +
          absF (h1_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) ∧
      absF (h2_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) =
        rustHelperRowNK s (V2.Sound.IOP.Payment.base (realTraceNK t x)) (absF q_lam2, absF q_chi2) r.val +
          absF (h2_pad_rows.val[r.val]'(by rw [array1024_len]; exact r.isLt)) := fun r =>
    ⟨(hh1_rs r.val r.isLt).2.trans (by rw [(hh1_act_s r.val r.isLt).2]),
     (hh2_rs r.val r.isLt).2.trans (by rw [(hh2_act_s r.val r.isLt).2])⟩
  obtain ⟨a1, ha1_ok, ha1_spec⟩ := variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy h1_rows
  obtain ⟨a2, ha2_ok, ha2_spec⟩ := variant_coefficients_s2_refines Quintic.Insts.CoreMarkerCopy h2_rows
  have ha1_c : ∀ j : Fin 1024, CanonF (a1.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j => by
    rw [ha1_spec j]; exact hh1_rc (V2.Sound.IOP.Payment.swapDigits j)
  have ha2_c : ∀ j : Fin 1024, CanonF (a2.val[j.val]'(by rw [array1024_len]; exact j.isLt)) := fun j => by
    rw [ha2_spec j]; exact hh2_rc (V2.Sound.IOP.Payment.swapDigits j)
  obtain ⟨c2_tree, hc2_ok, hc2_comm⟩ := commit_c2_f5_refines inst hash O hO htr htrunc hrev hrev8 shared1024 hsh1024
    a1 a2 (fun j => limbs_of_canonF _ (ha1_c j)) (fun j => limbs_of_canonF _ (ha2_c j)) c2_salt_seed
  let c2_root := fullMerkleLayer O (c2LeafDigest O c2_salt_seed (c2Col10 a1 a2)) 21 0
  have hc2_root : f5w24_prover.PrunedArityTree.root c2_tree = Result.ok c2_root :=
    tree_root_refines O _ c2_tree hc2_comm
  -- Row 4: absorb c2_root → wide[12]
  obtain ⟨r4v, hr4_ok, hr4_b⟩ := encode_record_f5_refines 4#u8 1#u8 32#usize (Array.to_slice c2_root)
    row_shape_4 (by rw [Array.val_to_slice, c2_root.property]) (by decide) (usize_max_ge_big 37 (by decide))
  have hr4_len : r4v.val.length = 37 := by
    have hbl : (ProverRefine2.bytes r4v.val).length = r4v.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hr4_b]; simp [le32, Array.val_to_slice, c2_root.property, ProverRefine2.bytes]
  obtain ⟨sem6, hsem6_ext, hsem6_v⟩ := vec_extend_u8 sem5 (alloc.vec.Vec.deref r4v) (by rw [vec_deref_val', hr4_len, hsem5_len]; decide)
  obtain ⟨q_w12, hw12_ok, cw12, _⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 4#u8 (Array.to_slice c2_root) st4 sem5 r4v hr4_ok sem6 hsem6_ext
  let st5 := O (octets (value (O (octets (value st4) ++ [0, (160 + (4#u8).val).toUInt8] ++ ProverRefine2.bytes r4v.val))) ++ [2])
  have hsem6_len : sem6.val.length = 89 := by
    rw [hsem6_v, List.length_append, vec_deref_val', hr4_len, hsem5_len]
  obtain ⟨wide5, hup_w5, hw5_v⟩ := array_update_ok' wide4 12#usize q_w12 (by rw [array17_len]; decide)
  have hw5_11 : ∀ j : Fin 17, 11 ≤ j.val → CanonF (wide5.val[j.val]'(by rw [array17_len]; exact j.isLt)) := fun j _ => by
    by_cases h12 : j.val = 12
    · have : wide5.val[j.val]'(by rw [array17_len]; exact j.isLt) = q_w12 := by simp [hw5_v, h12]
      rw [this]; exact cw12
    · have : wide5.val[j.val]'(by rw [array17_len]; exact j.isLt) = wide4.val[j.val]'(by rw [array17_len]; exact j.isLt) := by
        simp only [hw5_v]; exact List.getElem_set_ne (by change 12 ≠ j.val; omega) _
      rw [this, hw4_val j.val j.isLt]
      split_ifs <;> [exact cchi2; exact clam2; exact cchi1; exact clam1; exact quintic_zero_canon]
  -- Rows 5..15: empty_rows → wide[0..11)
  obtain ⟨sem7, wide6, hempty_ok, hsem7_len, _, hw6_c, _, _⟩ :=
    empty_rows_exact_refines inst hash O hO.digest st5 sem6 (by rw [hsem6_len]; decide) wide5 hw5_11
  let st6 := (emptyRowsTrace O st5 11).1
  have hsem7_l : sem7.val.length = 144 := by rw [hsem7_len, hsem6_len]
  -- Row 16: cube_sum_f d_coeffs → mask_sum, absorb → wide[11]
  obtain ⟨mask_sum, hms_ok, cms, ams⟩ := cube_sum_f_refines d_coeffs hd_c
  obtain ⟨ms_bytes, hmsb_ok, _⟩ := f_to_le_bytes mask_sum
  obtain ⟨r16v, hr16_ok, hr16_b⟩ := encode_record_f5_refines 16#u8 2#u8 20#usize (Array.to_slice ms_bytes)
    row_shape_16 (by rw [Array.val_to_slice, ms_bytes.property]) (by decide) (usize_max_ge_big 25 (by decide))
  have hr16_len : r16v.val.length = 25 := by
    have hbl : (ProverRefine2.bytes r16v.val).length = r16v.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hr16_b]; simp [le32, Array.val_to_slice, ms_bytes.property, ProverRefine2.bytes]
  obtain ⟨sem8, hsem8_ext, hsem8_v⟩ := vec_extend_u8 sem7 (alloc.vec.Vec.deref r16v) (by rw [vec_deref_val', hr16_len, hsem7_l]; decide)
  obtain ⟨q_w11, hw11_ok, cw11, _⟩ := commit_helpers_absorb_sample_refines inst hash O hO.digest 16#u8 (Array.to_slice ms_bytes) st6 sem7 r16v hr16_ok sem8 hsem8_ext
  let st7 := O (octets (value (O (octets (value st6) ++ [0, (160 + (16#u8).val).toUInt8] ++ ProverRefine2.bytes r16v.val))) ++ [2])
  have hsem8_len : sem8.val.length = 169 := by
    rw [hsem8_v, List.length_append, vec_deref_val', hr16_len, hsem7_l]
  obtain ⟨wide7, hup_w7, hw7_v⟩ := array_update_ok' wide6 11#usize q_w11 (by rw [array17_len]; decide)
  have hw7_c : ∀ j : Fin 17, CanonF (wide7.val[j.val]'(by rw [array17_len]; exact j.isLt)) := fun j => by
    by_cases h11 : j.val = 11
    · have : wide7.val[j.val]'(by rw [array17_len]; exact j.isLt) = q_w11 := by simp [hw7_v, h11]
      rw [this]; exact cw11
    · have : wide7.val[j.val]'(by rw [array17_len]; exact j.isLt) = wide6.val[j.val]'(by rw [array17_len]; exact j.isLt) := by
        simp only [hw7_v]; exact List.getElem_set_ne (Ne.symm h11) _
      rw [this]; exact hw6_c j
  -- Rows 17..26: prove_sumcheck_f5
  let cols : f5w24_prover.ColumnsRef := { base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }
  have hcols_c : ColumnsRefCanon cols := ⟨hbase_r, hh1_rc, hh2_rc, hd_r⟩
  let wf : Fin 17 → F := fun j => absF (wide7.val[j.val]'(by rw [array17_len]; exact j.isLt))
  let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
  have hbr_ok : ∀ {α : Type} (v : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) v) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue v) := fun _ => rfl
  have hm13 : Array.index_mut_usize wide0 13#usize =
      Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set wide0 13#usize v) := by
    rw [array_index_mut_ok' wide0 13#usize (by rw [array17_len]; decide)]
    exact congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set wide0 13#usize v)) (array_repeat_get Quintic.ZERO 13 _)
  have hm14 : Array.index_mut_usize wide1 14#usize =
      Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set wide1 14#usize v) := by
    rw [array_index_mut_ok' wide1 14#usize (by rw [array17_len]; decide)]
    refine congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set wide1 14#usize v)) ?_
    dsimp only [wide1]; simp only [Aeneas.Std.Array.set_val_eq]
    rw [List.getElem_set_ne (by decide) _]; exact array_repeat_get Quintic.ZERO 14 _
  have hm15 : Array.index_mut_usize wide2 15#usize =
      Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set wide2 15#usize v) := by
    rw [array_index_mut_ok' wide2 15#usize (by rw [array17_len]; decide)]
    refine congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set wide2 15#usize v)) ?_
    dsimp only [wide2, wide1]; simp only [Aeneas.Std.Array.set_val_eq]
    rw [List.getElem_set_ne (by decide) _, List.getElem_set_ne (by decide) _]; exact array_repeat_get Quintic.ZERO 15 _
  have hm16 : Array.index_mut_usize wide3 16#usize =
      Result.ok (Quintic.ZERO, fun v => Aeneas.Std.Array.set wide3 16#usize v) := by
    rw [array_index_mut_ok' wide3 16#usize (by rw [array17_len]; decide)]
    refine congrArg (fun x => Result.ok (x, fun v => Aeneas.Std.Array.set wide3 16#usize v)) ?_
    dsimp only [wide3, wide2, wide1]; simp only [Aeneas.Std.Array.set_val_eq]
    rw [List.getElem_set_ne (by decide) _, List.getElem_set_ne (by decide) _, List.getElem_set_ne (by decide) _]
    exact array_repeat_get Quintic.ZERO 16 _
  have hlam1_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 0#u8 empty_sl st0 sem1 =
      Result.ok (core.result.Result.Ok q_lam1, st1, sem2) := by
    rw [hlam1_ok, hst1_eq]
  have hchi1_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 1#u8 empty_sl st1 sem2 =
      Result.ok (core.result.Result.Ok q_chi1, st2, sem3) := by
    rw [hchi1_ok, hst2_eq]
  have hlam2_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 2#u8 empty_sl st2 sem3 =
      Result.ok (core.result.Result.Ok q_lam2, st3, sem4) := by
    rw [hlam2_ok, hst3_eq]
  have hchi2_ok' : f5w24_prover.commit_helpers.absorb_sample inst hash 3#u8 empty_sl st3 sem4 =
      Result.ok (core.result.Result.Ok q_chi2, st4, sem5) := by
    rw [hchi2_ok, hst4_eq]
  have hbase_r_lt : ∀ col ∈ base_rows.val, ∀ m ∈ col.val, m.val < 2147483648 := by
    intro col hcol m hm
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hcm := hbase_r ⟨l, by rw [base_rows.property] at hl; exact hl⟩
      ⟨j, by rw [(base_rows.val[l]'hl).property] at hj; exact hj⟩
    unfold CanonM31 at hcm; exact Nat.lt_trans hcm (by decide)
  have hbase_c_lt : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648 := by
    intro col hcol m hm
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hcm := hbase_c ⟨l, by rw [base_coeffs.property] at hl; exact hl⟩
      ⟨j, by rw [(base_coeffs.val[l]'hl).property] at hj; exact hj⟩
    unfold CanonM31 at hcm; exact Nat.lt_trans hcm (by decide)
  have hpc_pin9_eq : ∀ h1 h2 d a,
      AspisV2ProverPin8.f5w24_prover.point_claims_f5 { base := base_rows, h1 := h1, h2 := h2, d := d } a =
        f5w24_prover.point_claims_f5 { base := base_rows, h1 := h1, h2 := h2, d := d } a :=
    fun h1 h2 d a => Pin9ProverHelpers.point_claims_f5_eq_of_base_canon { base := base_rows, h1 := h1, h2 := h2, d := d } a hbase_r_lt
  have hcp_pin9_eq : ∀ h1 h2 d a cl,
      AspisV2ProverPin8.f5w24_prover.claim_payload base_coeffs h1 h2 d a cl =
        f5w24_prover.claim_payload base_coeffs h1 h2 d a cl :=
    fun h1 h2 d a cl => Pin9ProverHelpers.claim_payload_eq_of_base_canon base_coeffs h1 h2 d a cl hbase_c_lt
  have hsum_call : AspisV2ProverPin8.beforeSumNK inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Result.ok (core.result.Result.Ok ⟨cols, d_coeffs, wide7⟩) := by
    unfold AspisV2ProverPin8.beforeSumNK
    simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,
      eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
      eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add,
      eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_to_le_bytes,
      eq_f5w24_format_SEMANTIC_BYTES, eq_f5w24_format_encode_record_f5,
      eq_f5w24_prover_PrunedArityTree_root, eq_f5w24_prover_add_padding,
      hcp_pin9_eq, eq_f5w24_prover_commit_c2_f5,
      eq_f5w24_prover_commit_helpers_absorb_sample,
      eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,
      eq_f5w24_prover_commit_helpers_empty_rows, eq_f5w24_prover_cube_sum_f,
      eq_f5w24_prover_mask_at, hpc_pin9_eq,
      eq_f5w24_verify_sample_ood_f_simul, eq_r1_wire_DOMAIN, eq_transport_Variant_coefficients]
    refine bind_step hc1_root ?_
    refine bind_step semantic_bytes_eq ?_
    refine lift_step ?_
    refine bind_step hsem1_ext ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine lift_step ?_
    refine bind_step hst0_dig ?_
    refine lift_step ?_
    refine bind_step hlam1_ok' ?_
    refine bind_step (hbr_ok q_lam1) ?_
    refine bind_step hm13 ?_
    refine lift_step ?_
    refine bind_step hchi1_ok' ?_
    refine bind_step (hbr_ok q_chi1) ?_
    refine bind_step hm14 ?_
    refine lift_step ?_
    refine bind_step hlam2_ok' ?_
    refine bind_step (hbr_ok q_lam2) ?_
    refine bind_step hm15 ?_
    refine lift_step ?_
    refine bind_step hchi2_ok' ?_
    refine bind_step (hbr_ok q_chi2) ?_
    refine bind_step hm16 ?_
    cases hpay : pub.payment <;> (
      rw [hpay] at hvar
      rw [hvar] at eh1_act eh2_act
      refine bind_step hw4_13 ?_
      refine bind_step hw4_14 ?_
      refine bind_step eh1_act ?_
      refine bind_step eh1_pad ?_
      refine bind_step (hdrop h1_pad_rows) ?_
      refine bind_step hw4_15 ?_
      refine bind_step hw4_16 ?_
      refine bind_step eh2_act ?_
      refine bind_step eh2_pad ?_
      refine bind_step (hdrop h2_pad_rows) ?_
      refine bind_step (hdrop noised) ?_
      refine bind_step ha1_ok ?_
      refine bind_step ha2_ok ?_
      refine bind_step hc2_ok ?_
      refine bind_step (hbr_ok c2_tree) ?_
      refine bind_step hc2_root ?_
      refine lift_step ?_
      refine bind_step hw12_ok ?_
      refine bind_step (hbr_ok q_w12) ?_
      refine bind_step hup_w5 ?_
      refine bind_step hempty_ok ?_
      refine bind_step (hbr_ok ()) ?_
      refine bind_step hms_ok ?_
      refine bind_step hmsb_ok ?_
      refine lift_step ?_
      refine bind_step hw11_ok ?_
      refine bind_step (hbr_ok q_w11) ?_
      refine bind_step hup_w7 ?_
      rfl)
  obtain ⟨hsum0, hdeg27⟩ := hsum_zero.at_call hsum_call
  have hinit_sc : absF mask_sum = ∑ a ∈ Finset.range 1024,
      sumcheckIntegrand cols df termFn wf (fun c : Fin 10 => if a.testBit (9 - c.val) then 1 else 0) := by
    rw [ams, cubeSumF_eq_sum_maskEval df]
    unfold sumcheckIntegrand
    rw [Finset.sum_add_distrib]
    have hmul0 : ∑ a ∈ Finset.range 1024,
        wf 11 * termFn (fun p l => mleEval (colsEval cols l)
          (let x0 : Fin 10 → F := fun c => if a.testBit (9 - c.val) then 1 else 0
           if p.val = 0 then x0 else if p.val = 1 then succPointF x0 else xor12PointF x0))
          (fun c => if a.testBit (9 - c.val) then 1 else 0) wf = 0 := by
      rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ hsum0
    exact (add_zero _).symm.trans (congrArg _ hmul0.symm)
  obtain ⟨alpha, final_val, sem9, hsc_ok, hα_c, hα_v, hfv_c, hfv_v, hsem9_b⟩ :=
    prove_sumcheck_f5_nk_refines inst hash O hO.digest hclr st7 sem8 (by rw [hsem8_len]; decide)
      mask_sum cms cols hcols_c pub termFn hterm wide7 hw7_c d_coeffs hd_c hdeg27 hinit_sc
  let st8 := (sumcheckTrace O cols df termFn wf st7 10 le_rfl).1
  have hsem9_len : sem9.val.length = 5619 := by
    have hbl : (ProverRefine2.bytes sem9.val).length = sem9.val.length := by simp [ProverRefine2.bytes]
    have hbl8 : (ProverRefine2.bytes sem8.val).length = sem8.val.length := by simp [ProverRefine2.bytes]
    have htr_len := sumcheckTrace_bytes_length O cols df termFn wf st7 10 le_rfl
    have hlen_app : (ProverRefine2.bytes sem8.val ++ (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.1).length =
        (ProverRefine2.bytes sem8.val).length + (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.1.length :=
      List.length_append
    rw [← hbl, hsem9_b, hlen_app, hbl8, hsem8_len, htr_len]
  -- point_claims_f5 + terminal_f5w24 + mask_at + equality discharge
  obtain ⟨claims, hcl_ok, hcl_c, hcl_v⟩ := point_claims_f5_refines cols hcols_c alpha hα_c
  obtain ⟨tval, htval_ok, ctval, atval⟩ := hterm claims alpha wide7 hcl_c hα_c hw7_c
  obtain ⟨q4, hq4_ok, cq4, aq4⟩ := mask_at_refines d_coeffs alpha hd_c hα_c
  have hgw11 := array_index_ok' wide7 11#usize (by rw [array17_len]; decide)
  obtain ⟨q6, hq6_ok, cq6, aq6⟩ := f_mul (wide7.val[11]'(by rw [array17_len]; decide)) tval (hw7_c ⟨11, by decide⟩) ctval
  obtain ⟨q7, hq7_ok, cq7, aq7⟩ := f_add q4 q6 cq4 cq6
  have hfv_eq_q7 : absF final_val = absF q7 := by
    have hα_eq : (fun i : Fin 10 => absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))) =
        (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.2 := funext hα_v
    have hcl_eq : (fun (p : Fin 3) (l : Fin 30) =>
        absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by
          rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt))) =
        (fun (p : Fin 3) (l : Fin 30) => mleEval (colsEval cols l)
          (if p.val = 0 then (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.2
           else if p.val = 1 then succPointF (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.2
           else xor12PointF (sumcheckTrace O cols df termFn wf st7 10 le_rfl).2.2)) := by
      funext p l; rw [hcl_v p l, hα_eq]
    rw [hfv_v, aq7, aq4, aq6, atval]
    unfold sumcheckIntegrand
    rw [hα_eq, hcl_eq]
    rfl
  have hne_fv : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic final_val q7 = Result.ok false := by
    rw [quintic_ne_refines final_val q7 hfv_c cq7, hfv_eq_q7]; simp
  -- Row 27: claim_payload + encode_record_f5 27
  obtain ⟨pay27, hpay27_ok, hpay27_len, _⟩ := claim_payload_refines base_coeffs a1 a2 d_coeffs hbase_c ha1_c ha2_c hd_c alpha hα_c claims hcl_c
  obtain ⟨r27_rec, hr27_ok, hr27_b⟩ := encode_record_f5_refines 27#u8 3#u8 2400#usize (alloc.vec.Vec.deref pay27)
    row_shape_27 (by simpa [alloc.vec.Vec.deref] using hpay27_len) (by decide) (usize_max_ge_big 2405 (by decide))
  have hr27_len : r27_rec.val.length = 2405 := by
    have hbl : (ProverRefine2.bytes r27_rec.val).length = r27_rec.val.length := by simp [ProverRefine2.bytes]
    rw [← hbl, hr27_b]; simp [le32, alloc.vec.Vec.deref, hpay27_len, ProverRefine2.bytes]
  -- Direct step-by-step reduction of AspisV2ProverPin8.f5w24_prover.commit_helpers (zero rw on nested matches!)
  have hmap_ok : core.result.Result.map_err
      (f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError inst)
      (core.result.Result.Ok tval) () = Result.ok (core.result.Result.Ok tval) := rfl
  have hprefix_pair : AspisV2ProverPin8.f5w24_prover.commit_helpers inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Std.bind (sample_ood_f_simul inst st8 (alloc.vec.Vec.deref r27_rec) hash) (fun o =>
        match o with
        | none => Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected)
        | some x =>
          let (a4, state31) := x
          Std.bind (Array.index_usize a4 0#usize) fun z0 =>
          Std.bind (Array.index_usize a4 1#usize) fun z1 =>
          Std.bind (Array.index_usize a4 2#usize) fun z2 =>
          let s14 := alloc.vec.Vec.deref r27_rec
          Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem9 s14) fun sem_bytes10 =>
          AspisV2ProverPin8.f5w24_prover.prove_opening inst pub hash true shared1024 shared256
            c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
            c2_tree a1 a2 sem_bytes10 state31 alpha z0 z1 z2) ∧
      AspisV2ProverPin8.beforeOpeningNK inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Std.bind (sample_ood_f_simul inst st8 (alloc.vec.Vec.deref r27_rec) hash) (fun o =>
        match o with
        | none => Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected)
        | some x =>
          let (a4, state31) := x
          Std.bind (Array.index_usize a4 0#usize) fun z0 =>
          Std.bind (Array.index_usize a4 1#usize) fun z1 =>
          Std.bind (Array.index_usize a4 2#usize) fun z2 =>
          let s14 := alloc.vec.Vec.deref r27_rec
          Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem9 s14) fun sem_bytes10 =>
          Result.ok (core.result.Result.Ok (⟨c2_tree, a1, a2, sem_bytes10, state31, alpha, z0, z1, z2⟩ : OpeningIn))) := by
    constructor
    case' left => unfold AspisV2ProverPin8.f5w24_prover.commit_helpers
    case' right => unfold AspisV2ProverPin8.beforeOpeningNK
    all_goals simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic,
      eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
      eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add,
      eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_to_le_bytes,
      eq_f5w24_format_SEMANTIC_BYTES, eq_f5w24_format_encode_record_f5,
      eq_f5w24_prover_PrunedArityTree_root, eq_f5w24_prover_add_padding,
      hcp_pin9_eq, eq_f5w24_prover_commit_c2_f5,
      eq_f5w24_prover_commit_helpers_absorb_sample,
      eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError,
      eq_f5w24_prover_commit_helpers_empty_rows, eq_f5w24_prover_cube_sum_f,
      eq_f5w24_prover_mask_at, hpc_pin9_eq,
      eq_f5w24_verify_sample_ood_f_simul, eq_r1_wire_DOMAIN, eq_transport_Variant_coefficients]
    all_goals
      refine bind_step hc1_root ?_
      refine bind_step semantic_bytes_eq ?_
      refine lift_step ?_
      refine bind_step hsem1_ext ?_
      refine lift_step ?_
      refine lift_step ?_
      refine lift_step ?_
      refine lift_step ?_
      refine lift_step ?_
      refine lift_step ?_
      refine bind_step hst0_dig ?_
      refine lift_step ?_
      refine bind_step hlam1_ok' ?_
      refine bind_step (hbr_ok q_lam1) ?_
      refine bind_step hm13 ?_
      refine lift_step ?_
      refine bind_step hchi1_ok' ?_
      refine bind_step (hbr_ok q_chi1) ?_
      refine bind_step hm14 ?_
      refine lift_step ?_
      refine bind_step hlam2_ok' ?_
      refine bind_step (hbr_ok q_lam2) ?_
      refine bind_step hm15 ?_
      refine lift_step ?_
      refine bind_step hchi2_ok' ?_
      refine bind_step (hbr_ok q_chi2) ?_
      refine bind_step hm16 ?_
      cases hpay : pub.payment <;> (
        rw [hpay] at hvar
        rw [hvar] at eh1_act eh2_act
        refine bind_step hw4_13 ?_
        refine bind_step hw4_14 ?_
        refine bind_step eh1_act ?_
        refine bind_step eh1_pad ?_
        refine bind_step (hdrop h1_pad_rows) ?_
        refine bind_step hw4_15 ?_
        refine bind_step hw4_16 ?_
        refine bind_step eh2_act ?_
        refine bind_step eh2_pad ?_
        refine bind_step (hdrop h2_pad_rows) ?_
        refine bind_step (hdrop noised) ?_
        refine bind_step ha1_ok ?_
        refine bind_step ha2_ok ?_
        refine bind_step hc2_ok ?_
        refine bind_step (hbr_ok c2_tree) ?_
        refine bind_step hc2_root ?_
        refine lift_step ?_
        refine bind_step hw12_ok ?_
        refine bind_step (hbr_ok q_w12) ?_
        refine bind_step hup_w5 ?_
        refine bind_step hempty_ok ?_
        refine bind_step (hbr_ok ()) ?_
        refine bind_step hms_ok ?_
        refine bind_step hmsb_ok ?_
        refine lift_step ?_
        refine bind_step hw11_ok ?_
        refine bind_step (hbr_ok q_w11) ?_
        refine bind_step hup_w7 ?_
        refine bind_step hsc_ok ?_
        refine bind_step (hbr_ok (alpha, final_val)) ?_
        refine bind_step hcl_ok ?_
        refine bind_step (hdrop cols) ?_
        refine bind_step htval_ok ?_
        refine bind_step hmap_ok ?_
        refine bind_step (hbr_ok tval) ?_
        refine bind_step hq4_ok ?_
        refine bind_step hgw11 ?_
        refine bind_step hq6_ok ?_
        refine bind_step hq7_ok ?_
        refine bind_step hne_fv ?_
        refine bind_step hpay27_ok ?_
        refine bind_step hr27_ok ?_
        refine bind_step (hbr_ok r27_rec) ?_
        rfl)
  obtain ⟨hprefix_eq, hopening_eq⟩ := hprefix_pair
  -- Analyze sample_ood_f_simul result using sample_ood_f_simul_refines
  have hget_idx : ∀ {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := fun _ _ _ _ _ h => by subst h; rfl
  have ha1_spec' : ∀ j : Fin 1024, a1.val[j.val]'(by rw [array1024_len]; exact j.isLt) =
      h1_rows.val[tauRowNat j.val]'(by rw [array1024_len]; exact tauRowNat_lt j.val j.isLt) := fun j =>
    (ha1_spec j).trans (hget_idx h1_rows.val _ _ (tauRowNat_eq_swapDigits j).symm)
  have ha2_spec' : ∀ j : Fin 1024, a2.val[j.val]'(by rw [array1024_len]; exact j.isLt) =
      h2_rows.val[tauRowNat j.val]'(by rw [array1024_len]; exact tauRowNat_lt j.val j.isLt) := fun j =>
    (ha2_spec j).trans (hget_idx h2_rows.val _ _ (tauRowNat_eq_swapDigits j).symm)
  refine ⟨⟨c2_tree, a1, a2, h1_rows, h2_rows, wide7, st8, sem9, r27_rec, alpha⟩,
    hh1_rc, hh2_rc, ha1_c, ha2_c, ha1_spec', ha2_spec', ?_, hc2_comm, hα_c, hsem9_len, hr27_len, ?_⟩
  · intro r; rw [← halam1_eq, ← hachi1_eq, ← halam2_eq, ← hachi2_eq]; exact hrust_act r
  · have hood := sample_ood_f_simul_refines inst hash O hO.digest hopt st8 (alloc.vec.Vec.deref r27_rec)
    dsimp only at hood
    rcases hood with ⟨_, hnone⟩ | ⟨z0, a0, ⟨_, _, _, _, hpt0⟩, hrest1⟩
    · exact Or.inl ⟨hnone, by rw [hprefix_eq, hnone, bind_ok]⟩
    · rcases hrest1 with ⟨_, hnone⟩ | ⟨z1, a1_c, ⟨_, _, _, _, hpt1⟩, hrest2⟩
      · exact Or.inl ⟨hnone, by rw [hprefix_eq, hnone, bind_ok]⟩
      · rcases hrest2 with ⟨_, hnone⟩ | ⟨z2, a2_c, ⟨_, _, _, _, hpt2⟩, hres_eq⟩
        · exact Or.inl ⟨hnone, by rw [hprefix_eq, hnone, bind_ok]⟩
        · by_cases hdist : distinctCirclePts z0 z1 z2
          · rw [ite_eq_left hdist] at hres_eq
            obtain ⟨sem10, hsem10_ext, hsem10_v⟩ := vec_extend_u8 sem9 (alloc.vec.Vec.deref r27_rec)
              (by rw [vec_deref_val', hr27_len, hsem9_len]; decide)
            refine Or.inr ⟨⟨z0, z1, z2, O (oodStateKey (O (oodRow27Key st8 (alloc.vec.Vec.deref r27_rec))) a0 a1_c a2_c),
              sem10⟩, hres_eq, hpt0.1, hpt0.2.1, hpt1.1, hpt1.2.1, hpt2.1, hpt2.2.1,
              ⟨_, _, _, hpt0, hpt1, hpt2⟩, ?_, ?_, ?_, ⟨a0, a1_c, a2_c, rfl⟩, ?_⟩
            · rw [hopening_eq, hres_eq, bind_ok]
              dsimp only
              refine bind_step (rfl : Array.index_usize _ 0#usize = Result.ok z0) ?_
              refine bind_step (rfl : Array.index_usize _ 1#usize = Result.ok z1) ?_
              refine bind_step (rfl : Array.index_usize _ 2#usize = Result.ok z2) ?_
              refine bind_step hsem10_ext ?_
              rfl
            · rw [hsem10_v, List.length_append, vec_deref_val', hr27_len, hsem9_len]
            · rw [hsem10_v, bytes_append, vec_deref_val']
            · rw [hprefix_eq, hres_eq, bind_ok]
              dsimp only
              refine bind_step (rfl : Array.index_usize _ 0#usize = Result.ok z0) ?_
              refine bind_step (rfl : Array.index_usize _ 1#usize = Result.ok z1) ?_
              refine bind_step (rfl : Array.index_usize _ 2#usize = Result.ok z2) ?_
              refine bind_step hsem10_ext ?_
              rfl
          · rw [ite_eq_right hdist] at hres_eq
            exact Or.inl ⟨hres_eq, by rw [hprefix_eq, hres_eq, bind_ok]⟩

#print axioms semInitStateNK
#print axioms commit_helpers_nk_refines_to_prove_opening

end V2.NKWallet.Arith
