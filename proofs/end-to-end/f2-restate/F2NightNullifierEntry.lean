import F2NightNullifier
import R2LInhab3Nullifier
import G37Poseidon

/-! Canonical-word agreement with the extracted client entry point, using
its existing length-16 iterator row and the numeric permutation bridge. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisE2E.PoolPoseidonBridge AspisE2E.PoseidonBridge
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.F2Fac (wordsOf)
open AspisV8R15.ExactTowerBase (M31Exact)
open PTOP.R2L.Inhab2 (DigCanon nulS0 nulS1 nulS2)
open PTOP.R2L.Inhab3 (StdChunks16 pool_v1_nullifier_spec3)
open R0P (absorb spongeInit poseidonPermutation digestOf)

attribute [local irreducible] R0P.poseidonPermutation

private theorem word_at (d : Digest12) (i : Fin 8) :
    d[i.val]! = d.val[i.val]'(by simp) := by
  rw [Array.getElem!_Nat_eq, getElem!_pos]

private theorem canon_iff (d : Digest12) : DigCanon d ↔ CanonicalWords11 d := by
  constructor
  · intro h x hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    have hj8 : j < 8 := by simpa using hj
    have hc := h j hj8
    rw [word_at d ⟨j, hj8⟩] at hc
    simpa [← he, Canon] using hc
  · intro h j hj
    rw [word_at d ⟨j, hj⟩]
    exact h _ (List.getElem_mem (by simpa using hj))

private theorem firstInput_cast (nk : Digest12) :
    (fun i : Fin 16 => ((if i.val < 8 then (nk[i.val]!).val else nulS0 i.val : Nat) : M31Exact)) =
      absorb (spongeInit 0x4153_0002 16) (absDigest nk) := by
  funext i
  by_cases hi : i.val < 8
  · have h8 : i ≠ 8 := by intro h; have := congrArg Fin.val h; change i.val = 8 at this; omega
    have h9 : i ≠ 9 := by intro h; have := congrArg Fin.val h; change i.val = 9 at this; omega
    simp only [hi, ite_true, absorb, dite_eq_left hi, spongeInit, h8, h9, ite_false, zero_add]
    rw [word_at nk ⟨i.val, hi⟩]
    rfl
  · simp only [hi, ite_false, absorb, dite_eq_right hi, nulS0, spongeInit]
    have h8 : i.val = 8 ↔ i = 8 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h9 : i.val = 9 ↔ i = 9 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [h8, h9]
    split <;> first | rfl | (split <;> rfl)

private theorem firstAnswer_cast (nk : Digest12) :
    (fun i : Fin 16 => (nulS1 nk i.val : M31Exact)) =
      poseidonPermutation (absorb (spongeInit 0x4153_0002 16) (absDigest nk)) := by
  funext i
  unfold nulS1
  rw [AspisRefine.G37.permModel29_cast_eq, firstInput_cast]

private theorem secondInput_cast (nk salt : Digest12) :
    (fun i : Fin 16 =>
      ((if i.val < 8 then nulS1 nk i.val + (salt[i.val]!).val else nulS1 nk i.val : Nat) : M31Exact)) =
      absorb (poseidonPermutation (absorb (spongeInit 0x4153_0002 16) (absDigest nk)))
        (absDigest salt) := by
  rw [← firstAnswer_cast nk]
  funext i
  by_cases hi : i.val < 8
  · simp only [hi, ite_true, Nat.cast_add, absorb]
    rw [word_at salt ⟨i.val, hi⟩]
    rfl
  · simp only [hi, ite_false, absorb, _root_.dite_false]

theorem poolNullifier_counted_words (chunks : StdChunks16)
    (nk salt : Digest12) (hnk : CanonicalWords11 nk) (hs : CanonicalWords11 salt) :
    ∃ nf,
      ProverAspis.aspis_statement.pool_v1.format.pool_v1_nullifier nk salt = .ok nf ∧
      CanonicalWords11 nf ∧
      run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) = absDigest nf ∧
      wordsOf (run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt))) = nf := by
  obtain ⟨nf, hEntry, hVal⟩ :=
    pool_v1_nullifier_spec3 platformWord_holds chunks nk salt
      ((canon_iff nk).mpr hnk) ((canon_iff salt).mpr hs)
  have hCanon := (canon_iff nf).mp (fun i hi => (hVal i hi).2)
  have hr : run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) =
      absDigest nf := by
    rw [nullifierHashQ_run]
    funext i
    change poseidonPermutation _ ⟨i.val, by omega⟩ = (m31ToExact (nf.val[i.val]'(by simp)))
    have hWord := (hVal i.val i.isLt).1
    rw [word_at nf i] at hWord
    unfold m31ToExact
    rw [hWord, nulS2]
    have he := AspisRefine.G37.permModel29_cast_eq
      (fun j => if j < 8 then nulS1 nk j + (salt[j]!).val else nulS1 nk j)
      (⟨i.val, by omega⟩ : Fin 16)
    rw [secondInput_cast nk salt] at he
    exact he.symm
  exact ⟨nf, hEntry, hCanon, hr, by rw [hr, wordsOf_absDigest nf hCanon]⟩

/-- Match the emitted client wrapper's words with the successful Pool
sponge execution and its ordered width-16 inputs. -/
theorem poolNullifier_entry_trace (chunks : StdChunks16)
    (view : FieldView2) (proj : FieldProjection2 view)
    (nk salt nf : Digest12) (input : Slice U32) (hInput : input.val = nk.val ++ salt.val)
    (hnk : CanonicalWords11 nk) (hs : CanonicalWords11 salt)
    (h : AspisX2.aspis_statement.poseidon2.hash_fields 0x4153_0002#u32 input = .ok nf) :
    ProverAspis.aspis_statement.pool_v1.format.pool_v1_nullifier nk salt = .ok nf ∧
    ∃ q1 s1 q2 s2 : AspisRefine.PoolHash1.State,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced q1 = .ok s1 ∧
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced q2 = .ok s2 ∧
      nf.val = s2.val.take 8 ∧
      qs poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) =
        [stateToM31 q1, stateToM31 q2] := by
  obtain ⟨computed, hEntry, _, _, hClient⟩ := poolNullifier_counted_words chunks nk salt hnk hs
  obtain ⟨_, _, hPool, hTrace⟩ := sourceNullifier_refines view proj nk salt nf input hInput hnk hs h
  exact ⟨hClient.symm.trans hPool ▸ hEntry, hTrace⟩

#print axioms poolNullifier_counted_words
#print axioms poolNullifier_entry_trace

end AspisE2E.F2Night
