#!/usr/bin/env python3
"""Derive the full-swap `funds11/Poseidon24Ref.lean` from the pinned V2-PIN-9 file (d709b592).

The full-swap Pool translation no longer contains the Pool's own Poseidon2 kernels
(`sbox5_pool`, `external_linear_24_pool`, `internal_linear_24_pool`, `full_round_24_pool`,
`internal_round_24_pool`, the old `permute24_pool` loops) nor the helpers only they used
(`aspis_core.field.reduce_u64`, `M31::reduce_u62`, `M31::mul`, and the round-constant tables
`EXTERNAL_INITIAL_24`, `EXTERNAL_FINAL_24`, `INTERNAL_24`, `INTERNAL_SHIFTS_24`).  This script

1. adds two imports (`poolswap.PoolPermute`, `poolswap.PoseidonEquivPool`);
2. deletes the four lemmas about removed functions (`reduce_u64_spec`, `reduce_u62_spec`,
   `m31_mul_spec`, `sbox5_pool_spec`) and section 4 up to the end of the old
   `permute24_pool_spec` proof;
3. inserts a new section 4 that proves `permute24_pool_spec` with its statement unchanged, from
   `PoolPermute.permute24_pool_crate` (the crate's `permute_correct` on the Pool translation)
   and `PoseidonEquivPool.solmath_permutation_eq_permute24` (crate permutation = Aspis
   reference), linked to this file's `permute24` by `rfl`.

Every other line of the file is unchanged, so every later theorem (node, leaf, salt, note and
root specifications, the append invariants) is re-checked against the new translation as is.

  gen_poseidon24ref_swap.py PINNED_Poseidon24Ref.lean OUT.lean
"""
from hashlib import sha256
from pathlib import Path
import sys

PINNED = "d709b592591e4293e5e122a54cf7ee3e469c9d8af23a53a605e371089d26a82b"

NEW_SECTION = '''/-! ## 4. `permute24_pool` (full swap: `solmath_fields::poseidon2::permute`) -/

theorem state24OfArray_con (st : Array aspis_core.field.M31 24#usize) (i : Fin 24) :
    state24OfArray st i = ((AspisV2Pool.solmath_fields.Correct.con st i.val : Nat) : M24) := by
  unfold state24OfArray AspisV2Pool.solmath_fields.Correct.con
  rw [List.getD_eq_getElem]

/-! `V2.PoolSwap.PoseidonEquivPool.permute24` is this file's `permute24`: the definitions are the
same text over the same constants.  A single `rfl` on `permute24` exhausts the heartbeat budget
(the recursive round functions compile to different auxiliary constants), so the link is made
layer by layer. -/

theorem pep_extLinear24 : V2.PoolSwap.PoseidonEquivPool.extLinear24 = extLinear24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.extLinear24 extLinear24; rfl

theorem pep_intLinear24 : V2.PoolSwap.PoseidonEquivPool.intLinear24 = intLinear24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.intLinear24 intLinear24; rfl

theorem pep_extRc24 : V2.PoolSwap.PoseidonEquivPool.extRc24 = extRc24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.extRc24 extRc24; rfl

theorem pep_intRc24 : V2.PoolSwap.PoseidonEquivPool.intRc24 = intRc24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.intRc24 intRc24; rfl

theorem pep_fullRound24 : V2.PoolSwap.PoseidonEquivPool.fullRound24 = fullRound24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.fullRound24 fullRound24; rw [pep_extLinear24]

theorem pep_internalRound24 : V2.PoolSwap.PoseidonEquivPool.internalRound24 = internalRound24 := by
  unfold V2.PoolSwap.PoseidonEquivPool.internalRound24 internalRound24; rw [pep_intLinear24]

theorem pep_applyFullRounds24 : ∀ (s n : Nat) (z : State24),
    V2.PoolSwap.PoseidonEquivPool.applyFullRounds24 s n z = applyFullRounds24 s n z
  | s, 0, z => by rw [V2.PoolSwap.PoseidonEquivPool.applyFullRounds24, applyFullRounds24]
  | s, n + 1, z => by
    rw [V2.PoolSwap.PoseidonEquivPool.applyFullRounds24, applyFullRounds24, pep_fullRound24,
      pep_extRc24]
    exact pep_applyFullRounds24 (s + 1) n _

theorem pep_applyInternalRounds24 : ∀ (s n : Nat) (z : State24),
    V2.PoolSwap.PoseidonEquivPool.applyInternalRounds24 s n z = applyInternalRounds24 s n z
  | s, 0, z => by rw [V2.PoolSwap.PoseidonEquivPool.applyInternalRounds24, applyInternalRounds24]
  | s, n + 1, z => by
    rw [V2.PoolSwap.PoseidonEquivPool.applyInternalRounds24, applyInternalRounds24,
      pep_internalRound24, pep_intRc24]
    exact pep_applyInternalRounds24 (s + 1) n _

theorem permute24_eq_poseidonEquivPool : V2.PoolSwap.PoseidonEquivPool.permute24 = permute24 := by
  funext z
  unfold V2.PoolSwap.PoseidonEquivPool.permute24 permute24
  simp only [pep_extLinear24, pep_applyFullRounds24, pep_applyInternalRounds24]

/-- Unconditional specification of the full-swap `AspisV2Pool.pair_forest_w24.permute24_pool`:
for ANY 24-limb `M31` array `st`, `permute24_pool st` succeeds with a canonical output `stOut`
whose `State24` equals `permute24 (state24OfArray st)`.  Same statement as in V2-PIN-9. -/
theorem permute24_pool_spec (st : Array aspis_core.field.M31 24#usize) :
    ∃ stOut : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.permute24_pool st = .ok stOut ∧
      StateCanonical stOut ∧
      state24OfArray stOut = permute24 (state24OfArray st) := by
  obtain ⟨out, ho, hB, hV⟩ := V2.PoolSwap.PoolPermute.permute24_pool_crate st
  have hst : (fun j : Fin 24 => ((AspisV2Pool.solmath_fields.Correct.con st j.val : Nat) : M24)) =
      state24OfArray st := funext fun j => (state24OfArray_con st j).symm
  refine ⟨out, ho, fun i => ?_, ?_⟩
  · have h := hB i.val i.isLt
    have e : (out.val[i.val]'(by have h := out.property; change out.val.length = 24 at h; omega)).val =
        AspisV2Pool.solmath_fields.Correct.con out i.val := by
      unfold AspisV2Pool.solmath_fields.Correct.con; rw [List.getD_eq_getElem]
    rw [e]; exact h
  · funext i
    rw [state24OfArray_con out i, ← permute24_eq_poseidonEquivPool, ← hst]
    exact (hV i.val i.isLt).trans
      (V2.PoolSwap.PoseidonEquivPool.solmath_permutation_eq_permute24
        (fun j => ((AspisV2Pool.solmath_fields.Correct.con st j : Nat) : M24)) i)

'''


def cut_decl(s: str, start_marker: str, end_marker: str) -> str:
    a = s.index(start_marker)
    # include an immediately preceding docstring
    doc = s.rfind("/--", 0, a)
    if doc != -1 and s[doc:a].count("-/") == 1 and s[s.find("-/", doc) + 2:a].strip() == "":
        a = doc
    b = s.index(end_marker, a)
    doc_b = s.rfind("/--", a, b)
    if doc_b != -1 and s[s.find("-/", doc_b) + 2:b].strip() == "":
        b = doc_b
    return s[:a] + s[b:]


def main() -> None:
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    data = src.read_bytes()
    if sha256(data).hexdigest() != PINNED:
        raise SystemExit("input is not the pinned funds11/Poseidon24Ref.lean")
    s = data.decode()
    old_imp = "import funds11.EmptyRoots24\n"
    assert s.count(old_imp) == 1
    s = s.replace(old_imp, old_imp + "import poolswap.PoolPermute\nimport poolswap.PoseidonEquivPool\n")
    s = cut_decl(s, "theorem reduce_u64_spec (x : U64)", "theorem m31_add_spec {a b")
    s = cut_decl(s, "theorem m31_mul_spec {a b", "/-! ## 3. Helper Lemmas")
    a = s.index("/-! ## 4. External Linear Layer")
    b = s.index("private theorem digest_from_state_24_spec")
    s = s[:a] + NEW_SECTION + s[b:]
    for gone in ("reduce_u64_spec", "reduce_u62_spec", "m31_mul_spec", "sbox5_pool_spec",
                 "external_linear_24_pool", "internal_linear_24_pool", "full_round_24_pool",
                 "internal_round_24_pool", "EXTERNAL_INITIAL_24", "EXTERNAL_FINAL_24",
                 "INTERNAL_24", "INTERNAL_SHIFTS_24", "reduce_u62", "field.M31.mul",
                 "field.reduce_u64", "permute24_pool_loop2"):
        lines = [l for l in s.splitlines() if gone in l]
        if lines:
            print(f"note: {gone!r} still mentioned on {len(lines)} line(s), e.g. {lines[0].strip()[:90]}")
    out.write_text(s)
    print(sha256(s.encode()).hexdigest(), out.name)


if __name__ == "__main__":
    main()
