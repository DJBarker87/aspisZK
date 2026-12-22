import Inactive
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def compatible (x y : WorkerScratch24 × Output) :=
  x.1.sub_buf.slice.val.length = y.1.sub_buf.slice.val.length ∧ x.2 = y.2

abbrev Packed := Array (Array speed_kernels.m31_simd.M31x4 256#usize) 3#usize

theorem inactiveStep (seed : Seed) (job : Packed) (active i : Usize) (inactive : active.val ≤ i.val)
    (x y : WorkerScratch24 × Output) (rel : compatible x y) :
    Sim compatible (foldedStep seed job active i x) (foldedStep seed job active i y) := by
  obtain ⟨a,out⟩ := x
  obtain ⟨b,out'⟩ := y
  obtain ⟨len,sameOut⟩ := rel
  change out = out' at sameOut
  subst out'
  have no : ¬ i < active := Nat.not_lt.mpr inactive
  simp only [foldedStep,no,ite_false,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,Std.bind_assoc]
  apply thenSim (inactiveHash seed _ _ _ len)
  rintro hashes _ rfl
  apply same
  rintro ⟨root,sub⟩
  apply same
  intro bytes
  exact pureSim ⟨rfl,rfl⟩

theorem inactiveRun (seed : Seed) (job : Packed) (active a b : Usize) (inactive : active.val ≤ a.val)
    (le : a.val ≤ b.val) (x y : WorkerScratch24 × Output) (rel : compatible x y) :
    Sim compatible (foldedRun seed job active a b x) (foldedRun seed job active a b y) := by
  generalize diff : b.val - a.val = n
  induction n generalizing a x y with
  | zero =>
    rw [UScalar.val_eq_imp a b (by omega),(foldedIter seed job active).empty,
      (foldedIter seed job active).empty]
    exact pureSim rel
  | succ n ih =>
    have lt : a.val < b.val := by omega
    rw [(foldedIter seed job active).next a b lt,(foldedIter seed job active).next a b lt]
    apply thenSim (inactiveStep _ _ _ _ inactive x y rel)
    have := number a b lt
    exact fun u v h => ih _ (by omega) (by omega) u v h (by omega)

def cutoff (fib : Usize) :=
  Usize.wrapping_shr (Usize.wrapping_shr fib 2#u32) (UScalar.cast .U32 SUBTREE_BITS)

-- Adapted from ProverRefine5.ErrorSurface5 on the client translation.
private theorem fibre_count_eq : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  have hlt : (21#i32).toNat < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hlt_pow : 2097152 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [show (21#i32).val ≥ 0 by decide, ↓reduceIte, hlt, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = (2097152#usize).val
  have hsh : ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = ((1#usize).bv.toNat <<< (21#i32).toNat) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_shiftLeft
  rw [hsh, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h21 : (2097152#usize).val = 2097152 := rfl
  have h21i : (21#i32).toNat = 21 := by decide
  rw [h1, h21i, one_mul, h21, Nat.mod_eq_of_lt hlt_pow]

theorem inactiveStart : (cutoff 2097152#usize).val = 2048 := by
  have cast : (UScalar.cast .U32 8#usize).val = 8 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  unfold cutoff SUBTREE_BITS
  change (((2097152#usize).bv >>> ((2#u32).val % UScalarTy.Usize.numBits)) >>>
    ((UScalar.cast .U32 8#usize).val % UScalarTy.Usize.numBits)).toNat = _
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,cast,
    show (2097152#usize).bv.toNat = 2097152 from rfl, UScalarTy.numBits]
  cases System.Platform.numBits_eq with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

theorem foldedIndependent (ws ws' : WorkerScratch24) (bytes : Slice U8) (seed : Seed)
    (a b : Usize) (out : Output) (last : WorkerScratch24)
    (len : ws.sub_buf.slice.val.length = ws'.sub_buf.slice.val.length)
    (inactive : 2048 ≤ a.val)
    (run : folded_subtrees_range_24 ws bytes seed a b = .ok (.Ok out,last)) :
    ∃ last', folded_subtrees_range_24 ws' bytes seed a b = .ok (.Ok out,last') := by
  unfold folded_subtrees_range_24 at run
  split at run
  · simp at run
  rename_i le
  obtain ⟨lim,hlim,run⟩ := returned run
  split at run
  · simp at run
  rename_i okB
  obtain ⟨job,decode,run⟩ := returned run
  cases job with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok job =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      alloc.vec.Vec.with_capacity] at run
    obtain ⟨fib,hf,run⟩ := returned run
    obtain ⟨⟨final,o⟩,hz,hend⟩ := returned run
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    change foldedRun seed job (cutoff fib) a b (ws,alloc.vec.Vec.new U8) = .ok (final,o) at hz
    have off : (cutoff fib).val ≤ a.val := by
      rw [Result.ok_injective (hf.symm.trans fibre_count_eq),inactiveStart]; exact inactive
    obtain ⟨⟨last',o'⟩,hz',_,eq⟩ := inactiveRun seed job (cutoff fib) a b off
      (Nat.le_of_not_lt le) (ws,alloc.vec.Vec.new U8) (ws',alloc.vec.Vec.new U8) ⟨len,rfl⟩ _ hz
    change o = o' at eq
    subst o'
    simp only [foldedRun,cutoff] at hz'
    refine ⟨last',?_⟩
    simp only [folded_subtrees_range_24,le,okB,ite_false,hlim,bind_ok,decode,
      core.result.Result.Insts.CoreOpsTry.branch,hf,lift,alloc.vec.Vec.with_capacity,hz',uncurry]

#print axioms foldedIndependent
end V2.ClientProof.Interval
