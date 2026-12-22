import Withdrawal7

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7.Withdrawal V2.ProverRefine4
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.poseidon24
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hloop : ∀ xs : List T,
        List.allM (fun (x, y) => do
            let b' ← inst.ne x y
            Result.ok (decide (¬ b' = true)))
          (List.zip xs xs) = Result.ok true := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have h1 : (do let b' ← inst.ne x x; Result.ok (decide (¬ b' = true))) = Result.ok true := by
          rw [hrefl x]; simp
        have hstep : ∀ (r : Result Bool), r = Result.ok true →
            (do let b ← r; if b = true then List.allM (fun (x, y) => do
                let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) else pure false) =
              List.allM (fun (x, y) => do let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) := by
          intro r hr; subst hr; simp [Bind.bind]
        exact (hstep _ h1).trans ih
    exact hloop a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [heq]; simp [Bind.bind]

private theorem bounded_append_carry_1 :
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry 1#u64 = Result.ok 1#usize := by
  unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  have h1 : (0#usize < 20#usize) := by decide
  have h2 : (1#u64 &&& 1#u64) = 1#u64 := by decide
  have h3 : Std.U64.wrapping_shr 1#u64 1#u32 = 0#u64 := by decide
  have h4 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have h2s : 2 < UScalar.size .Usize := UScalar.hSize 2#usize
    change (0 + 1) % UScalar.size .Usize = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [h1, ↓reduceIte, Aeneas.Std.lift, h2, h3, h4, bind_ok]
  rw [loop]
  have h5 : (1#usize < 20#usize) := by decide
  simp [h5]

/-- At index one, the carry is at level one. All other entries must equal the
empty subtree roots, since the higher bits of one vanish. -/
private theorem frontier : ∀ j : Fin 20, j.val ≠ 1 →
    after.val[j.val]? = PAIR_EMPTY_ROOTS_24.val[j.val]? := by decide +kernel

private theorem shr : ∀ j : Fin 20, 1 < j.val →
    (U64.wrapping_shr 1#u64 (U32.ofNat j.val (by change j.val ≤ 4294967295; omega)) &&& 1#u64)
       = 0#u64 := by decide +kernel

theorem check_levels (n : ℕ) (i : Usize) (bound : i.val + n = 20) :
    validate_transition_24_loop before after 1#u64 1#usize i = Result.ok (.Ok ()) := by
  induction n generalizing i with
  | zero =>
    unfold validate_transition_24_loop
    rw [loop]
    simp [validate_transition_24_loop.body, show ¬i < 20#usize by change ¬i.val < 20; omega]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    have step : validate_transition_24_loop.body before after 1#u64 1#usize i =
        Result.ok (.cont (i.wrapping_add 1#usize)) := by
      unfold validate_transition_24_loop.body
      rw [ite_eq_left (show i < 20#usize from lt)]
      by_cases one : i = 1#usize
      · subst i
        simp [Aeneas.Std.lift]
      have ne : i.val ≠ 1 := fun h => one (UScalar.eq_of_val_eq h)
      have eq := frontier ⟨i.val,lt⟩ ne
      have hi : i.val < PAIR_EMPTY_ROOTS_24.val.length := by rw [PAIR_EMPTY_ROOTS_24.property]; change i.val < 21; omega
      let row := PAIR_EMPTY_ROOTS_24.val[i.val]'hi
      have er : Array.index_usize PAIR_EMPTY_ROOTS_24 i = Result.ok row := by
        simp [Array.index_usize,List.getElem?_eq_getElem hi,row]
      have ar : Array.index_usize after i = Result.ok row := by
        simp [Array.index_usize,eq,List.getElem?_eq_getElem hi,row]
      have refl := partialEqArray_refl_ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        (fun x => by
          change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
          simp) row
      rw [ite_eq_left (bne_iff_ne.mpr one)]
      by_cases low : i < 1#usize
      · simp only [low,ite_true,er,ar,bind_ok,refl,Bool.false_eq_true,ite_false,Aeneas.Std.lift]
      have hi' : 1 < i.val := by change ¬i.val < 1 at low; omega
      have cast : UScalar.cast .U32 i = U32.ofNat i.val (by change i.val ≤ 4294967295; omega) := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change i.val < 2 ^ 32; omega)]
        rfl
      simp only [low,ite_false,Aeneas.Std.lift,cast,shr ⟨i.val,lt⟩ hi',ite_true,er,ar,bind_ok,refl,Bool.false_eq_true]
    unfold validate_transition_24_loop
    rw [loop,step,bind_ok]
    apply ih
    rw [Usize.wrapping_add_val_eq]
    have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
    change (i.val + 1) % UScalar.size .Usize + n = 20
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem validation :
    stmt.payment.validate = Result.ok (.Ok ()) ∧
    stmt.payment.pool = Result.ok pool ∧ stmt.payment.deployment_domain = Result.ok domain ∧
    validate_transition_24 pool domain stmt.transition = Result.ok (.Ok ()) := by
  refine ⟨payment_public24_validate_ok _ valid,rfl,rfl,?_⟩
  unfold validate_transition_24 stmt
  have refl : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
    simp [core.cmp.impls.PartialEqU8.ne]
  have hcap : PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
    unfold PAIR_CAPACITY_24 TREE_DEPTH_24
    rfl
  have opt : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some 2#u64) (some 2#u64) = Result.ok false := by
    change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
    simp [core.cmp.impls.PartialEqU64.eq,liftFun2]
  simp only [partialEqArray_refl_ne _ refl,bind_ok,Bool.false_eq_true,ite_false,
    bne_self_eq_false,hcap,show ¬(1#u64 ≥ 1048576#u64) by decide,Aeneas.Std.lift,
    show U64.checked_add 1#u64 1#u64 = some 2#u64 from rfl,opt,bounded_append_carry_1]
  exact check_levels 20 0#usize rfl

#print axioms check_levels
#print axioms validation
end
end V2.Prover9
