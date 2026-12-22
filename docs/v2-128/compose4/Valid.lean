import compose4.Caller

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Refine V2.Refine.Rev V2.Refine.OnlineProof
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_terminal

-- Adapt the array, carry and frontier arguments of refine/iff/NonVacuity.lean
-- to the PIN-5 payment at index 1.
private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU8.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys) =
    Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have e := ih ys (by simpa using h)
      by_cases eq : a = b
      · subst b
        simp [liftFun2] at e ⊢
        exact e
      · have ne : a.val ≠ b.val := fun v => eq (UScalar.val_eq_imp _ _ v)
        simp [liftFun2, eq, ne]
        rfl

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

private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
  have hloop : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]; unfold aspis_statement.poseidon24.digest24_canonical_loop.body
      have hge : ¬(i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
        show ¬(i.val < 10); omega
      simp [hge]
    | succ k ih =>
      intro i hi
      have hbody : aspis_statement.poseidon24.digest24_canonical_loop.body d i =
          Result.ok (.cont (Std.Usize.wrapping_add i 1#usize)) := by
        unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        have hlti : i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
          unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
          show i.val < 10; omega
        obtain ⟨m, hm, hmp⟩ := hlt ⟨i.val, by omega⟩
        have hidx : Array.index_usize d i = Result.ok m := by
          simp [Array.index_usize, hm]
        have hnotge : ¬(m ≥ aspis_core.field.P) := by
          unfold aspis_core.field.P p at *
          show ¬(m.val ≥ 2147483647); omega
        simp only [hlti, ↓reduceIte, hidx, bind_ok, hnotge, Aeneas.Std.lift]
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]; rw [hbody, bind_ok]
      refine ih _ ?_
      rw [Usize.wrapping_add_val_eq]
      have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
      change (i.val + 1) % UScalar.size .Usize + k = 10
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact hloop 10 0#usize rfl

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

private theorem shr1 : ∀ n : Fin 20, 1 ≤ n.val →
    (Std.U64.wrapping_shr 1#u64 (U32.ofNat n.val (by have := n.isLt; change n.val ≤ 4294967295; omega)) &&& 1#u64) = 0#u64 := by
  decide


private theorem nonzero (a : Array U8 32#usize) (hne : a.val ≠ (Array.repeat 32#usize 0#u8).val) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
      (Array.repeat 32#usize 0#u8) = Result.ok false := by
  unfold core.array.equality.PartialEqArray.eq
  have len : a.val.length = (Array.repeat 32#usize 0#u8).val.length := by simp
  rw [ite_eq_left (show a.length = (Array.repeat 32#usize 0#u8).length from len)]
  exact (all_eq_u8 _ _ len).trans (by rw [decide_eq_false hne])

private theorem canon {a d} (m : DigestM31Match a d) :
    aspis_statement.poseidon24.digest24_canonical a = Result.ok true := by
  apply digest24_canonical_of_lt
  intro i
  obtain ⟨x,h,c,_⟩ := m i
  exact ⟨x,h,c⟩

private theorem valid_payment : PaymentPublic24.validate stmt.payment = .ok (.Ok ()) := by
  have ⟨_,_,_,_,_,_,_,a,n,c⟩ := statement_match.payment_variant
  unfold PaymentPublic24.validate stmt payment
  dsimp only
  have hasset : ¬(77#u32 ≥ aspis_core.field.P) := by unfold aspis_core.field.P; decide
  have lim : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  simp only [nonzero pool (by decide), nonzero domain (by decide), nonzero destination (by decide),
    nonzero payout (by decide), hasset, lim, bind_ok, Bool.false_eq_true, ↓reduceIte,
    show 250#u32 ≠ 0#u32 by decide, show ¬(250#u32 ≥ 1073741824#u32) by decide,
    show ¬(37#u32 ≥ 1073741824#u32) by decide]
  have ha : aspis_statement.poseidon24.digest24_canonical anchor = .ok true := canon a
  have hn : aspis_statement.poseidon24.digest24_canonical nullifier = .ok true := canon n
  have hc : aspis_statement.poseidon24.digest24_canonical change = .ok true := canon c
  simp only [ha, hn, hc, bind_ok, ↓reduceIte, show ((37#u32 = 0#u32) != false) = false by decide, Bool.false_eq_true]

private theorem empty_after (j : Fin 20) (ne : j.val ≠ 1) :
    after.val[j.val]? = aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]? := by
  unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
  fin_cases j <;> first | rfl | exact False.elim (ne rfl)

theorem statement_valid : StatementValid stmt := by
  refine ⟨valid_payment,pool,domain,rfl,rfl,?_⟩
  · unfold validate_transition_24 stmt
    dsimp only
    have hu8_ne : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
      simp [core.cmp.impls.PartialEqU8.ne]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcap : aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
      unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      rfl
    have hseq : (1#u64 != 1#u64) = false := by decide
    have hltcap : ¬(1#u64 ≥ 1048576#u64) := by decide
    have hchk : U64.checked_add 1#u64 1#u64 = some 2#u64 := rfl
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some 2#u64) (some 2#u64) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, hcap, hltcap, hchk, Aeneas.Std.lift, hoptne,
      bind_ok, bounded_append_carry_1]
    have hm31_refl : ∀ x : aspis_core.field.M31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = Result.ok false := by
      intro x
      change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
      simp
    have hloop : ∀ (k : ℕ) (lvl : Usize), lvl.val + k = 20 →
        aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop before after 1#u64 1#usize lvl =
          Result.ok (.Ok ()) := by
      intro k; induction k with
      | zero =>
        intro lvl hlvl
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
        have hge : ¬(lvl < 20#usize) := by show ¬(lvl.val < 20); omega
        simp [hge]
      | succ k ih =>
        intro lvl hlvl
        have hstep_lvl : (Std.Usize.wrapping_add lvl 1#usize).val + k = 20 := by
          rw [Usize.wrapping_add_val_eq]
          have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
          change (lvl.val + 1) % UScalar.size .Usize + k = 20
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbody : aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
            before after 1#u64 1#usize lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := by show lvl.val < 20; omega
          simp only [hlt20, ↓reduceIte]
          by_cases h1 : lvl = 1#usize
          · subst h1
            simp [Aeneas.Std.lift]
          · have hne1 : (lvl != 1#usize) = true := bne_iff_ne.mpr h1
            simp only [hne1, ↓reduceIte]

            have ne : lvl.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
            have hget : Array.index_usize after lvl =
                Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl := by
              have eg : after.val[lvl.val]? = aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]? :=
                empty_after ⟨lvl.val, by omega⟩ ne
              simp [Array.index_usize, eg]
            let x := after.val[lvl.val]'(by rw [after.property]; exact hlt20)
            have ha_idx : Array.index_usize after lvl = Result.ok x := by
              have get : after.val[lvl.val]? = some x :=
                List.getElem?_eq_getElem (by rw [after.property]; exact hlt20)
              simp [Array.index_usize, get]
            by_cases h0 : lvl.val = 0
            · have hlt1 : lvl < 1#usize := by show lvl.val < 1; omega
              simp [hlt1, ← hget, ha_idx, partialEqArray_refl_ne _ hm31_refl, Aeneas.Std.lift]
            · have hnotlt1 : ¬(lvl < 1#usize) := by show ¬(lvl.val < 1); omega
              have hcast : UScalar.cast .U32 lvl = U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega) := by
                apply UScalar.eq_of_val_eq
                rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by show lvl.val < 2 ^ 32; omega)]; rfl
              have hshr := shr1 ⟨lvl.val,by omega⟩ (by change 1 ≤ lvl.val; omega)
              simp [hnotlt1, Aeneas.Std.lift, hcast, hshr, ← hget, ha_idx, partialEqArray_refl_ne _ hm31_refl]
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; rw [hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl


theorem caller : V2.Refine.Iff.CommonCaller signedCall.pub (some signedCall.slices) pay envelope :=
  ⟨inputs,statement_valid,statement_match⟩

#print axioms caller
end V2.Compose.Step3
