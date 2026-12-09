import G37WalletLink

/-! G37b: Expose the G37 witness and public value as named total definitions of the Rust inputs
(with no proof terms in the data), and restate the transfer and withdrawal links to
`PublicWitnessW14.WalletHonest20` with the Rust witness explicit.

- `absVal30`: total `U32 → Fin (2 ^ 30)` via `% 2 ^ 30` (`absVal30_val` proves agreement when `< 2 ^ 30`).
- `absPath`: total 24-level Merkle path from `PoolV1PairForestInputNoteWitnessV1`.
- `absWitnessTransfer`: total `PoolV1PairForestPrivateTransferWitnessV1 → SpendRelation.Wspend`.
- `absWitnessWithdrawal`: total `PoolV1WithdrawalPublicV1 → PoolV1PairForestWithdrawalWitnessV1 → SpendRelation.Wspend`
  (takes `p` as well as `w_rust` because `PoolV1PairForestWithdrawalWitnessV1` carries only
  `input` and `change`, whereas `SpendRelation.Wspend.outputValue` must equal `p.amount`).
- `pubOfTransfer` / `pubOfWithdrawal`: plain definitions of the parsed `R0P.Public`.
- `compile_transfer_to_walletHonest20` and `compile_withdrawal_to_walletHonest20`: restated
  top-level theorems with the Rust witness explicit and the same contract premises as G37.
- `compileReturn32_to_walletHonest20_named`: derivation of G37's `CompileReturn32` statement
  from the two explicit theorems (while `G37WalletLink.compileReturn32_to_walletHonest20`
  remains intact in `G37WalletLink.lean`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisV8R15.ExactTowerBase
open AspisR1
open AspisRefine.Semantic AspisRefine.Semantic.BindPublicEmission

/-! ### Named total witness and public-value abstractions -/

/-- Total abstraction of a Rust `U32` value into `Fin (2 ^ 30)` (no proof term in the data). -/
def absVal30 (v : U32) : Fin (2 ^ 30) :=
  ⟨v.val % 2 ^ 30, Nat.mod_lt _ (by decide)⟩

/-- Agreement of `absVal30` with `v.val` whenever the compiler's `2 ^ 30` bound holds. -/
theorem absVal30_val (v : U32) (hlt : v.val < 2 ^ 30) : (absVal30 v).val = v.val :=
  Nat.mod_eq_of_lt hlt

/-- Total abstraction of the 24-level Merkle path from a Rust pair-forest input note witness:
- level 0: `(selected_second, unselected pair-leaf commitment)`,
- levels 1..20: `(bit (level - 1) of membership.index, membership.siblings[level - 1]!)`,
- levels 21..23: `(super_root_directions[level - 21]!, super_root_siblings[level - 21]!)`. -/
def absPath (input : PoolV1PairForestInputNoteWitnessV1) : Fin 24 → Bool × R0P.Digest M31Exact :=
  fun i =>
    if i.val = 0 then
      (input.pair.selected_second,
        absDigestPA (if input.pair.selected_second then input.pair.pair_leaf.first_commitment
          else input.pair.pair_leaf.second_commitment))
    else if i.val ≤ 20 then
      (Nat.testBit input.pair.membership.index.val (i.val - 1),
        absDigestPA (input.pair.membership.siblings[i.val - 1]!))
    else
      (input.super_root_directions[i.val - 21]!,
        absDigestPA (input.super_root_siblings[i.val - 21]!))

/-- Total witness abstraction for a Rust private transfer witness (depends on `w_rust` only,
no proof terms in the data). -/
def absWitnessTransfer (w_rust : PoolV1PairForestPrivateTransferWitnessV1) : SpendRelation.Wspend :=
  { inputValue := absVal30 w_rust.input.pair.value
    outputValue := absVal30 w_rust.recipient.value
    changeValue := absVal30 w_rust.change.value
    sk := absDigestPA w_rust.input.pair.nullifier_key
    salt := absDigestPA w_rust.input.pair.salt
    path := absPath w_rust.input
    pair := absPairLeaf w_rust.input.pair.pair_leaf
    recipientOwner := absDigestPA w_rust.recipient.owner_key
    recipientSalt := absDigestPA w_rust.recipient.salt
    changeOwner := absDigestPA w_rust.change.owner_key
    changeSalt := absDigestPA w_rust.change.salt }

/-- Total witness abstraction for a Rust withdrawal witness (no proof terms in the data).
Takes `p : PoolV1WithdrawalPublicV1` in addition to `w_rust` because
`PoolV1PairForestWithdrawalWitnessV1` carries only `input` and `change`, while
`SpendRelation.Wspend.outputValue` must equal `p.amount`. -/
def absWitnessWithdrawal
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1) : SpendRelation.Wspend :=
  { inputValue := absVal30 w_rust.input.pair.value
    outputValue := absVal30 p.amount
    changeValue := absVal30 w_rust.change.value
    sk := absDigestPA w_rust.input.pair.nullifier_key
    salt := absDigestPA w_rust.input.pair.salt
    path := absPath w_rust.input
    pair := absPairLeaf w_rust.input.pair.pair_leaf
    recipientOwner := fun _ => 0
    recipientSalt := fun _ => 0
    changeOwner := absDigestPA w_rust.change.owner_key
    changeSalt := absDigestPA w_rust.change.salt }

/-- Plain definition of the parsed `R0P.Public` value for a private transfer. -/
def pubOfTransfer (p : PoolV1PrivateTransferPublicV1) (compiled : I1.Compilation) :
    R0P.Public SemanticPublicWire.M31 :=
  SemanticPublicWire.toPublic
    (transferWire (trTransferPublic p) (trLatePublic compiled.public_statement))

/-- Plain definition of the parsed `R0P.Public` value for a withdrawal. -/
def pubOfWithdrawal (p : PoolV1WithdrawalPublicV1) (compiled : I1.Compilation) :
    R0P.Public SemanticPublicWire.M31 :=
  SemanticPublicWire.toPublic
    (withdrawalWire (trWithdrawalPublic p) (trLatePublic compiled.public_statement))

/-! ### Helper lemmas for `records` bits and `pathOfRW = absPath` -/

private theorem usize_sub_of_le_named (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hlt : a.val < UScalar.size .Usize := by
    have := a.hBounds
    rw [← UScalar.size_def] at this; exact this
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u32_sub_of_le_named (a b : U32) (h : b.val ≤ a.val) :
    (U32.wrapping_sub a b).val = a.val - b.val := by
  rw [U32.wrapping_sub_val_eq]
  have hlt : a.val < UScalar.size .U32 := by
    have := a.hBounds
    rw [← UScalar.size_def] at this; exact this
  rw [show a.val + (UScalar.size .U32 - b.val) = (a.val - b.val) + UScalar.size .U32 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u32_shr_and_one_ne_zero (x s : U32) (hs : s.val < 32) :
    ((U32.wrapping_shr x s &&& 1#u32) != 0#u32) = Nat.testBit x.val s.val := by
  have hshr : (U32.wrapping_shr x s).val = x.val >>> s.val := by
    change (U32.wrapping_shr x s).bv.toNat = x.bv.toNat >>> s.val
    rw [U32.wrapping_shr_bv_eq, Nat.mod_eq_of_lt hs]
    exact BitVec.toNat_ushiftRight x.bv s.val
  have hand : (U32.wrapping_shr x s &&& 1#u32).val = (x.val >>> s.val) &&& 1 := by
    rw [UScalar.val_and, hshr]; rfl
  have htest : Nat.testBit x.val s.val = ((x.val >>> s.val) &&& 1 != 0) := by
    simp [Nat.testBit, Nat.and_one_is_mod]
  rw [htest]
  by_cases hz : (x.val >>> s.val) &&& 1 = 0
  · have h0 : U32.wrapping_shr x s &&& 1#u32 = 0#u32 :=
      UScalar.eq_of_val_eq (by rw [hand, hz]; rfl)
    rw [h0, hz]; rfl
  · have hne : U32.wrapping_shr x s &&& 1#u32 ≠ 0#u32 := by
      intro heq
      have := congrArg UScalar.val heq
      rw [hand] at this; exact hz this
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hz]

private abbrev Bits24N := Array U32 24#usize
private abbrev Sibs24N := Array (Array U32 8#usize) 24#usize

private theorem records_loop_bits_facts
    (a : Array (Array aspis_core.field.M31 8#usize) 3#usize)
    (a1 : Array Bool 3#usize) (sel : Bool)
    (pvmwv : PoolV1MembershipWitnessV1)
    (other : Array aspis_core.field.M31 8#usize)
    (k : U32) (hk24 : k.val ≤ 24)
    (bits bits' : Bits24N)
    (sibs sibs' : Sibs24N)
    (hinv_bit : ∀ j < k.val,
      (j = 0 → (bits[j]! != 0#u32) = sel) ∧
      (1 ≤ j → j ≤ 20 → (bits[j]! != 0#u32) = Nat.testBit pvmwv.index.val (j - 1)) ∧
      (21 ≤ j → j < 24 → (bits[j]! != 0#u32) = a1[j - 21]!))
    (h : records_loop { start := k, «end» := 24#u32 } a a1 sel pvmwv other bits sibs = ok (bits', sibs')) :
    ∀ j < 24,
      (j = 0 → (bits'[j]! != 0#u32) = sel) ∧
      (1 ≤ j → j ≤ 20 → (bits'[j]! != 0#u32) = Nat.testBit pvmwv.index.val (j - 1)) ∧
      (21 ≤ j → j < 24 → (bits'[j]! != 0#u32) = a1[j - 21]!) := by
  unfold records_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, hloop⟩ := I1.bind_returns _ _ _ h
  unfold records_loop.body at hbody
  by_cases hlt : k < 24#u32
  · have hk : k.val < 24 := by simpa using hlt
    have hk_max : k.val < UScalar.max .U32 := by
      have hm : UScalar.max .U32 = 4294967295 := by simp [UScalar.max_def]
      omega
    have hk_inc : (U32.wrapping_add k 1#u32).val = k.val + 1 := by
      rw [U32.wrapping_add_val_eq]
      have hsz : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def]
      have h1 : (1#u32).val = 1 := rfl
      rw [h1, hsz]; exact Nat.mod_eq_of_lt (by omega)
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32
        { start := k, «end» := 24#u32 } =
        ok (some k, { start := U32.wrapping_add k 1#u32, «end» := 24#u32 }) := by
      have hk_max' : k.val < U32.max := by simpa [U32.max] using hk_max
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
        core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
        core.cmp.impls.PartialOrdU32.lt, hk, hk_max']
      exact UScalar.eq_of_val_eq (by rw [hk_inc]; rfl)
    rw [hnext, bind_ok] at hbody
    obtain ⟨lvl, hlvl, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hlvl_eq : lvl = UScalar.cast .Usize k := (Result.ok_injective hlvl).symm
    subst hlvl_eq
    have hlvl_val : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq]
      have hmax := PlatformWord.uscalar_usize_max_ge
      have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
      have hsz : UScalar.size .Usize = UScalar.max .Usize + 1 := by
        simp only [UScalar.size_def, UScalar.max_def]; omega
      have hlt_sz : k.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [← UScalar.size_def, hsz]; omega
      exact Nat.mod_eq_of_lt hlt_sz
    obtain ⟨⟨pvmwv1, iter2, bit, sib⟩, hbranch, hbody1⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨bits1, hbits1, hbody2⟩ := I1.bind_returns _ _ _ hbody1
    obtain ⟨sib_raw, hraw, hbody3⟩ := I1.bind_returns _ _ _ hbody2
    obtain ⟨sibs1, hsibs1, hbody4⟩ := I1.bind_returns _ _ _ hbody3
    have hcf : cf = .cont (iter2, pvmwv1, bits1, sibs1) := (Result.ok_injective hbody4).symm
    subst hcf; dsimp only at hloop
    have hpv_iter : pvmwv1 = pvmwv ∧ iter2 = { start := U32.wrapping_add k 1#u32, «end» := 24#u32 } ∧
        (k.val = 0 → (bit != 0#u32) = sel) ∧
        (1 ≤ k.val → k.val ≤ 20 → (bit != 0#u32) = Nat.testBit pvmwv.index.val (k.val - 1)) ∧
        (21 ≤ k.val → k.val < 24 → (bit != 0#u32) = a1[k.val - 21]!) := by
      by_cases h0 : UScalar.cast .Usize k = 0#usize
      · rw [if_pos h0] at hbranch
        simp only [lift, bind_ok] at hbranch
        have hk0 : k.val = 0 := by have := congrArg UScalar.val h0; rw [hlvl_val] at this; exact this
        have hbr := Result.ok_injective hbranch
        have h1 := Prod.mk.inj hbr
        have h2 := Prod.mk.inj h1.2
        have h3 := Prod.mk.inj h2.2
        refine ⟨h1.1.symm, h2.1.symm,
          fun _ => by rw [← h3.1]; cases sel <;> rfl,
          fun h1 _ => by omega, fun h21 _ => by omega⟩
      · rw [if_neg h0] at hbranch
        have hk0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [hlvl_val]; exact e))
        obtain ⟨⟨pvmwv2, i', a2'⟩, hinner, hbranch⟩ := I1.bind_returns _ _ _ hbranch
        have hbr := Result.ok_injective hbranch
        have h1 := Prod.mk.inj hbr
        have h2 := Prod.mk.inj h1.2
        have h3 := Prod.mk.inj h2.2
        by_cases hle20 : UScalar.cast .Usize k ≤ 20#usize
        · rw [if_pos hle20] at hinner
          have hk20 : k.val ≤ 20 := by
            have : (UScalar.cast .Usize k).val ≤ 20 := by simpa using hle20
            omega
          simp only [lift, bind_ok] at hinner
          obtain ⟨a3, _, hinner⟩ := I1.bind_returns _ _ _ hinner
          have hin := Result.ok_injective hinner
          have hi1 := Prod.mk.inj hin
          have hi2 := Prod.mk.inj hi1.2
          have hsub32 : (U32.wrapping_sub k 1#u32).val = k.val - 1 :=
            u32_sub_of_le_named k 1#u32 (by change 1 ≤ k.val; omega)
          refine ⟨by rw [← h1.1, ← hi1.1], h2.1.symm, fun e => by omega, ?_, fun h21 _ => by omega⟩
          intro _ _
          rw [← h3.1, ← hi2.1]
          have := u32_shr_and_one_ne_zero pvmwv.index (U32.wrapping_sub k 1#u32) (by rw [hsub32]; omega)
          rw [hsub32] at this
          exact this
        · rw [if_neg hle20] at hinner
          have hk21 : 21 ≤ k.val := by
            have : 20 < (UScalar.cast .Usize k).val := by simpa using hle20
            omega
          obtain ⟨i1', hi1', hinner⟩ := I1.bind_returns _ _ _ hinner
          have hi1_eq : i1' = Usize.wrapping_sub (UScalar.cast .Usize k) 21#usize :=
            (Result.ok_injective hi1').symm
          subst hi1_eq
          obtain ⟨b1, hb1, hinner⟩ := I1.bind_returns _ _ _ hinner
          obtain ⟨i2', hi2', hinner⟩ := I1.bind_returns _ _ _ hinner
          have hi2_eq : i2' = core.convert.num.FromU32Bool.from b1 :=
            (Result.ok_injective hi2').symm
          subst hi2_eq
          obtain ⟨i3', _, hinner⟩ := I1.bind_returns _ _ _ hinner
          obtain ⟨a3, _, hinner⟩ := I1.bind_returns _ _ _ hinner
          have hin := Result.ok_injective hinner
          have hi1 := Prod.mk.inj hin
          have hi2 := Prod.mk.inj hi1.2
          have hsub : (Usize.wrapping_sub (UScalar.cast .Usize k) 21#usize).val = k.val - 21 := by
            have := usize_sub_of_le_named (UScalar.cast .Usize k) 21#usize
              (by rw [hlvl_val]; change 21 ≤ k.val; omega)
            have h21 : (21#usize).val = 21 := rfl
            omega
          have hb1' : b1 = a1[k.val - 21]! := by
            rw [← hsub]; exact I2.index_read a1 _ b1 hb1
          refine ⟨by rw [← h1.1, ← hi1.1], h2.1.symm, fun e => by omega,
            fun _ h20 => by omega, ?_⟩
          intro _ _
          rw [← h3.1, ← hi2.1, hb1']
          cases a1[k.val - 21]! <;> rfl
    rcases hpv_iter with ⟨hpv1, hiter2, hcase0, hcase20, hcase21⟩
    subst pvmwv1; rw [hiter2] at hloop
    have ub := I2.upd_val25 _ _ _ _ hbits1
    exact records_loop_bits_facts a a1 sel pvmwv other (U32.wrapping_add k 1#u32) (by rw [hk_inc]; omega)
      bits1 bits' sibs1 sibs'
      (fun j hj => by
        rw [ub j, hlvl_val]
        by_cases hjk : j = k.val
        · rw [if_pos hjk]; subst hjk
          exact ⟨hcase0, hcase20, hcase21⟩
        · rw [if_neg hjk]; exact hinv_bit j (by rw [hk_inc] at hj; omega))
      hloop
  · have hk24' : k.val = 24 := by
      have hge : 24 ≤ k.val := by simpa using hlt
      omega
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32
        { start := k, «end» := 24#u32 } = ok (none, { start := k, «end» := 24#u32 }) := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
        core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt, show ¬ k.val < 24 by omega]
    rw [hnext, bind_ok] at hbody
    change ok (ControlFlow.done (bits, sibs)) = ok cf at hbody
    have hcf : cf = .done (bits, sibs) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at hloop
    cases Result.ok_injective hloop
    exact fun j hj => hinv_bit j (by omega)
termination_by 24 - k.val
decreasing_by simp only [hk_inc]; omega

/-- `pathOfRW` of the `RW` built by `pair_forest_copy_builder.records` equals the total
definition `absPath input`. -/
theorem records_path_eq
    (input : PoolV1PairForestInputNoteWitnessV1) (out : U32)
    (rec : Option PoolV1OutputNoteWitnessV1)
    (chg : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : aspis_core.field.M31)
    (w : RW) (p : RP)
    (h : pair_forest_copy_builder.records input out rec chg snapshot asset = ok (w, p)) :
    pathOfRW w = absPath input := by
  have hrf := records_facts input out rec chg snapshot asset w p h
  have hwsibs := hrf.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold pair_forest_copy_builder.records at h
  obtain ⟨other, hother, h⟩ := I1.bind_returns _ _ _ h
  have hother_eq : other = if input.pair.selected_second then input.pair.pair_leaf.first_commitment
      else input.pair.pair_leaf.second_commitment := by
    cases hsel : input.pair.selected_second
    · rw [hsel, if_neg (by decide)] at hother
      exact (Result.ok_injective hother).symm
    · rw [hsel, if_pos rfl] at hother
      exact (Result.ok_injective hother).symm
  subst hother_eq
  obtain ⟨⟨bits1, sibs1⟩, hloop, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨empty, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a5, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a6, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a7, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10, _, h⟩ := I1.bind_returns _ _ _ h
  have hp := Result.ok_injective h
  cases hp
  have hbits := records_loop_bits_facts input.super_root_siblings input.super_root_directions
    input.pair.selected_second input.pair.membership _ 0#u32 (by decide) _ bits1 _ sibs1
    (fun j hj => by simp at hj) hloop
  funext i
  have hi : i.val < 24 := i.isLt
  obtain ⟨hb0, hb20, hb23⟩ := hbits i.val hi
  obtain ⟨hs0, hs20, hs23⟩ := hwsibs i.val hi
  unfold pathOfRW absPath
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    exact Prod.ext (hb0 h0) (congrArg absDigestPA (hs0 h0))
  · rw [if_neg h0]
    by_cases h20 : i.val ≤ 20
    · rw [if_pos h20]
      exact Prod.ext (hb20 (by omega) h20) (congrArg absDigestPA (hs20 (by omega) h20))
    · rw [if_neg h20]
      exact Prod.ext (hb23 (by omega) hi) (congrArg absDigestPA (hs23 (by omega) hi))

/-! ### Private helper lemmas (reused from `G37WalletLink`) -/

private theorem absM31PA_ne_zero_of_val_n {x : U32} (hcan : x.val < 2147483647) (hne : x.val ≠ 0) :
    absM31PA x ≠ 0 := by
  intro hz
  unfold absM31PA at hz
  have hdvd : 2147483647 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2147483647).mp hz
  obtain ⟨k, hk⟩ := hdvd
  cases k with
  | zero => simp at hk; exact hne hk
  | succ k => omega

private theorem canonM31_of_lt_n (d : Array aspis_core.field.M31 8#usize)
    (h : ∀ k < 8, (d[k]!).val < I2.pM25) :
    ∀ x ∈ d.val, CanonM31 x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have h8 : d.val.length = 8 := by simpa using d.property
  have hdk := h k (by omega)
  simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, CanonM31, I2.pM25, AspisV8R15.ExactTowerBase.P] using hdk

private theorem lt_pM25_of_canonM31_n (d : Array aspis_core.field.M31 8#usize)
    (h : ∀ x ∈ d.val, CanonM31 x) (k : Nat) (hk : k < 8) :
    (d[k]!).val < 2147483647 := by
  have h8 : d.val.length = 8 := by simpa using d.property
  have hmem : d[k]! ∈ d.val := by
    simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < d.val.length by omega), Option.getD_some]
    exact List.getElem_mem (by omega)
  exact h _ hmem

private theorem map_err_ok_inv_n {α ε₁ ε₂ F : Type}
    (inst : core.ops.function.FnOnce F ε₁ ε₂) (f : F) (r : core.result.Result α ε₁) (v : α)
    (h : core.result.Result.map_err inst r f = ok (.Ok v)) : r = .Ok v := by
  unfold core.result.Result.map_err at h
  rcases r with a | e
  · have := core.result.Result.Ok.inj (Result.ok_injective h); subst this; rfl
  · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h; cases Result.ok_injective h

private theorem array8ToDigest_eq_absDigestPA_n (a : Array aspis_core.field.M31 8#usize) :
    (fun i : Fin 8 => absM31 (arrayAt a i)) = absDigestPA a := by
  funext i
  have h8 : a.val.length = 8 := by simpa using a.property
  have hi : i.val < a.val.length := by have := i.isLt; omega
  simp [arrayAt, absDigestPA, absM31PA, absM31, Array.getElem!_Nat_eq,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem array20ToFrontier_eq_absDigestPA_n
    (f : Array (Array aspis_core.field.M31 8#usize) 20#usize) (lvl : Fin 20) :
    (fun i : Fin 8 => absM31 (arrayAt (arrayAt f lvl) i)) = absDigestPA (f[lvl.val]!) := by
  have h20 : f.val.length = 20 := by simpa using f.property
  have hl : lvl.val < f.val.length := by have := lvl.isLt; omega
  have hfl : arrayAt f lvl = f[lvl.val]! := by
    simp [arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [hfl]
  exact array8ToDigest_eq_absDigestPA_n (f[lvl.val]!)

private theorem compile_forest_from_copies_transfer_facts_n
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (rec : PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (expected : Array aspis_core.field.M31 8#usize)
    (lane_anchor : Array aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (hpub : pub.recipient_commitment = some expected)
    (h : compile_forest_from_copies input out_value (some rec) chg pub lane_anchor snapshot = ok (.Ok c)) :
    ∃ records sel_c op afterstate,
      CopyRecords.new input out_value (some rec) chg snapshot pub.asset = ok records ∧
      PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel_c ∧
      input_leaf_r records.w records.p = ok sel_c ∧
      note_digest_r records.w records.p 26#usize = ok pub.nullifier ∧
      recip_dr records.w records.p = ok expected ∧
      change_dr records.w records.p = ok pub.change_commitment ∧
      (pub.change_commitment[7]!).val ≠ 0 ∧
      out_pair_r records.w records.p = ok op ∧
      late_append records snapshot op = ok (.Ok afterstate) ∧
      tree_cur_r records.w records.p 24#usize = ok pub.anchor ∧
      c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hrec_new, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sel_c, hsel, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b; swap; · cases Result.ok_injective h
  have hsel_eq : sel_c = a1 := array8_shared_ne_false_eq sel_c a1 hb
  unfold CopyRecords.input_leaf at ha1
  obtain ⟨il, hil, ha1d⟩ := I1.bind_returns _ _ _ ha1
  have hil_eq : il = sel_c := by rw [hsel_eq, ← I2.digest_eq27 il a1 ha1d]
  rw [hil_eq] at hil
  obtain ⟨a2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  obtain ⟨nul, hnul, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  have hnul_eq : nul = pub.nullifier := array8_ne_false_eq nul pub.nullifier hb3
  unfold CopyRecords.nullifier at hnul
  obtain ⟨nul_r, hnul_r, hnul_d⟩ := I1.bind_returns _ _ _ hnul
  have hnul_r_eq : nul_r = pub.nullifier := by rw [← hnul_eq, ← I2.digest_eq27 nul_r nul hnul_d]
  rw [hnul_r_eq] at hnul_r
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  obtain ⟨chg_c, hchg_c, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.change at hchg_c
  obtain ⟨chg_r, hchg_r, hchg_d⟩ := I1.bind_returns _ _ _ hchg_c
  have hchg_d_eq : chg_c = chg_r := I2.digest_eq27 chg_r chg_c hchg_d
  rw [hpub] at h
  obtain ⟨rec_c, hrec_c, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5, hb5, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
  have hrec_eq : rec_c = expected := array8_ne_false_eq rec_c expected hb5
  unfold CopyRecords.recipient at hrec_c
  obtain ⟨rec_r, hrec_r, hrec_d⟩ := I1.bind_returns _ _ _ hrec_c
  have hrec_r_eq : rec_r = expected := by rw [← hrec_eq, ← I2.digest_eq27 rec_r rec_c hrec_d]
  rw [hrec_r_eq] at hrec_r
  obtain ⟨b6, hb6, h⟩ := I1.bind_returns _ _ _ h; cases b6; swap; · cases Result.ok_injective h
  have hchg_eq : chg_c = pub.change_commitment := array8_ne_false_eq chg_c pub.change_commitment hb6
  have hchg_r_eq : chg_r = pub.change_commitment := by rw [← hchg_d_eq, hchg_eq]
  rw [hchg_r_eq] at hchg_r
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with v2 | e2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  have hr2_ok : r2 = .Ok v2 := map_err_ok_inv_n _ _ r2 v2 hr3
  rw [hr2_ok] at hr2
  have hchg7 : (pub.change_commitment[7]!).val ≠ 0 := by
    have htwo := I2.two_outputs_facts27 platformWord_holds rec_c chg_c v2 hr2
    rw [hchg_eq] at htwo
    exact htwo.2
  obtain ⟨op, hop, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.output_pair at hop
  obtain ⟨op_r, hop_r, hop_d⟩ := I1.bind_returns _ _ _ hop
  have hop_eq : op = op_r := I2.digest_eq27 op_r op hop_d
  rw [← hop_eq] at hop_r
  obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with afterstate | e4
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
  obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
  obtain ⟨anc, hanc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b7, hb7, h⟩ := I1.bind_returns _ _ _ h; cases b7; swap; · cases Result.ok_injective h
  have hanc_eq : anc = pub.anchor := array8_ne_false_eq anc pub.anchor hb7
  unfold CopyRecords.path_digest at hanc
  obtain ⟨anc_r, hanc_r, hanc_d⟩ := I1.bind_returns _ _ _ hanc
  have hanc_r_eq : anc_r = pub.anchor := by rw [← hanc_eq, ← I2.digest_eq27 anc_r anc hanc_d]
  rw [hanc_r_eq] at hanc_r
  obtain ⟨o, _, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => cases Result.ok_injective h
  | some banks =>
    obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with ⟨⟩ | e5
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
    have hps : c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
      rw [← hc_eq]
    exact ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hrec_r, hchg_r, hchg7,
      hop_r, hr4, hanc_r, hps⟩

private theorem compile_forest_from_copies_withdrawal_facts_n
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Array aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (hpub : pub.recipient_commitment = none)
    (h : compile_forest_from_copies input out_value none chg pub lane_anchor snapshot = ok (.Ok c)) :
    ∃ records sel_c op afterstate,
      CopyRecords.new input out_value none chg snapshot pub.asset = ok records ∧
      PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel_c ∧
      input_leaf_r records.w records.p = ok sel_c ∧
      note_digest_r records.w records.p 26#usize = ok pub.nullifier ∧
      change_dr records.w records.p = ok pub.change_commitment ∧
      out_pair_r records.w records.p = ok op ∧
      late_append records snapshot op = ok (.Ok afterstate) ∧
      tree_cur_r records.w records.p 24#usize = ok pub.anchor ∧
      c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
  unfold compile_forest_from_copies at h
  obtain ⟨records, hrec_new, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sel_c, hsel, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b; swap; · cases Result.ok_injective h
  have hsel_eq : sel_c = a1 := array8_shared_ne_false_eq sel_c a1 hb
  unfold CopyRecords.input_leaf at ha1
  obtain ⟨il, hil, ha1d⟩ := I1.bind_returns _ _ _ ha1
  have hil_eq : il = sel_c := by rw [hsel_eq, ← I2.digest_eq27 il a1 ha1d]
  rw [hil_eq] at hil
  obtain ⟨a2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  obtain ⟨b1, _, h⟩ := I1.bind_returns _ _ _ h; cases b1; swap; · cases Result.ok_injective h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, _, h⟩ := I1.bind_returns _ _ _ h; cases b2; swap; · cases Result.ok_injective h
  obtain ⟨nul, hnul, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h; cases b3; swap; · cases Result.ok_injective h
  have hnul_eq : nul = pub.nullifier := array8_ne_false_eq nul pub.nullifier hb3
  unfold CopyRecords.nullifier at hnul
  obtain ⟨nul_r, hnul_r, hnul_d⟩ := I1.bind_returns _ _ _ hnul
  have hnul_r_eq : nul_r = pub.nullifier := by rw [← hnul_eq, ← I2.digest_eq27 nul_r nul hnul_d]
  rw [hnul_r_eq] at hnul_r
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, _, h⟩ := I1.bind_returns _ _ _ h; cases b4; swap; · cases Result.ok_injective h
  obtain ⟨chg_c, hchg_c, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.change at hchg_c
  obtain ⟨chg_r, hchg_r, hchg_d⟩ := I1.bind_returns _ _ _ hchg_c
  have hchg_d_eq : chg_c = chg_r := I2.digest_eq27 chg_r chg_c hchg_d
  rw [hpub] at h
  obtain ⟨b5, hb5, h⟩ := I1.bind_returns _ _ _ h; cases b5; swap; · cases Result.ok_injective h
  have hchg_eq : chg_c = pub.change_commitment := array8_ne_false_eq chg_c pub.change_commitment hb5
  have hchg_r_eq : chg_r = pub.change_commitment := by rw [← hchg_d_eq, hchg_eq]
  rw [hchg_r_eq] at hchg_r
  obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with v2 | e2
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; subst hcf1
  obtain ⟨op, hop, h⟩ := I1.bind_returns _ _ _ h
  unfold CopyRecords.output_pair at hop
  obtain ⟨op_r, hop_r, hop_d⟩ := I1.bind_returns _ _ _ hop
  have hop_eq : op = op_r := I2.digest_eq27 op_r op hop_d
  rw [← hop_eq] at hop_r
  obtain ⟨r4, hr4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with afterstate | e4
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; subst hcf2
  obtain ⟨noncanon, _, h⟩ := I1.bind_returns _ _ _ h; cases noncanon; swap; · cases Result.ok_injective h
  obtain ⟨anc, hanc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b6, hb6, h⟩ := I1.bind_returns _ _ _ h; cases b6; swap; · cases Result.ok_injective h
  have hanc_eq : anc = pub.anchor := array8_ne_false_eq anc pub.anchor hb6
  unfold CopyRecords.path_digest at hanc
  obtain ⟨anc_r, hanc_r, hanc_d⟩ := I1.bind_returns _ _ _ hanc
  have hanc_r_eq : anc_r = pub.anchor := by rw [← hanc_eq, ← I2.digest_eq27 anc_r anc hanc_d]
  rw [hanc_r_eq] at hanc_r
  obtain ⟨o, _, h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none => cases Result.ok_injective h
  | some banks =>
    obtain ⟨r5, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3, hcf3, h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with ⟨⟩ | e5
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    have hc_eq := core.result.Result.Ok.inj (Result.ok_injective h)
    have hps : c.public_statement = { live_snapshot := snapshot, candidate_afterstate := afterstate } := by
      rw [← hc_eq]
    exact ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hchg_r,
      hop_r, hr4, hanc_r, hps⟩

/-! ### Top-level G37b theorems with explicit Rust witness -/

/-- G37b (transfer): From a successful emitted private-transfer compilation and the unemitted
wallet sentinel check `(p.recipient_commitment[7]!).val ≠ 0`, `public_bytes` succeeds and
parses to `pubOfTransfer p compiled`, and `WalletHonest20` holds for the named witness
`absWitnessTransfer w_rust`. 32-bit unconditional. -/
theorem compile_transfer_to_walletHonest20
    (p : PoolV1PrivateTransferPublicV1)
    (w_rust : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwallet : (p.recipient_commitment[7]!).val ≠ 0) :
    ∃ out,
      r0.Public.public_bytes (I3.publicOf32 (.PrivateTransfer p) compiled) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) = some (pubOfTransfer p compiled) ∧
      PublicWitnessW14.WalletHonest20 (pubOfTransfer p compiled) (absWitnessTransfer w_rust) := by
  obtain ⟨hin0, hinlt, hrec0, hreclt, hchglt, hflt, hfee, hcons,
    hpool, hdom, hnul_can, hasset_can, hrec_can, hchg_can,
    hspend, hfw_can, lane_anchor, hcf⟩ :=
    compile_transfer_checks p w_rust ctx s compiled h
  obtain ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hrec_r, hchg_r, hchg7,
    hop_r, hlate, hanc_r, hps⟩ :=
    compile_forest_from_copies_transfer_facts_n w_rust.input w_rust.recipient.value
      w_rust.recipient w_rust.change _ p.recipient_commitment lane_anchor s compiled rfl hcf
  unfold CopyRecords.new at hrec_new
  obtain ⟨⟨rw_rec, rp_rec⟩, hrecs, hrec_mk⟩ := I1.bind_returns _ _ _ hrec_new
  have hrec_eq : ({ w := rw_rec, p := rp_rec } : CopyRecords) = records := Result.ok_injective hrec_mk
  subst hrec_eq
  have hpath : pathOfRW rw_rec = absPath w_rust.input :=
    records_path_eq w_rust.input w_rust.recipient.value (some w_rust.recipient) w_rust.change s p.asset_id
      rw_rec rp_rec hrecs
  obtain ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, hwrec,
    hptr, hpass, hpnpi, hwb0, hws0, hwsibs⟩ :=
    records_facts w_rust.input w_rust.recipient.value (some w_rust.recipient) w_rust.change s p.asset_id
      rw_rec rp_rec hrecs
  obtain ⟨hwreco, hwrecs⟩ := hwrec w_rust.recipient rfl
  obtain ⟨hfc_can, hsc_can, hmb_can, hsr_can, hfr_can⟩ :=
    forest_witness_canonical_facts w_rust.input (some w_rust.recipient) w_rust.change s p.asset_id hfw_can
  have hsib7 : ∀ j < 24, ((rw_rec.sibs[j]!)[7]!).val < I2.pM25 := by
    intro j hj
    obtain ⟨h0, h20, h23⟩ := hwsibs j hj
    by_cases hj0 : j = 0
    · rw [h0 hj0]
      cases w_rust.input.pair.selected_second
      · exact hsc_can 7 (by omega)
      · exact hfc_can 7 (by omega)
    · by_cases hj20 : j ≤ 20
      · rw [h20 (by omega) hj20]; exact hmb_can (j - 1) (by omega) 7 (by omega)
      · rw [h23 (by omega) hj]; exact hsr_can (j - 21) (by omega) 7 (by omega)
  have ⟨hil_can, hil_abs⟩ := note_digest_r_input_abs rw_rec rp_rec sel_c hil
  have ⟨hanc_can, hanc_abs⟩ := tree_cur_r_abs rw_rec rp_rec sel_c hil (hil_can 7 (by omega)) hsib7
    24 24#usize rfl (by omega) p.anchor_root hanc_r
  have ⟨hop_can, hop_abs⟩ := out_pair_r_transfer_abs rw_rec rp_rec p.recipient_commitment
    p.change_commitment op hptr hrec_r hchg_r hop_r
  obtain ⟨hidx_lt, htrans_can, hlate_pub⟩ := late_append_facts { w := rw_rec, p := rp_rec } s op afterstate hfr_can hop_can hlate
  have hanc_canon : ∀ x ∈ p.anchor_root.val, CanonM31 x := canonM31_of_lt_n p.anchor_root hanc_can
  have hall_canon : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((((hx | hx) | rfl) | hx) | hx)
    · exact hanc_canon x hx
    · exact hnul_can x hx
    · exact hasset_can
    · exact hrec_can x hx
    · exact hchg_can x hx
  rw [← hps] at htrans_can
  obtain ⟨out, hout, hparse⟩ := public_bytes_transfer_parsePublic p compiled.public_statement
    hall_canon htrans_can hflt hfee
  let x := pubOfTransfer p compiled
  let w : SpendRelation.Wspend := {
    inputValue := ⟨w_rust.input.pair.value.val, hinlt⟩
    outputValue := ⟨w_rust.recipient.value.val, hreclt⟩
    changeValue := ⟨w_rust.change.value.val, hchglt⟩
    sk := absDigestPA w_rust.input.pair.nullifier_key
    salt := absDigestPA w_rust.input.pair.salt
    path := pathOfRW rw_rec
    pair := absPairLeaf w_rust.input.pair.pair_leaf
    recipientOwner := absDigestPA w_rust.recipient.owner_key
    recipientSalt := absDigestPA w_rust.recipient.salt
    changeOwner := absDigestPA w_rust.change.owner_key
    changeSalt := absDigestPA w_rust.change.salt
  }
  have hw_eq : w = absWitnessTransfer w_rust := by
    dsimp only [w, absWitnessTransfer]
    congr 1
    · exact Fin.ext (absVal30_val _ hinlt).symm
    · exact Fin.ext (absVal30_val _ hreclt).symm
    · exact Fin.ext (absVal30_val _ hchglt).symm
  have hx_anc : x.anchor = absDigestPA p.anchor_root :=
    array8ToDigest_eq_absDigestPA_n p.anchor_root
  have hx_nul : x.nullifier = absDigestPA p.nullifier :=
    array8ToDigest_eq_absDigestPA_n p.nullifier
  have hx_asset : x.assetId = absM31PA p.asset_id := rfl
  have hx_rec : x.recipient = some (absDigestPA p.recipient_commitment) :=
    congrArg some (array8ToDigest_eq_absDigestPA_n p.recipient_commitment)
  have hx_chg : x.change = absDigestPA p.change_commitment :=
    array8ToDigest_eq_absDigestPA_n p.change_commitment
  have hx_npi : x.nextPairIndex = s.next_pair_index.val := by
    simp [x, pubOfTransfer, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trLiveSnapshot, absIndex]
  have hx_sfr : ∀ lvl : Fin 20, x.snapshotFrontier lvl = absDigestPA (s.frontier[lvl.val]!) := by
    intro lvl
    have : x.snapshotFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt s.frontier lvl) i) := by
      simp [x, pubOfTransfer, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trLiveSnapshot, absFrontier]; rfl
    rw [this]; exact array20ToFrontier_eq_absDigestPA_n s.frontier lvl
  have hx_nr : x.nextRoot = absDigestPA afterstate.next_root := by
    have : x.nextRoot = fun i : Fin 8 => absM31 (arrayAt afterstate.next_root i) := by
      simp [x, pubOfTransfer, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trAfterstate]; rfl
    rw [this]; exact array8ToDigest_eq_absDigestPA_n afterstate.next_root
  have hx_nfr : ∀ lvl : Fin 20, x.nextFrontier lvl = absDigestPA (afterstate.next_frontier[lvl.val]!) := by
    intro lvl
    have : x.nextFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt afterstate.next_frontier lvl) i) := by
      simp [x, pubOfTransfer, hps, SemanticPublicWire.toPublic, transferWire, trLatePublic, trAfterstate, absFrontier]; rfl
    rw [this]; exact array20ToFrontier_eq_absDigestPA_n afterstate.next_frontier lvl
  have ⟨hnoncarry, hnr_eq, hnf_eq⟩ := hlate_pub x hx_npi hx_sfr hx_nr hx_nfr
  have hpath0_bit : (w.path 0).1 = w_rust.input.pair.selected_second := by
    show (rw_rec.bits[0]! != 0#u32) = w_rust.input.pair.selected_second
    rw [hwb0]; cases w_rust.input.pair.selected_second <;> rfl
  have hpath0_sib : (w.path 0).2 = if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment := by
    rw [hpath0_bit]
    show absDigestPA (rw_rec.sibs[0]!) = _
    rw [hws0]; cases w_rust.input.pair.selected_second <;> rfl
  have hsel_abs : w.pair.selectedCommitment (w.path 0).1 = absDigestPA sel_c := by
    rw [hpath0_bit]
    unfold PoolV1PairLeafWitnessV1.selected_commitment at hsel
    cases hss : w_rust.input.pair.selected_second
    · rw [hss, if_neg (by decide)] at hsel
      have := Result.ok_injective hsel; subst this; rfl
    · rw [hss, if_pos rfl] at hsel
      have := Result.ok_injective hsel; subst this; rfl
  have ⟨hp_valid, hp_spend⟩ := require_selected_spendable_facts _ _ hspend
  have hinput_comm : absDigestPA sel_c =
      R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : M31Exact) x.assetId w.salt := by
    rw [hil_abs, hwsk, hwin, hpass, hwsalt]; rfl
  have hrspend : SpendRelation.Rspend x w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact transfer_canonical (trTransferPublic p) (trLatePublic compiled.public_statement) hflt hfee
    · refine ⟨hp_valid, by rw [hpath0_bit]; exact hp_spend, by rw [hsel_abs, hinput_comm],
        hpath0_sib, ?_, ?_⟩
      · rw [hx_nul, (note_digest_r_nullifier_abs rw_rec rp_rec p.nullifier hnul_r).2, hwsk, hwsalt]
      · rw [hx_anc, hanc_abs, hinput_comm]; rfl
    · exact hcons
    · rw [hx_chg, (change_dr_abs rw_rec rp_rec p.change_commitment hchg_r).2,
        hwchgo, hwchg, hpass, hwchgs]; rfl
    · show x.recipient = some (SpendRelation.recipientCommitment x w)
      rw [hx_rec, (recip_dr_abs rw_rec rp_rec p.recipient_commitment hrec_r).2,
        hwreco, hwout, hpass, hwrecs]; rfl
    · refine ⟨absDigestPA op, ?_, hnr_eq, hnf_eq⟩
      show x.recipient.map (fun r => R0P.nodeCompress r x.change) = some (absDigestPA op)
      rw [hx_rec, hx_chg, Option.map_some, hop_abs]
  have hwh : PublicWitnessW14.WalletHonest20 x w := by
    refine ⟨⟨⟨⟨hrspend, hin0, fun _ => hrec0, ?_, ?_, hpool, hdom,
        fun d hd => by simp [x, pubOfTransfer, SemanticPublicWire.toPublic, transferWire] at hd⟩,
      by rw [hx_npi]; omega⟩, hnoncarry⟩, by rw [hx_npi]; exact hidx_lt⟩
    · intro r hr
      rw [hx_rec] at hr
      have hr' : r = absDigestPA p.recipient_commitment := (Option.some.inj hr).symm
      subst hr'
      exact absM31PA_ne_zero_of_val_n (lt_pM25_of_canonM31_n p.recipient_commitment hrec_can 7 (by omega)) hwallet
    · rw [hx_chg]
      exact absM31PA_ne_zero_of_val_n (lt_pM25_of_canonM31_n p.change_commitment hchg_can 7 (by omega)) hchg7
  rw [hw_eq] at hwh
  exact ⟨out, hout, hparse, hwh⟩

/-- G37b (withdrawal): From a successful emitted withdrawal compilation and the unemitted
wallet sentinel check `(p.change_commitment[7]!).val ≠ 0`, `public_bytes` succeeds and
parses to `pubOfWithdrawal p compiled`, and `WalletHonest20` holds for the named witness
`absWitnessWithdrawal p w_rust`. 32-bit unconditional. -/
theorem compile_withdrawal_to_walletHonest20
    (p : PoolV1WithdrawalPublicV1)
    (w_rust : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w_rust ctx s = ok (.Ok compiled))
    (hwallet : (p.change_commitment[7]!).val ≠ 0) :
    ∃ out,
      r0.Public.public_bytes (I3.publicOf32 (.Withdrawal p) compiled) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) = some (pubOfWithdrawal p compiled) ∧
      PublicWitnessW14.WalletHonest20 (pubOfWithdrawal p compiled) (absWitnessWithdrawal p w_rust) := by
  obtain ⟨hin0, hinlt, hamt0, hamtlt, hchglt, hflt, hfee, hcons,
    hpool, hdom, hdest, hnul_can, hasset_can, hchg_can,
    hspend, hfw_can, lane_anchor, hcf⟩ :=
    compile_withdrawal_checks p w_rust ctx s compiled h
  obtain ⟨records, sel_c, op, afterstate, hrec_new, hsel, hil, hnul_r, hchg_r,
    hop_r, hlate, hanc_r, hps⟩ :=
    compile_forest_from_copies_withdrawal_facts_n w_rust.input p.amount
      w_rust.change _ lane_anchor s compiled rfl hcf
  unfold CopyRecords.new at hrec_new
  obtain ⟨⟨rw_rec, rp_rec⟩, hrecs, hrec_mk⟩ := I1.bind_returns _ _ _ hrec_new
  have hrec_eq : ({ w := rw_rec, p := rp_rec } : CopyRecords) = records := Result.ok_injective hrec_mk
  subst hrec_eq
  have hpath : pathOfRW rw_rec = absPath w_rust.input :=
    records_path_eq w_rust.input p.amount none w_rust.change s p.asset_id rw_rec rp_rec hrecs
  obtain ⟨hwin, hwout, hwchg, hwsk, hwsalt, hwchgo, hwchgs, _,
    hptr, hpass, hpnpi, hwb0, hws0, hwsibs⟩ :=
    records_facts w_rust.input p.amount none w_rust.change s p.asset_id rw_rec rp_rec hrecs
  obtain ⟨hfc_can, hsc_can, hmb_can, hsr_can, hfr_can⟩ :=
    forest_witness_canonical_facts w_rust.input none w_rust.change s p.asset_id hfw_can
  have hsib7 : ∀ j < 24, ((rw_rec.sibs[j]!)[7]!).val < I2.pM25 := by
    intro j hj
    obtain ⟨h0, h20, h23⟩ := hwsibs j hj
    by_cases hj0 : j = 0
    · rw [h0 hj0]
      cases w_rust.input.pair.selected_second
      · exact hsc_can 7 (by omega)
      · exact hfc_can 7 (by omega)
    · by_cases hj20 : j ≤ 20
      · rw [h20 (by omega) hj20]; exact hmb_can (j - 1) (by omega) 7 (by omega)
      · rw [h23 (by omega) hj]; exact hsr_can (j - 21) (by omega) 7 (by omega)
  have ⟨hil_can, hil_abs⟩ := note_digest_r_input_abs rw_rec rp_rec sel_c hil
  have ⟨hanc_can, hanc_abs⟩ := tree_cur_r_abs rw_rec rp_rec sel_c hil (hil_can 7 (by omega)) hsib7
    24 24#usize rfl (by omega) p.anchor_root hanc_r
  have ⟨hop_can, hop_abs⟩ := out_pair_r_withdrawal_abs rw_rec rp_rec p.change_commitment op hptr hchg_r hop_r
  obtain ⟨hidx_lt, htrans_can, hlate_pub⟩ := late_append_facts { w := rw_rec, p := rp_rec } s op afterstate hfr_can hop_can hlate
  have hanc_canon : ∀ x ∈ p.anchor_root.val, CanonM31 x := canonM31_of_lt_n p.anchor_root hanc_can
  have hamt_canon : CanonM31 p.amount := by
    show p.amount.val < AspisV8R15.ExactTowerBase.P
    change p.amount.val < 2147483647; omega
  have hall_canon : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.change_commitment.val ++ [p.amount], CanonM31 x := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((((hx | hx) | rfl) | hx) | rfl)
    · exact hanc_canon x hx
    · exact hnul_can x hx
    · exact hasset_can
    · exact hchg_can x hx
    · exact hamt_canon
  have hamt_ne : absM31 p.amount ≠ 0 :=
    absM31PA_ne_zero_of_val_n (by omega) (by omega)
  rw [← hps] at htrans_can
  obtain ⟨out, hout, hparse⟩ := public_bytes_withdrawal_parsePublic p compiled.public_statement
    hall_canon htrans_can hamt_ne hflt hfee
  let x := pubOfWithdrawal p compiled
  let w : SpendRelation.Wspend := {
    inputValue := ⟨w_rust.input.pair.value.val, hinlt⟩
    outputValue := ⟨p.amount.val, hamtlt⟩
    changeValue := ⟨w_rust.change.value.val, hchglt⟩
    sk := absDigestPA w_rust.input.pair.nullifier_key
    salt := absDigestPA w_rust.input.pair.salt
    path := pathOfRW rw_rec
    pair := absPairLeaf w_rust.input.pair.pair_leaf
    recipientOwner := fun _ => 0
    recipientSalt := fun _ => 0
    changeOwner := absDigestPA w_rust.change.owner_key
    changeSalt := absDigestPA w_rust.change.salt
  }
  have hw_eq : w = absWitnessWithdrawal p w_rust := by
    dsimp only [w, absWitnessWithdrawal]
    congr 1
    · exact Fin.ext (absVal30_val _ hinlt).symm
    · exact Fin.ext (absVal30_val _ hamtlt).symm
    · exact Fin.ext (absVal30_val _ hchglt).symm
  have hx_anc : x.anchor = absDigestPA p.anchor_root :=
    array8ToDigest_eq_absDigestPA_n p.anchor_root
  have hx_nul : x.nullifier = absDigestPA p.nullifier :=
    array8ToDigest_eq_absDigestPA_n p.nullifier
  have hx_chg : x.change = absDigestPA p.change_commitment :=
    array8ToDigest_eq_absDigestPA_n p.change_commitment
  have hx_npi : x.nextPairIndex = s.next_pair_index.val := by
    simp [x, pubOfWithdrawal, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trLiveSnapshot, absIndex]
  have hx_sfr : ∀ lvl : Fin 20, x.snapshotFrontier lvl = absDigestPA (s.frontier[lvl.val]!) := by
    intro lvl
    have : x.snapshotFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt s.frontier lvl) i) := by
      simp [x, pubOfWithdrawal, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trLiveSnapshot, absFrontier]; rfl
    rw [this]; exact array20ToFrontier_eq_absDigestPA_n s.frontier lvl
  have hx_nr : x.nextRoot = absDigestPA afterstate.next_root := by
    have : x.nextRoot = fun i : Fin 8 => absM31 (arrayAt afterstate.next_root i) := by
      simp [x, pubOfWithdrawal, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trAfterstate]; rfl
    rw [this]; exact array8ToDigest_eq_absDigestPA_n afterstate.next_root
  have hx_nfr : ∀ lvl : Fin 20, x.nextFrontier lvl = absDigestPA (afterstate.next_frontier[lvl.val]!) := by
    intro lvl
    have : x.nextFrontier lvl = fun i : Fin 8 => absM31 (arrayAt (arrayAt afterstate.next_frontier lvl) i) := by
      simp [x, pubOfWithdrawal, hps, SemanticPublicWire.toPublic, withdrawalWire, trLatePublic, trAfterstate, absFrontier]; rfl
    rw [this]; exact array20ToFrontier_eq_absDigestPA_n afterstate.next_frontier lvl
  have ⟨hnoncarry, hnr_eq, hnf_eq⟩ := hlate_pub x hx_npi hx_sfr hx_nr hx_nfr
  have hpath0_bit : (w.path 0).1 = w_rust.input.pair.selected_second := by
    show (rw_rec.bits[0]! != 0#u32) = w_rust.input.pair.selected_second
    rw [hwb0]; cases w_rust.input.pair.selected_second <;> rfl
  have hpath0_sib : (w.path 0).2 = if (w.path 0).1 then w.pair.firstCommitment else w.pair.secondCommitment := by
    rw [hpath0_bit]
    show absDigestPA (rw_rec.sibs[0]!) = _
    rw [hws0]; cases w_rust.input.pair.selected_second <;> rfl
  have hsel_abs : w.pair.selectedCommitment (w.path 0).1 = absDigestPA sel_c := by
    rw [hpath0_bit]
    unfold PoolV1PairLeafWitnessV1.selected_commitment at hsel
    cases hss : w_rust.input.pair.selected_second
    · rw [hss, if_neg (by decide)] at hsel
      have := Result.ok_injective hsel; subst this; rfl
    · rw [hss, if_pos rfl] at hsel
      have := Result.ok_injective hsel; subst this; rfl
  have ⟨hp_valid, hp_spend⟩ := require_selected_spendable_facts _ _ hspend
  have hinput_comm : absDigestPA sel_c =
      R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : M31Exact) x.assetId w.salt := by
    rw [hil_abs, hwsk, hwin, hpass, hwsalt]; rfl
  have hrspend : SpendRelation.Rspend x w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact withdrawal_canonical (trWithdrawalPublic p) (trLatePublic compiled.public_statement) hamt_ne hflt hfee
    · refine ⟨hp_valid, by rw [hpath0_bit]; exact hp_spend, by rw [hsel_abs, hinput_comm],
        hpath0_sib, ?_, ?_⟩
      · rw [hx_nul, (note_digest_r_nullifier_abs rw_rec rp_rec p.nullifier hnul_r).2, hwsk, hwsalt]
      · rw [hx_anc, hanc_abs, hinput_comm]; rfl
    · exact hcons
    · rw [hx_chg, (change_dr_abs rw_rec rp_rec p.change_commitment hchg_r).2,
        hwchgo, hwchg, hpass, hwchgs]; rfl
    · rfl
    · refine ⟨absDigestPA op, ?_, hnr_eq, hnf_eq⟩
      show some (R0P.nodeCompress x.change (fun _ => 0)) = some (absDigestPA op)
      rw [hx_chg, hop_abs]
  have hwh : PublicWitnessW14.WalletHonest20 x w := by
    refine ⟨⟨⟨⟨hrspend, hin0,
        fun hv => by simp [x, pubOfWithdrawal, SemanticPublicWire.toPublic, withdrawalWire] at hv,
        fun r hr => by simp [x, pubOfWithdrawal, SemanticPublicWire.toPublic, withdrawalWire] at hr,
        ?_, hpool, hdom, ?_⟩,
      by rw [hx_npi]; omega⟩, hnoncarry⟩, by rw [hx_npi]; exact hidx_lt⟩
    · rw [hx_chg]
      exact absM31PA_ne_zero_of_val_n (lt_pM25_of_canonM31_n p.change_commitment hchg_can 7 (by omega)) hwallet
    · intro d hd
      have hd' : d = p.destination_token_account.val.map byteAbs := (Option.some.inj hd).symm
      subst hd'; exact hdest
  rw [hw_eq] at hwh
  exact ⟨out, hout, hparse, hwh⟩

/-- Derivation of G37's `CompileReturn32` statement directly from the two explicit-witness
theorems `compile_transfer_to_walletHonest20` and `compile_withdrawal_to_walletHonest20`. -/
theorem compileReturn32_to_walletHonest20_named
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hwallet : WalletBuilt payment) :
    ∃ out x w,
      r0.Public.public_bytes (I3.publicOf32 payment compiled) = ok (.Ok out) ∧
      SemanticPublicWire.parsePublic (out.val.map byteAbs) = some x ∧
      PublicWitnessW14.WalletHonest20 x w := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w_rust, ctx, s, hcompile⟩ := hcomp
    obtain ⟨out, hout, hparse, hwh⟩ :=
      compile_transfer_to_walletHonest20 p w_rust ctx s compiled hcompile hwallet
    exact ⟨out, pubOfTransfer p compiled, absWitnessTransfer w_rust, hout, hparse, hwh⟩
  | Withdrawal p =>
    obtain ⟨w_rust, ctx, s, hcompile⟩ := hcomp
    obtain ⟨out, hout, hparse, hwh⟩ :=
      compile_withdrawal_to_walletHonest20 p w_rust ctx s compiled hcompile hwallet
    exact ⟨out, pubOfWithdrawal p compiled, absWitnessWithdrawal p w_rust, hout, hparse, hwh⟩

#print axioms compile_transfer_to_walletHonest20
#print axioms compile_withdrawal_to_walletHonest20
#print axioms compileReturn32_to_walletHonest20_named

end AspisRefine.G37
