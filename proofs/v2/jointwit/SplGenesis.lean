import funds11.NonVacuity

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open Funds2.RuntimeRows24 Funds3.WholeDispatch24 Funds5 Funds5P Funds10
open Funds11 Funds11.NonVacuity Compose.Step3.Capture
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem count_eq {a : Slice AI} {n : Usize}
    (h : require_exact_account_count a n = .ok (.Ok ())) :
    a.val.length = n.val := by
  unfold require_exact_account_count at h
  by_cases ne : (a.len != n) = true
  · rw [ite_eq_left ne] at h
    dsimp only at h
    split at h <;> cases Result.ok_injective h
  · have eq : a.len = n := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ne)
    simpa [Slice.len] using congrArg UScalar.val eq

/-- After successful dispatch the vault index exists. Thus the universal
condition on the initial SPL copy applies to an actual account. -/
theorem genesis_copy {p sys cb cl before start token system inc sv initialCopy v}
    (g : As2iGenesis24 p sys (.spl token system inc sv initialCopy) v cb cl before start) :
    initialCopy = start sv.vaultKey := by
  obtain ⟨a, ix, _, top, _, magic, vaultAt, _⟩ := g.exec
  obtain ⟨_, len, dispatch⟩ := process_instruction_complete_dispatch _ _ _ top
  have route := dispatch_pool_instruction_v1_exact _ _ _ len dispatch
  rw [magic] at route
  obtain ⟨r, ⟨⟩, _, run⟩ := route
  unfold process_pair_forest_initialize_w24 at run
  takeTry run init decoded
  takeCall run native kind
  cases native with
  | true =>
    simp only [↓reduceIte] at run
    takeTry run u count
    cases u
    have size : a.val.length = 12 := by simpa [W24_INIT_NATIVE_ACCOUNTS] using count_eq count
    have ix9 : 9 < a.val.length := by omega
    have at9 : a[9#usize]? = some (a.val[9]'ix9) := List.getElem?_eq_getElem ix9
    exact Bool.noConfusion (vaultAt init true (a.val[9]'ix9) decoded kind
      (by simp only [↓reduceIte, Slice.index_usize, at9])).2.1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    takeTry run u count
    cases u
    have size : a.val.length = 14 := by simpa [W24_INIT_SPL_ACCOUNTS] using count_eq count
    have ix10 : 10 < a.val.length := by omega
    have at10 : a[10#usize]? = some (a.val[10]'ix10) := List.getElem?_eq_getElem ix10
    exact (vaultAt init false (a.val[10]'ix10) decoded kind
      (by simp only [Bool.false_eq_true, ↓reduceIte, Slice.index_usize, at10])).2.2.2.2.2

/-- The vault in the captured custody specification already contains the
balance immediately before withdrawal. -/
theorem snapshot_genesis_balance {cb cl before start inc v} (s : PoolPubkeyBytesRow)
    (g : As2iGenesis24 (pk s program) (keyAt s 6) (step3CustodySpec s inc)
      v cb cl before start) :
    cash ⟨(keys s).vault, false⟩ start = 970000 := by
  have eq : copyAt s 12 = start (keys s).vault := genesis_copy g
  change balance (start (keys s).vault) = _
  rw [← eq]
  exact (Sample.as_balance Sample.before_vault (pk s Sample.pk_token) 2039280#u64).trans
    Sample.observed_deltas.1

theorem no_empty_genesis {cb cl before start inc v} (s : PoolPubkeyBytesRow)
    (zero : cash ⟨(keys s).vault, false⟩ start = 0) :
    ¬ As2iGenesis24 (pk s program) (keyAt s 6) (step3CustodySpec s inc)
      v cb cl before start := by
  intro g
  exact (by decide : (0 : Nat) ≠ 970000) (zero.symm.trans (snapshot_genesis_balance s g))

#print axioms genesis_copy
#print axioms snapshot_genesis_balance
#print axioms no_empty_genesis
end V2.JointWitness
