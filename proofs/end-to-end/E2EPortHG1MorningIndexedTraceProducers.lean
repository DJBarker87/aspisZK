import E2EPortHG1MorningIndexedProducerAssembly
import E2EPortHL5Skip

/-! Keep the producing signed copy records in the successful initializer decomposition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section


namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1

private theorem wrapping_add_1_k (k : Nat) (hk : k < 8) :
    Std.Usize.wrapping_add 1#usize (Usize.ofNatCore k (by scalar_tac)) =
      Usize.ofNatCore (1 + k) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  have hSz : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1]
  have hkV : (Usize.ofNatCore k (by scalar_tac)).val = k := rfl
  have h1kV : (Usize.ofNatCore (1 + k) (by scalar_tac)).val = 1 + k := rfl
  rw [hkV, h1kV, Nat.mod_eq_of_lt (by omega)]

private def isPool : Entry RS → Bool
  | .pool _ => true
  | _ => false

private theorem cpi_eq {cpi wr log : List (Entry RS)}
    (hs : log = cpi ++ wr) (hc : ∀ e ∈ cpi, ∃ c, e = .pool c)
    (hw : ∀ e ∈ wr, ∃ a st sp sl res, e = .WRITE a st sp sl res)
    {pre : List (CallRecord RS)} {ac : Slice solana_account_info.AccountInfo}
    {cr : pair_forest.InitializeCreatedV1} {im : Array U8 384#usize}
    {imgs : Slice (Array U8 768#usize)}
    (h : initializeWrites ac cr im imgs (pre.map Entry.pool) = .ok (.Ok (), log)) :
    cpi = pre.map Entry.pool := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hLog⟩ :=
    initializeWrites_exact_entries ac cr im imgs (pre.map Entry.pool) log h
  have h₁ : cpi.filter isPool = cpi := List.filter_eq_self.mpr (by
    intro e he; obtain ⟨_, rfl⟩ := hc e he; rfl)
  have h₂ : wr.filter isPool = [] := List.filter_eq_nil_iff.mpr (by
    intro e he; obtain ⟨_, _, _, _, _, rfl⟩ := hw e he; simp [isPool])
  have h₃ : (pre.map Entry.pool).filter isPool = pre.map Entry.pool :=
    List.filter_eq_self.mpr (by intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl)
  have he := congrArg (List.filter isPool) (hs.symm.trans hLog)
  simpa only [List.filter_append, h₁, h₂, h₃, List.filter_cons, isPool, Bool.false_eq_true,
    ↓reduceIte, List.filter_nil, List.append_nil] using he

theorem initialize_slots_indexed
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hB : SystemBuilders12) {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    {cpi wr : List (Entry Unit)}
    (hs : log = cpi ++ wr) (hc : ∀ e ∈ cpi, ∃ c, e = .pool c)
    (hw : ∀ e ∈ wr, ∃ a st sp sl res, e = .WRITE a st sp sl res) :
    processor.require_unique_accounts accounts = .ok (.Ok ()) ∧
    ∃ (pay : Usize) (cr : pair_forest.InitializeCreatedV1) (A T : List (CallRecord RS)),
      (9 ≤ pay.val ∧ pay.val < 13) ∧
      cpi = (A ++ T).map Entry.pool ∧
      Done system accounts pool pay slots9 A cr.created.val ∧
      IndexedInitCopiesProduced accounts cr.created.val (A ++ T) ∧
      pair_forest.require_initialize_accounts_zeroed_v1 pool accounts cr rent = .ok (.Ok ()) := by
  unfold initializeTrace at hSrc
  obtain ⟨b, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
  cases b with
  | true =>
    simp only [↓reduceIte] at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfDec with
    | Break _ =>
      dsimp only at hSrc
      obtain ⟨rFR, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1
      rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
      dsimp only at hSrc
      unfold nativeInitializeTrace at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf0 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cfU with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
        rw [← try_branch_continue_inv rU () hcfU]; exact hrU
      dsimp only at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf2 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
      dsimp only at hSrc
      obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
      dsimp only at hSrc
      obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
      dsimp only at hSrc
      obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
      dsimp only at hSrc
      obtain ⟨rZ, hZero, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
      dsimp only at hSrc
      obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
      have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
      have hLWEq : lW = log := hEnd.2
      subst hRWOk; subst lW
      unfold create_native_initialize_accounts_v1Trace at hCr
      obtain ⟨pre, hRun, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
      simp only [List.nil_append] at hCpiEq
      subst hCpiEq
      have hx := cpi_eq hs hc hw hW
      obtain ⟨cr, hEq, A, T, cps, hAT, hD, hcps⟩ := acctsN_shape eqRow hB hSys rent hRun trivial
      obtain ⟨actual, observed, copies, producers, matchedCopies⟩ := native_init_copies_indexed clone rent hRun trivial
      cases observed
      cases hEq
      change pre = A ++ T at hAT
      rw [← matchedCopies, hAT] at producers
      rw [hAT] at hx
      unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at hD
      have ha0 : Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := wrapping_add_1_k 0 (by decide)
      have ha1 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := wrapping_add_1_k 1 (by decide)
      have ha2 : Std.Usize.wrapping_add 1#usize 2#usize = 3#usize := wrapping_add_1_k 2 (by decide)
      have ha3 : Std.Usize.wrapping_add 1#usize 3#usize = 4#usize := wrapping_add_1_k 3 (by decide)
      have ha4 : Std.Usize.wrapping_add 1#usize 4#usize = 5#usize := wrapping_add_1_k 4 (by decide)
      have ha5 : Std.Usize.wrapping_add 1#usize 5#usize = 6#usize := wrapping_add_1_k 5 (by decide)
      have ha6 : Std.Usize.wrapping_add 1#usize 6#usize = 7#usize := wrapping_add_1_k 6 (by decide)
      have ha7 : Std.Usize.wrapping_add 1#usize 7#usize = 8#usize := wrapping_add_1_k 7 (by decide)
      rw [← hcps, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at hD
      exact ⟨hUniq, pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX, _, A, T,
        by unfold pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX; decide, hx, hD, producers, hZero⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf0 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfU with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
      rw [← try_branch_continue_inv rU () hcfU]; exact hrU
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf2 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf3, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf3 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf4, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf4 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf5, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf5 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
    dsimp only at hSrc
    obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
    dsimp only at hSrc
    obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
    dsimp only at hSrc
    obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
    dsimp only at hSrc
    obtain ⟨rZ, hZero, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
    dsimp only at hSrc
    obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
    have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
    have hLWEq : lW = log := hEnd.2
    subst hRWOk; subst lW
    unfold create_initialize_accounts_v1Trace at hCr
    obtain ⟨pre, hRun, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
    simp only [List.nil_append] at hCpiEq
    subst hCpiEq
    have hx := cpi_eq hs hc hw hW
    obtain ⟨cr, hEq, A, T, cps, hAT, hD, hcps⟩ := acctsS_shape eqRow hB hSys hRun trivial
    obtain ⟨actual, observed, copies, producers, matchedCopies⟩ := spl_init_copies_indexed clone hRun trivial
    cases observed
    cases hEq
    change pre = A ++ T at hAT
    rw [← matchedCopies, hAT] at producers
    rw [hAT] at hx
    unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES at hD
    have ha0 : Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := wrapping_add_1_k 0 (by decide)
    have ha1 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := wrapping_add_1_k 1 (by decide)
    have ha2 : Std.Usize.wrapping_add 1#usize 2#usize = 3#usize := wrapping_add_1_k 2 (by decide)
    have ha3 : Std.Usize.wrapping_add 1#usize 3#usize = 4#usize := wrapping_add_1_k 3 (by decide)
    have ha4 : Std.Usize.wrapping_add 1#usize 4#usize = 5#usize := wrapping_add_1_k 4 (by decide)
    have ha5 : Std.Usize.wrapping_add 1#usize 5#usize = 6#usize := wrapping_add_1_k 5 (by decide)
    have ha6 : Std.Usize.wrapping_add 1#usize 6#usize = 7#usize := wrapping_add_1_k 6 (by decide)
    have ha7 : Std.Usize.wrapping_add 1#usize 7#usize = 8#usize := wrapping_add_1_k 7 (by decide)
    rw [← hcps, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at hD
    exact ⟨hUniq, pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX, _, A, T,
      by unfold pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX; decide, hx, hD, producers, hZero⟩
#print axioms initialize_slots_indexed
end AspisE2E.PortH.L5
