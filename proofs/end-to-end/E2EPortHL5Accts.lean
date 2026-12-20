import E2EPortHL5Lane

/-!
# E2EPortHL5Accts: the nine-slot decomposition of the initialize accounts, native and SPL

`Done slots A cps` says that the log `A` is the concatenation of one segment per slot (newest first in `slots`), each of shape
`SlotOK`, and `cps` the list of the slots' `created` entries.  `acctsN_shape` / `acctsS_shape`: a successful run of
`create_native_initialize_accounts_v1` / `create_initialize_accounts_v1` with the logged Solana runtime from the empty log yields
`log = A ++ T` (`T` the vault-creation entries), `Done` for the nine slots (master first, then lanes `0` to `7`) and `created = cps`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def Done (sys : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (po : solana_pubkey.Pubkey)
    (payIdx : Usize) :
    List (Usize × Usize) → List (CallRecord RS) → List (Option account_write.AccountCopyV1) → Prop
  | [], A, cps => A = [] ∧ cps = []
  | (i, n) :: rest, A, cps => ∃ A' S cps' cp, A = A' ++ S ∧ cps = cps' ++ [cp] ∧
      Done sys accounts po payIdx rest A' cps' ∧ SlotOK sys accounts po payIdx i n S cp

def Prog (sys : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (po : solana_pubkey.Pubkey)
    (payIdx : Usize) (slots : List (Usize × Usize)) (cps : List (Option account_write.AccountCopyV1)) (st : LS) : Prop :=
  ∃ A, st.2 = A ∧ Done sys accounts po payIdx slots A cps

def ProgV (sys : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (po : solana_pubkey.Pubkey)
    (payIdx : Usize) (slots : List (Usize × Usize)) (cps : List (Option account_write.AccountCopyV1)) (st : LS) : Prop :=
  ∃ A T, st.2 = A ++ T ∧ Done sys accounts po payIdx slots A cps

theorem vault_progV {sys : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {po : solana_pubkey.Pubkey} {payIdx : Usize} {slots : List (Usize × Usize)}
    {cps : List (Option account_write.AccountCopyV1)} {st st' : LS}
    (hcur : Prog sys accounts po payIdx slots cps st) (hpre : st.2 <+: st'.2) :
    ProgV sys accounts po payIdx slots cps st' := by
  obtain ⟨A, hA, hD⟩ := hcur
  obtain ⟨T, hT⟩ := hpre
  exact ⟨A, T, by rw [← hT, hA], hD⟩

theorem appendCall_prefix {R A : Type} {before : R} {log : List (CallRecord R)}
    {call : Result (A × R)} {record : R → R → A → CallRecord R} {a : A} {st' : R × List (CallRecord R)}
    (h : appendCall before log call record = .ok (a, st')) : ∃ x, st'.2 = log ++ [x] := by
  unfold appendCall at h
  obtain ⟨⟨a', after⟩, _, h⟩ := bindInv h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨_, rfl⟩

theorem logPrefixPres {R : Type} (inst : processor.PoolCpiRuntimeV1 R) (L : List (CallRecord R)) :
    OkPres (logged inst) (fun st : R × List (CallRecord R) => L <+: st.2) where
  inv := by
    intro st i infos r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke st.1 i infos) (fun b a x => CallRecord.invoke b a i infos x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invS := by
    intro st i infos seeds r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_signed st.1 i infos seeds) (fun b a x => CallRecord.invoke_signed b a i infos seeds x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invC := by
    intro st i infos k r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_copy_v1 st.1 i infos k) (fun b a x => CallRecord.invoke_copy_v1 b a i infos k x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invC2 := by
    intro st i infos k1 k2 r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_copy_two_v1 st.1 i infos k1 k2) (fun b a x => CallRecord.invoke_copy_two_v1 b a i infos k1 k2 x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invSC := by
    intro st i infos seeds k r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_v1 st.1 i infos seeds k) (fun b a x => CallRecord.invoke_signed_copy_v1 b a i infos seeds k x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invSCO := by
    intro st i infos seeds k1 k2 r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_owner_and_account_v1 st.1 i infos seeds k1 k2) (fun b a x => CallRecord.invoke_signed_copy_owner_and_account_v1 b a i infos seeds k1 k2 x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)
  invSC2 := by
    intro st i infos seeds k1 k2 r st' h hp _
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_two_v1 st.1 i infos seeds k1 k2) (fun b a x => CallRecord.invoke_signed_copy_two_v1 b a i infos seeds k1 k2 x) = Result.ok (r, st') := h
    obtain ⟨x, hx⟩ := appendCall_prefix h'
    show L <+: st'.2
    rw [hx]; exact hp.trans (List.prefix_append _ _)

/-! ### N -/

theorem lane_stepN (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st st' : LS} {r}
    {s : Usize × Usize} {slots : List (Usize × Usize)} {cps : List (Option account_write.AccountCopyV1)}
    (hcur : Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX (s :: slots) cps st)
    (hm : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∀ created, r = .Ok created →
      Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX
        ((Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane, 768#usize) :: s :: slots)
        (cps ++ [created.2]) st' := by
  intro hr created hc
  obtain ⟨S, hS, hok⟩ := laneN_shape eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  exact ⟨A ++ S, by rw [hS, hA], A, S, cps, created.2, rfl, rfl, hD, hok created hc⟩

theorem lane_step0N (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st st' : LS} {r}
    (hcur : Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX [] [] st) (hpo : po = none)
    (hm : pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∀ created, r = .Ok created →
      Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX
        [(Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane, 768#usize), (pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)]
        ([none] ++ [created.2]) st' := by
  intro hr created hc
  obtain ⟨S, hS, hok⟩ := laneN_shape eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  obtain ⟨hA0, hc0⟩ := hD
  subst hA0
  exact ⟨S, by rw [hS, hA]; simp, [], S, [none], created.2, by simp, rfl,
    ⟨[], [], [], none, by simp, by simp, ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, hok created hc⟩

theorem master_stepN (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {st st' : LS} {r} {payer account sysacct : solana_account_info.AccountInfo} {p : solana_pubkey.Pubkey}
    {seeds : Slice (Slice U8)}
    (hcur : Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX [] [] st)
    (hia : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok account)
    (hip : Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX = .ok payer)
    (hm : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer p account sysacct
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES program_id seeds = .ok (r, st')) :
    resOk r → ∀ oc, r = .Ok oc →
      Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX [(pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)] [some oc.2] st' := by
  intro hr oc hc
  obtain ⟨⟨S, hS, hseg⟩, hf1, hf2⟩ := prim_shape' eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  obtain ⟨hA0, hc0⟩ := hD
  subst hA0
  exact ⟨S, by rw [hS, hA]; simp, [], S, [], some oc.2, by simp, by simp, ⟨rfl, rfl⟩,
    Or.inr ⟨account, payer, rfl, hia, hip, hseg, hf1, hf2⟩⟩

syntax "acallN" : tactic
syntax "aleafN" : tactic

set_option hygiene false in
macro_rules | `(tactic| acallN) => `(tactic| (have hP := lane_stepN eqRow hB hSys hcur hm))
set_option hygiene false in
macro_rules | `(tactic| acallN) => `(tactic| (have hP := lane_step0N eqRow hB hSys hcur rfl hm))
set_option hygiene false in
macro_rules | `(tactic| acallN) => `(tactic| (have hP := master_stepN eqRow hB hSys hcur (by assumption) (by assumption) hm))
set_option hygiene false in
macro_rules | `(tactic| acallN) => `(tactic| (have hP := fun hr => vault_progV hcur (processor_initialize_native_vault_account_pres (logPrefixPres solana _) (List.prefix_refl _) hm hr)))
set_option hygiene false in
macro_rules | `(tactic| aleafN) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   first | exact (hr : False).elim | exact absurd hr (by assumption)))
set_option hygiene false in
macro_rules | `(tactic| aleafN) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   obtain ⟨A, T, hS, hD⟩ := hcur
   exact ⟨_, rfl, A, T, _, hS, hD, rfl⟩))

set_option hygiene false in
macro "astepN" : tactic => `(tactic|
  first
  | aleafN
  | (replace h := bindInv h
     obtain ⟨_a, hm, h⟩ := h
     try acallN
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars)
     try (first | (have hcur := hP trivial _ rfl; clear hP) | (have hcur := hP trivial; clear hP)))
  | (split at h; subst_vars; try (first | (have hcur := hP trivial _ rfl; clear hP) | (have hcur := hP trivial; clear hP)))
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 4000000 in
theorem acctsN_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} (rent : solana_rent.Rent) {rt : RS} {r} {st' : LS}
    (h : pair_forest.create_native_initialize_accounts_v1 (logged solana) program_id accounts plan rent (rt, []) = .ok (r, st')) :
    resOk r → ∃ cr, r = .Ok cr ∧ ∃ A T cps, st'.2 = A ++ T ∧
      Done system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX [(Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize, 768#usize), (pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)] A cps ∧ cr.created.val = cps := by
  intro hr
  have hcur : Prog system accounts program_id pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX [] [] (rt, []) := ⟨[], rfl, rfl, rfl⟩
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  repeat' astepN

/-! ### S -/

theorem lane_stepS (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st st' : LS} {r}
    {s : Usize × Usize} {slots : List (Usize × Usize)} {cps : List (Option account_write.AccountCopyV1)}
    (hcur : Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX (s :: slots) cps st)
    (hm : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∀ created, r = .Ok created →
      Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX
        ((Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane, 768#usize) :: s :: slots)
        (cps ++ [created.2]) st' := by
  intro hr created hc
  obtain ⟨S, hS, hok⟩ := laneS_shape eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  exact ⟨A ++ S, by rw [hS, hA], A, S, cps, created.2, rfl, rfl, hD, hok created hc⟩

theorem lane_step0S (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize} {po : Option solana_pubkey.Pubkey} {st st' : LS} {r}
    (hcur : Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX [] [] st) (hpo : po = none)
    (hm : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) program_id accounts plan lane po st = .ok (r, st')) :
    resOk r → ∀ created, r = .Ok created →
      Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX
        [(Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane, 768#usize), (pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)]
        ([none] ++ [created.2]) st' := by
  intro hr created hc
  obtain ⟨S, hS, hok⟩ := laneS_shape eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  obtain ⟨hA0, hc0⟩ := hD
  subst hA0
  exact ⟨S, by rw [hS, hA]; simp, [], S, [none], created.2, by simp, rfl,
    ⟨[], [], [], none, by simp, by simp, ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, hok created hc⟩

theorem master_stepS (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {st st' : LS} {r} {payer account sysacct : solana_account_info.AccountInfo} {p : solana_pubkey.Pubkey}
    {seeds : Slice (Slice U8)}
    (hcur : Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX [] [] st)
    (hia : Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok account)
    (hip : Slice.index_usize accounts pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX = .ok payer)
    (hm : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) st payer p account sysacct
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES program_id seeds = .ok (r, st')) :
    resOk r → ∀ oc, r = .Ok oc →
      Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX [(pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)] [some oc.2] st' := by
  intro hr oc hc
  obtain ⟨⟨S, hS, hseg⟩, hf1, hf2⟩ := prim_shape' eqRow hB hSys hm hr
  obtain ⟨A, hA, hD⟩ := hcur
  obtain ⟨hA0, hc0⟩ := hD
  subst hA0
  exact ⟨S, by rw [hS, hA]; simp, [], S, [], some oc.2, by simp, by simp, ⟨rfl, rfl⟩,
    Or.inr ⟨account, payer, rfl, hia, hip, hseg, hf1, hf2⟩⟩

syntax "acallS" : tactic
syntax "aleafS" : tactic

set_option hygiene false in
macro_rules | `(tactic| acallS) => `(tactic| (have hP := lane_stepS eqRow hB hSys hcur hm))
set_option hygiene false in
macro_rules | `(tactic| acallS) => `(tactic| (have hP := lane_step0S eqRow hB hSys hcur rfl hm))
set_option hygiene false in
macro_rules | `(tactic| acallS) => `(tactic| (have hP := master_stepS eqRow hB hSys hcur (by assumption) (by assumption) hm))
set_option hygiene false in
macro_rules | `(tactic| acallS) => `(tactic| (have hP := fun hr => vault_progV hcur (processor_initialize_vault_account_pres (logPrefixPres solana _) (List.prefix_refl _) hm hr)))
set_option hygiene false in
macro_rules | `(tactic| aleafS) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   first | exact (hr : False).elim | exact absurd hr (by assumption)))
set_option hygiene false in
macro_rules | `(tactic| aleafS) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   obtain ⟨A, T, hS, hD⟩ := hcur
   exact ⟨_, rfl, A, T, _, hS, hD, rfl⟩))

set_option hygiene false in
macro "astepS" : tactic => `(tactic|
  first
  | aleafS
  | (replace h := bindInv h
     obtain ⟨_a, hm, h⟩ := h
     try acallS
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars)
     try (first | (have hcur := hP trivial _ rfl; clear hP) | (have hcur := hP trivial; clear hP)))
  | (split at h; subst_vars; try (first | (have hcur := hP trivial _ rfl; clear hP) | (have hcur := hP trivial; clear hP)))
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 4000000 in
theorem acctsS_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {rt : RS} {r} {st' : LS}
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) program_id accounts plan (rt, []) = .ok (r, st')) :
    resOk r → ∃ cr, r = .Ok cr ∧ ∃ A T cps, st'.2 = A ++ T ∧
      Done system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX [(Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize, 768#usize), (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize, 768#usize), (pair_forest.FOREST_MASTER_ACCOUNT_INDEX, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES)] A cps ∧ cr.created.val = cps := by
  intro hr
  have hcur : Prog system accounts program_id pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX [] [] (rt, []) := ⟨[], rfl, rfl, rfl⟩
  unfold pair_forest.create_initialize_accounts_v1 at h
  repeat' astepS

end AspisE2E.PortH.L5
