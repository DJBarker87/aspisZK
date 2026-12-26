"""Stage the PIN-5 dependencies for FUNDS10: guarded SignedReadback,
JointExternalAgreement24, and legacy-axiom-free w24 theorems."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import subprocess
import sys

v2 = Path(__file__).resolve().parents[1]
out = Path('src')
pool, verifier = map(Path, sys.argv[1:])
if v2 in out.resolve().parents or out.resolve() in (v2, pool.resolve(), verifier.resolve()):
    sys.exit('Use a separate build directory')
for row in (v2 / 'pin18/pin18-raw-lean.sha256').read_text().splitlines():
    digest, path = row.split()
    if path.startswith('prover/'):
        continue
    raw = pool if path.startswith('pool/') else verifier
    if hashlib.sha256((raw / Path(path).name).read_bytes()).hexdigest() != digest:
        sys.exit('Unexpected PIN-5 input ' + path)

subprocess.run(
    [sys.executable, '-B', str(v2 / 'pin5/joint_externals_pin5.py'),
     '--mode', 'pool-verifier', str(pool), str(out / 'AspisV2Pool')],
    check=True,
)
for name in ('TypesExternal_Template', 'Types', 'FunsExternal_Template', 'Funs'):
    f = verifier / (name + '.lean')
    (out / 'AspisV2').mkdir(parents=True, exist_ok=True)
    shutil.copyfile(f, out / 'AspisV2' / f.name.replace('_Template', ''))
for script in ('library', 'library4'):
    subprocess.run([sys.executable, '-B', v2 / ('refine/' + script + '.py'), out], check=True)

for mod in ('funds/DoubleSpend', 'funds2/RuntimeRows24', 'funds2/MarkerUniqueness24',
            'funds2/VaultCustody24', 'funds5/Outer', 'funds5/Handlers'):
    f = Path(mod + '.lean')
    (out / f.parent).mkdir(exist_ok=True)
    shutil.copyfile(v2 / f, out / f)
# Reuse unchanged Genesis.lean from funds9 (namespace adjusted to V2.Funds10).
genesis_src = (v2 / 'funds9/Genesis.lean').read_text().replace('V2.Funds9', 'V2.Funds10')
(out / 'Genesis.lean').write_text(genesis_src)
for f in (v2 / 'funds10').glob('*.lean'):
    shutil.copyfile(f, out / f.name)


def lines(file, *spans):
    src = (v2 / (file + '.lean')).read_text().splitlines(keepends=True)
    return ''.join(''.join(src[i-1:j]) + '\n' for i, j in spans)


def replace_once(text, old, new, label):
    if text.count(old) != 1:
        sys.exit(f'Expected exactly 1 occurrence for {label}, found {text.count(old)}')
    return text.replace(old, new, 1)


# Reuse dispatch and exact call inversions without importing a probability model.
# V2-PIN-6: the Pool dispatch has four arms (AS2I, AS2D, AS2C, ASQ2); the exact-dispatch theorem is
# restated in funds10/dispatch6.txt (width-8 arms removed), everything else is the PIN-5 text.
(out / 'Dispatch.lean').write_text(
    'import funds2.RuntimeRows24\nopen V2.Funds2.RuntimeRows24\n' +
    lines('funds3/WholeDispatch24', (42, 48), (54, 176)) + (v2 / 'funds10/dispatch6.txt').read_text() +
    lines('funds3/WholeDispatch24', (394, 454)) +
    '#print axioms process_instruction_complete_dispatch\n'
    '#print axioms dispatch_pool_instruction_v1_exact\nend V2.Funds3.WholeDispatch24\n')

prep = 'funds5p/PrepVault'
calls_text = (
    'import funds5.Handlers\n' + lines(prep, (59, 69), (77, 77)).replace(' V2.Sound.Concrete', '') +
    'open V2.Funds2.RuntimeRows24\nabbrev State := PhysicalAccountState24\n' +
    lines('funds5/Selection', (68, 70)) +
    lines(prep, (1285, 1334), (1399, 1523), (1591, 1669), (1674, 1823),
          (2091, 2095), (2101, 2104), (2109, 2129), (2147, 2158), (2163, 2169)) +
    '#print axioms deposit_calls_exact\n#print axioms checkpoint_calls_exact\n'
    '#print axioms terminal_calls_exact\nend V2.Funds5P\n')
# V2-PIN-6: process_pair_forest_terminal_w24 reads the expiry slot of the decoded statement and returns
# `PaymentExpired` before every later call.  The two new calls and the new branch are skipped here; the
# conclusion of terminal_calls_exact is unchanged (the expiry facts are proved in expiry6/PoolExpiry6.lean).
calls_text = replace_once(
    calls_text,
    '  obtain ⟨master, lane⟩ := inputs\n  takeCall h withdrawal hw\n',
    '  obtain ⟨master, lane⟩ := inputs\n  takeCall h expirySlot hexpirySlot\n  takeCall h expiryWide hexpiryWide\n'
    '  split at h\n  · takeCall h expiredError hexpiredError\n    cases Result.ok_injective h\n'
    '  takeCall h withdrawal hw\n',
    'terminal_calls_exact expiry branch')
(out / 'Calls.lean').write_text(calls_text)

# Name the full conclusion of the adapter inversion for use in traces, and
# discharge JointSha256Agreement by rfl under pin5/joint_externals_pin5.py.
adapter = lines('funds5p/Pin3VerifierCpi', (1, 2), (37, 108), (158, 161), (165, 180),
                (191, 442), (448, 478), (763, 765), (770, 770))
adapter = adapter.replace('import AspisV2Pool.Funs\n', 'import AspisV2Pool.Funs\nimport AspisV2Pool.JointAliases\n', 1)
adapter = adapter.replace('Pin3VerifierCpi', 'Pin5VerifierCpi').replace('pin3_', 'pin5_')
old_sha_thm = """theorem pin5_cross_crate_binding_24_eq
    (hSha : JointSha256Agreement)
    (profile release pool domain : Array U8 32#usize)
    (output_lane : U8) (checkpoint_sequence live_sequence : U64)
    (payment_bytes : Array U8 316#usize) :
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence payment_bytes =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) := by
  unfold AspisV2.r1_pool_adapter_w24.binding_24 AspisV2.r1_pool_adapter_w24.sol_hash
    AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]
  rw [hSha.hashv_eq]
  congr 1
  funext h
  exact (hSha.to_bytes_eq h).symm"""
new_sha_thm = """/-- Both SHA-256 agreement fields hold definitionally (`rfl`) under
`pin5/joint_externals_pin5.py`. -/
theorem jointSha256Agreement : JointSha256Agreement :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem pin5_cross_crate_binding_24_eq
    (profile release pool domain : Array U8 32#usize)
    (output_lane : U8) (checkpoint_sequence live_sequence : U64)
    (payment_bytes : Array U8 316#usize) :
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence payment_bytes =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) := by
  unfold AspisV2.r1_pool_adapter_w24.binding_24 AspisV2.r1_pool_adapter_w24.sol_hash
    AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]"""
adapter = replace_once(adapter, old_sha_thm, new_sha_thm, 'pin5_cross_crate_binding_24_eq')
adapter = replace_once(
    adapter,
    '#print axioms pin5_cross_crate_binding_24_eq',
    '#print axioms jointSha256Agreement\n#print axioms pin5_cross_crate_binding_24_eq',
    'print jointSha256Agreement',
)
start = adapter.index('    Slice.len accounts = 7#usize')
end = adapter.index(' := by', start)
body = adapter[start:end]
param = adapter[adapter.index('    (program_id'):adapter.index('    (hOk : AspisV2.r1_pool_adapter')]
adapter = adapter.replace(body, '    Verified program_id accounts data retVec').replace(
    'theorem pin5_process_w24_sound', 'def Verified\n' + param + '    : Prop :=\n' + body +
    '\n\ntheorem pin5_process_w24_sound')
(out / 'Adapter.lean').write_text(adapter)

scope = runpy.run_path(str(v2 / 'funds5/scope_writes.py'))['scope_writes']
writes = scope((v2 / 'funds4/NativePoolHandlers24.lean').read_text())
writes = writes[writes.index('private theorem usize_mul_eq_ok'):writes.index('/-! ## 5. Refined')]
(out / 'Writes.lean').write_text(
    'import funds2.MarkerUniqueness24\nimport funds2.VaultCustody24\n' +
    lines('funds4/NativePoolHandlers24', (58, 64), (66, 66)) + writes +
    '#print axioms write_terminal_state_w24_s1_s2_and_vaults\n'
    '#print axioms validate_exact_native_deposit_delta_sound\n'
    'end V2.Funds4.NativePoolHandlers24\n')

# Patch SignedReadback to include SliceDistinctKeys24, InstructionAccountWritable24,
# and ai.executable = false, matching the guarded form of UnsignedCopyTwoCallReadbackProposed24
# (plus the explicit Agave cpi.rs:1013 non-executable condition), and discharge
# SliceDistinctKeys24 inside spl_settle_read from exact_five_withdrawal_accounts.
spl_text = lines('funds5/Spl', (42, 206))
old_signed = """def SignedReadback (m : AI) (a : Slice AI) (plan : vault.LegacyWithdrawalTransferPlanV1) (t : PhysicalAccountState24) : Prop :=
  ∀ infos back key v d,
    vault.exact_withdrawal_transfer_account_infos_v1 a = .ok (.Ok infos,back) →
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m.key = .ok key →
    let bump := Array.to_slice (Array.make 1#usize [plan.authority_bump])
    let seeds := Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED,key,bump])
    account_write.invoke_signed_copy_two_v1 plan.instruction (Array.to_slice infos)
      (Array.to_slice (Array.make 1#usize [seeds])) 0#usize 2#usize = .ok (.Ok (v,d)) →
    ∀ ai, Slice.index_usize (Array.to_slice infos) 0#usize = .ok ai → t ai.key = v"""

new_signed = """def SignedReadback (m : AI) (a : Slice AI) (plan : vault.LegacyWithdrawalTransferPlanV1) (t : PhysicalAccountState24) : Prop :=
  ∀ infos back key v d,
    vault.exact_withdrawal_transfer_account_infos_v1 a = .ok (.Ok infos,back) →
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m.key = .ok key →
    let bump := Array.to_slice (Array.make 1#usize [plan.authority_bump])
    let seeds := Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED,key,bump])
    account_write.invoke_signed_copy_two_v1 plan.instruction (Array.to_slice infos)
      (Array.to_slice (Array.make 1#usize [seeds])) 0#usize 2#usize = .ok (.Ok (v,d)) →
    ∀ ai, Slice.index_usize (Array.to_slice infos) 0#usize = .ok ai →
      SliceDistinctKeys24 (Array.to_slice infos) →
      InstructionAccountWritable24 plan.instruction ai →
      ai.executable = false →
      t ai.key = v"""
spl_text = replace_once(spl_text, old_signed, new_signed, 'SignedReadback')

old_spl_read = """theorem spl_settle_read {m plan t}
    (clones : PoolAccountInfoCloneRow24)
    (readback : SignedReadback m a plan t)
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ ai parsed, Slice.index_usize a 1#usize = .ok ai ∧
      vault.parse_legacy_token_account_v1 (t ai.key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount = plan.vault_after := by"""

new_spl_read = """theorem exact_withdrawal_transfer_account_infos_distinct_keys
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24)
    {slice : Slice AI} {infos : Array AI 5#usize}
    {back : core.result.Result (Array AI 5#usize) solana_program_error.ProgramError → Unit}
    (hExact : vault.exact_withdrawal_transfer_account_infos_v1 slice = .ok (.Ok infos, back)) :
    SliceDistinctKeys24 (Array.to_slice infos) := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at hExact
  takeCall hExact r5 hr5
  obtain ⟨t5, b5⟩ := r5
  cases t5 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hExact)).1
  | Ok five =>
    dsimp only [Aeneas.Std.uncurry] at hExact
    takeCall hExact a0 ha0; takeCall hExact c0 hc0
    takeCall hExact a1 ha1; takeCall hExact c1 hc1
    takeCall hExact a2 ha2; takeCall hExact c2 hc2
    takeCall hExact a3 ha3; takeCall hExact c3 hc3
    takeCall hExact a4 ha4; takeCall hExact c4 hc4
    have hvEq : infos = Array.make 5#usize [c0.1, c1.1, c2.1, c3.1, c4.1] :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hExact)).1).symm
    subst hvEq
    rw [clones a0 c0.1 c0.2 hc0, clones a1 c1.1 c1.2 hc1, clones a2 c2.1 c2.2 hc2,
        clones a3 c3.1 c3.2 hc3, clones a4 c4.1 c4.2 hc4]
    unfold vault.exact_five_withdrawal_accounts at hr5
    dsimp only at hr5
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨_, hr5⟩
    · split at hr5 <;> cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 x0 hx0; takeCall hr5 x1 hx1; takeCall hr5 x2 hx2
    takeCall hr5 x3 hx3; takeCall hr5 x4 hx4
    cases Result.ok_injective (ha1.symm.trans hx0)
    cases Result.ok_injective (ha0.symm.trans hx1)
    cases Result.ok_injective (ha2.symm.trans hx2)
    cases Result.ok_injective (ha3.symm.trans hx3)
    cases Result.ok_injective (ha4.symm.trans hx4)
    takeCall hr5 b01 hb01
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf01, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b02 hb02
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf02, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b03 hb03
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf03, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b04 hb04
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf04, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b12 hb12
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf12, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b13 hb13
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf13, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b14 hb14
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf14, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b23 hb23
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf23, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b24 hb24
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf24, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    takeCall hr5 b34 hb34
    rcases if_bool_cases hr5 with ⟨_, hr5⟩ | ⟨hf34, hr5⟩
    · takeCall hr5 pe hpe; cases (Prod.mk.inj (Result.ok_injective hr5)).1
    have h10 : a1.key ≠ a0.key := pubkey_eq_false_ne hEq (hf01 ▸ hb01)
    have h12 : a1.key ≠ a2.key := pubkey_eq_false_ne hEq (hf02 ▸ hb02)
    have h13 : a1.key ≠ a3.key := pubkey_eq_false_ne hEq (hf03 ▸ hb03)
    have h14 : a1.key ≠ a4.key := pubkey_eq_false_ne hEq (hf04 ▸ hb04)
    have h02 : a0.key ≠ a2.key := pubkey_eq_false_ne hEq (hf12 ▸ hb12)
    have h03 : a0.key ≠ a3.key := pubkey_eq_false_ne hEq (hf13 ▸ hb13)
    have h04 : a0.key ≠ a4.key := pubkey_eq_false_ne hEq (hf14 ▸ hb14)
    have h23 : a2.key ≠ a3.key := pubkey_eq_false_ne hEq (hf23 ▸ hb23)
    have h24 : a2.key ≠ a4.key := pubkey_eq_false_ne hEq (hf24 ▸ hb24)
    have h34 : a3.key ≠ a4.key := pubkey_eq_false_ne hEq (hf34 ▸ hb34)
    exact sliceDistinctKeys24_array5 h10.symm h02 h03 h04 h12 h13 h14 h23 h24 h34

theorem spl_settle_read {m plan t}
    (hEq : PoolPubkeyEqRow)
    (clones : PoolAccountInfoCloneRow24)
    (readback : SignedReadback m a plan t)
    (hWritable : ∀ ai, Slice.index_usize a 1#usize = .ok ai → InstructionAccountWritable24 plan.instruction ai)
    (hNonExec : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.executable = false)
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ ai parsed, Slice.index_usize a 1#usize = .ok ai ∧
      vault.parse_legacy_token_account_v1 (t ai.key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount = plan.vault_after := by"""
spl_text = replace_once(spl_text, old_spl_read, new_spl_read, 'spl_settle_read header')

old_read_line = '  have read := readback _ _ _ _ _ hpair hseed1 hcopies'
new_read_line = '  have hDist := exact_withdrawal_transfer_account_infos_distinct_keys hEq clones hpair\n  have read := readback _ _ _ _ _ hpair hseed1 hcopies'
spl_text = replace_once(spl_text, old_read_line, new_read_line, 'spl_settle_read hDist')

old_post = '  have post := read a0 firstIndex'
new_post = '  have post := read a0 firstIndex hDist (hWritable a0 ha0) (hNonExec a0 ha0)'
spl_text = replace_once(spl_text, old_post, new_post, 'spl_settle_read call')

old_spl_debit = """theorem spl_debit {m plan t mint key dst auth amount balance destBalance decimals bump}
    (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount balance
      destBalance decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ parsed, vault.parse_legacy_token_account_v1 (t key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount.val + amount.val * splUnitScale decimals = balance.val := by
  obtain ⟨ai,parsed,ha,hp,eq⟩ := spl_settle_read clones readback h"""

new_spl_debit = """theorem spl_debit {m plan t mint key dst auth amount balance destBalance decimals bump}
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (hWritable : ∀ ai, Slice.index_usize a 1#usize = .ok ai → InstructionAccountWritable24 plan.instruction ai)
    (hNonExec : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.executable = false)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount balance
      destBalance decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ parsed, vault.parse_legacy_token_account_v1 (t key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount.val + amount.val * splUnitScale decimals = balance.val := by
  obtain ⟨ai,parsed,ha,hp,eq⟩ := spl_settle_read hEq clones readback hWritable hNonExec h"""
spl_text = replace_once(spl_text, old_spl_debit, new_spl_debit, 'spl_debit')

balances_text = lines('funds5/Balances', (16, 131))
old_sb = """theorem signed_balance {m plan t mint key dst auth amount before dstBefore decimals bump}
    (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount before
      dstBefore decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    balance (t key) + amount.val * splUnitScale decimals = before.val := by
  obtain ⟨_,parse,delta⟩ := spl_debit clones readback source planned h"""

new_sb = """theorem signed_balance {m plan t mint key dst auth amount before dstBefore decimals bump}
    (hEq : PoolPubkeyEqRow) (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (hWritable : ∀ ai, Slice.index_usize a 1#usize = .ok ai → InstructionAccountWritable24 plan.instruction ai)
    (hNonExec : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.executable = false)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount before
      dstBefore decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    balance (t key) + amount.val * splUnitScale decimals = before.val := by
  obtain ⟨_,parse,delta⟩ := spl_debit hEq clones readback source hWritable hNonExec planned h"""
balances_text = replace_once(balances_text, old_sb, new_sb, 'signed_balance')

# Place the PrepVault slice_index_array5/distinct-keys helpers BEFORE spl_text
# so exact_withdrawal_transfer_account_infos_distinct_keys can use them.
(out / 'Readback.lean').write_text(
    'import Calls\nimport Writes\nopen V2.Funds5P V2.Funds4.NativePoolHandlers24\n' +
    lines('funds5/Decode', (3, 9), (13, 55), (141, 222)) +
    lines('funds5/Master', (17, 21)) +
    'open V2.Funds2.VaultCustody24\n' +
    lines('funds3/SplVaultCustody24', (60, 228)) +
    lines(prep, (2171, 2426)) +
    spl_text +
    balances_text +
    lines('funds5/Credit', (28, 136), (140, 176)) +
    lines('funds5/Deposit', (36, 40)) +
    lines('funds5/Physical', (18, 28)) +
    lines('funds5/Selection', (72, 86)) +
    lines(prep, (2634, 2674), (2681, 2729)) +
    '#print axioms exact_withdrawal_transfer_account_infos_distinct_keys\n'
    '#print axioms nativeCopy_of_proposed_unsigned_readback\n'
    '#print axioms creditReadback_of_proposed_unsigned_readback\n'
    '#print axioms load_calls\nend V2.Funds5\n')

# Pass the complete call equalities to each physical link.
header = '''import Genesis
set_option autoImplicit false
namespace V2.Funds10
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P
'''
links = [header]
calls = (out / 'Calls.lean').read_text()
for name, effect in [
    ('deposit', '''e = .deposit (credits inputs.amount adjusted) ∧
      ∃ prep settled, AtomPoolOwnerWriteRow24 p pre prep ∧
        AtomPoolOwnerWriteRow24 p prep settled ∧ DepositLink p v pre settled a start adjusted ∧
        DepositWritesAt v a inputs mode page settled post'''),
    ('checkpoint', '''e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
      ∃ prep mid, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
        WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)'''),
    ('terminalW24', '''e = .spend ⟨reqBytes,masterAI.key,nfBytes,ret,wd,fee⟩ ∧
      DispatchLinkW24 a layout reqBytes ret ∧
      ∃ prep mid settled, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        Leg p masterAI v prep mid wd ∧ Leg p masterAI v mid settled fee ∧
        TerminalWritesAt p v a layout lane.tree.root root idx laneBytes nfBytes settled post'''),
    ('terminal', '''e = .spend ⟨reqBytes,masterAI.key,nfBytes,ret,wd,fee⟩ ∧
      DispatchLink a layout reqBytes ret ∧
      ∃ prep mid settled, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        Leg p masterAI v prep mid wd ∧ Leg p masterAI v mid settled fee ∧
        TerminalWritesAt p v a layout lane.tree.root root idx laneBytes nfBytes settled post''')]:
    call_name = 'terminal' if name == 'terminalW24' else name
    start = calls.index('    ∃ ', calls.index('theorem ' + call_name + '_calls_exact'))
    body = calls[start:calls.index(' := by', start)]
    body = body.replace('∃ ', '∀ ', 2 if name == 'checkpoint' else 1)
    links.append(f'''
def {name}Link (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) ({"_" if name == "checkpoint" else ""}ix : Bytes) ({"_" if name == "checkpoint" else ""}rent : solana_rent.Rent) (e : Event) : Prop :=
{body} →
      {effect}
''')
links.append('end V2.Funds10\n')
(out / 'Links.lean').write_text(''.join(links))

# Index each of the nine initial writes by both its real destination and image.
indices = ['Slice.index_usize a 0#usize = .ok m']
effects = []
for i in range(9):
    ai, img, size = ('m', 'image', 384) if not i else (f'l{i}', f'b{i}', 928)
    if i:
        indices += [f'Slice.index_usize a {i}#usize = .ok {ai}',
                    f'Slice.index_usize lanes {i-1}#usize = .ok {img}']
    effects += [f'v.key ≠ {ai}.key',
                f'WriteAccountDataEffect24 s{i} s{i+1} {ai} 0#usize {size}#usize (Array.to_slice {img})']
join = ' ∧\n      '.join
names = ['m'] + [f'l{i}' for i in range(1,9)] + [f'b{i}' for i in range(1,9)]
picks = [f'r{i}' for i in range(17)]
states = [f's{i}' for i in range(10)]
hyps = [h for i in range(9) for h in (f'k{i}', f'h{i}')]
with (out / 'Links.lean').open('a') as f:
    f.write(header[header.index('set_option'):] + f'''
def initLink (p : PK) (v : Vault) (pre s9 : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ created image lanes, Genesis p a ix rent image lanes →
    write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) →
    ∀ {' '.join(names)}, {join(indices)} →
    ∃ funding {' '.join(states[:-1])}, e = .init funding ∧ AtomPoolOwnerWriteRow24 p pre s0 ∧
      cash v s0 = cash v pre + funding ∧
      {join(effects)}

theorem init_effect {{p v pre post a ix rent e}} (calls : InitialAt p a ix rent)
    (link : initLink p v pre post a ix rent e) :
    ∃ n, e = .init n ∧ Keeps p pre post ∧ cash v post = cash v pre + n := by
  obtain ⟨created,image,lanes,genesis,call⟩ := calls
  obtain ⟨{','.join(names+picks)},_,_,_,_,_,_,_,_,_,keep⟩ :=
    write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
  obtain ⟨n,{','.join(states[:-1])},eq,atom,bal,{','.join(hyps)}⟩ :=
    link _ _ _ genesis call {' '.join(names)} ⟨{','.join(picks)}⟩
  have after := (keep {'_ '*10} {' '.join('h'+str(i) for i in range(9))}).1
  refine ⟨n,eq,fun k hk => after k (V2.Funds2.MarkerUniqueness24.markerOccupied_preserved_nonPool atom hk),?_⟩
  rw [{', '.join(f'write_frame h{i} k{i}' for i in reversed(range(9)))},bal]

#print axioms init_effect
end V2.Funds10
''')

(out / 'Canonical.lean').write_text('import AspisV2Pool.Funs\n' +
    lines('funds5p/InitState', (28, 41)) +
    'abbrev P24 : Nat := 2 ^ 31 - 1\n' +
    lines('funds3/Poseidon24Match', (167, 169), (483, 501)) +
    lines('funds5p/InitState', (98, 103), (126, 135), (566, 599)) +
    '#print axioms digest24_canonical_of_lt\nend V2.Funds5P.InitState\n')

# Reify the signed test inputs as literal arrays (reusing funds9/withdrawal.json).
receipt = json.loads((v2 / 'funds9/withdrawal.json').read_text())
ix = bytes.fromhex(receipt['instruction'])
if hashlib.sha256(ix).hexdigest() != receipt['sha256']['withdrawal.ix']:
    sys.exit('Inconsistent signed instruction')
blob = bytes.fromhex(receipt['return_data'])
if hashlib.sha256(blob).hexdigest() != receipt['sha256']['step3_withdrawal_C1_to_C2.return_data.bin']:
    sys.exit('Inconsistent return data')
values = dict(request=ix[:429], response=blob, serialBytes=ix[237:277],
              profile=ix[8:40], release=ix[40:72])
for key, encoded in receipt['keys'].items():
    values['pk_' + key] = bytes.fromhex(encoded)
for name, hexdata in receipt['spl'].items():
    data = bytes.fromhex(hexdata)
    if hashlib.sha256(data).hexdigest() != receipt['sha256'][name + '.bin']:
        sys.exit('Inconsistent SPL data')
    values[name.replace('-', '_')] = data
with (out / 'Bytes.lean').open('w') as f:
    f.write('import AspisV2Pool.Funs\nopen Aeneas.Std\nset_option maxRecDepth 4096\nnamespace V2.Funds10.Sample\n')
    for name, data in values.items():
        n = len(data)
        f.write(f'def {name} : Array U8 {n}#usize := Array.make {n}#usize [\n')
        f.write(',\n'.join('  ' + ','.join(f'{x}#u8' for x in data[i:i+16])
                          for i in range(0,n,16)) + '] (by rfl)\n')
    limbs = [int.from_bytes(ix[i:i+4], 'little') for i in range(237,277,4)]
    f.write('def nf : Array AspisV2Pool.aspis_core.field.M31 10#usize := Array.make 10#usize [' +
            ','.join(f'{x}#u32' for x in limbs) + ']\nend V2.Funds10.Sample\n')
