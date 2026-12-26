"""Recover the exact credit and the checked token authority in the deposit planner."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
v = p.parent


def section(path, start, end):
    text = (v / path).read_text()
    i = text.index(start)
    return text[i:text.index(end, i)]


head = section("pin21/proofs/Vault7.lean", "import ", 'macro "stepVaultTry')
head = head.replace("import AspisV2Pool.Funs", "import Custody7")
head = head.replace("namespace V2.Pin7", "namespace V2.Pin7.Credit")
head += "open V2.Pin7.Writes V2.Pin7.Custody Aeneas.Std.Result\n"
scale = section("funds3/SplVaultCustody24.lean", "def splUnitScale ", "    exact ⟨hHi, by rw [hSpec.2.1, hv64Val, hUnitEq]⟩")
scale += "    exact ⟨hHi, by rw [hSpec.2.1, hv64Val, hUnitEq]⟩\n\n"
scale = scale.replace("bind_eq_ok_inv", "bind_ok_inv").replace("from_residual_same_ne_ok err base", "from_residual_ne_ok _ err base")
helpers = section("funds5/Decode.lean", 'macro "tryValue ', "theorem mapped_ok ")
helpers += section("funds5/Master.lean", "theorem passGuard ", "theorem identity_asset ")
body = section("funds5/Credit.lean", "  unfold vault.plan_legacy_deposit_transfer", "  exact ⟨checked.2.1.trans")
body = body.replace("takeCall h pair2 ha\n  obtain ⟨auth,_⟩ := pair2", "tryValue h auth ha")
body = body.replace("takeCall h b7 hb7\n  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩", """takeCall h b7 hb7
  rcases passGuard h with ⟨_,h⟩ | ⟨h7,h⟩""")
body = body.replace("⟨rref2,_⟩", "⟨rref2,back⟩")
for a, b in [("takeCall ", "pin7takeCall "), ("tryValue ", "creditTry "), ("rejectValue ", "creditReject ")]:
    helpers, body = helpers.replace(a, b), body.replace(a, b)

statement = """
def VaultRead (a : Slice AI) (auth : PK) (before : U64) : Prop :=
  ∃ five back0 va ref back s receiver,
    vault.exact_five_accounts a = .ok (.Ok five, back0) ∧
    Array.index_usize five 3#usize = .ok va ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data va = .ok (.Ok ref,back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    vault.parse_legacy_token_account_v1 s = .ok (.Ok receiver) ∧
    receiver.authority = auth ∧ receiver.amount = before

theorem checked_credit {p key identity a amount plan stored} (eq : PoolPubkeyEqRow)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 p key identity a amount stored =
      .ok (.Ok plan)) :
    plan.vault_after.val = plan.vault_before.val + amount.val * splUnitScale plan.decimals ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id ∧
    ∃ auth, vault.stored_vault_authority p key stored = .ok (.Ok auth) ∧
      VaultRead a auth plan.vault_before := by
"""
tail = """  have hf : b7 = false := by simpa using h7
  have hk := (pubkey_ne_false_iff eq _ _).mp (hf ▸ hb7)
  exact ⟨checked.2.1.trans (congrArg (receiver.amount.val + ·)
    (value_to_base_units_spl_spec _ _ _ hbase).2),htoken,auth,ha,
    five,_,a3,ref2,back,s2,receiver,hpfive,ha3,hpref2,hs2,hreceiver,hk,rfl⟩

theorem canonical_deposit {p key a amount plan canonical b bytes m}
    (eq : PoolPubkeyEqRow) (sdk : SearchCreates p)
    (ha : vault.pool_v1_vault_authority_address p key = .ok (canonical,b))
    (hb : AtBump bytes b)
    (hd : decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m))
    (hp : vault.plan_legacy_deposit_transfer_from_identity_v1 p key m.identity a amount
      m.vault_authority_bump = .ok (.Ok plan)) :
    plan.vault_after.val = plan.vault_before.val + amount.val * splUnitScale plan.decimals ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id ∧
    VaultRead a canonical plan.vault_before := by
  rw [Result.ok_injective ((Master.decode_bump hd).symm.trans hb)] at hp
  obtain ⟨bal,token,auth,stored,hr⟩ := checked_credit eq hp
  have he := core.result.Result.Ok.inj (Result.ok_injective
    (stored.symm.trans (stored_canonical sdk ha)))
  exact ⟨bal,token,he ▸ hr⟩

#print axioms checked_credit
#print axioms canonical_deposit
end V2.Pin7.Credit
"""
Path(sys.argv[1]).write_text(head + scale + helpers + statement + body + tail)
