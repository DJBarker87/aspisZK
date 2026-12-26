"""Use the search result in the init plan when constructing the token CPI witness."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
ops = (p.parent / "funds11/OrderedHistory.lean").read_text()
links = (p.parent / "funds11/RuntimeLinks.lean").read_text()
vault = (p / "proofs/Vault7.lean").read_text()


def block(s, start, end="\n\n"):
    i = s.index(start)
    return s[i:s.index(end, i)] + "\n\n"


head = block(vault, "import ", 'macro "stepVaultTry"')
head = head.replace("import AspisV2Pool.Funs", "import Credit7").replace("V2.Pin7", "V2.Pin7.Init")
head += """
open V2.Pin7.Writes V2.Pin7.Credit V2.Pin7.Custody
abbrev Copy := account_write.AccountCopyV1
"""
call = block(links, "def InitSplVaultCpiCall24 ")
create = block(ops, "private theorem create_initialize_accounts_24_vault")
create = create.replace("sysAI plan.vault_prep =", "sysAI plan.vault_prep plan.vault_authority =")
inv = block(ops, "private theorem initialize_vault_account_create")
inv = inv.replace("private theorem initialize_vault_account_create", "theorem initialize_vault_account_create {auth authBump}")
inv = inv.replace("    (h : processor.initialize_vault_account", """    (hAuth : vault.pool_v1_vault_authority_address p pool = .ok (auth,authBump))
    (h : processor.initialize_vault_account""")
inv = inv.replace("sysAI .CreateAndInitialize =", "sysAI .CreateAndInitialize auth =")
inv = inv.replace("vaultAI vaultCopy =", "vaultAI vaultCopy auth =")
inv = inv.replace("    obtain ⟨⟨auth, authBump⟩, hAuth, h⟩ := bind_ok_inv h\n", "")
guards = """
  pin7takeCall h b2 hmint
  rcases passGuard h with ⟨_,h⟩ | ⟨h2,h⟩
  · creditReject h
  pin7takeCall h b3 hauth
  rcases passGuard h with ⟨_,h⟩ | ⟨h3,h⟩
  · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨h4,h⟩
  · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨h5,h⟩
  · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨h6,h⟩
  · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨h7,h⟩
  · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨h8,h⟩
  · creditReject h
  have hm := (pubkey_ne_false_iff eq _ _).mp ((show b2 = false by simpa using h2) ▸ hmint)
  have ha := (pubkey_ne_false_iff eq _ _).mp ((show b3 = false by simpa using h3) ▸ hauth)
  exact ⟨parsed,hparsed,hm,ha,by simpa using h4,by simpa using h5,by simpa using h6,
    by simpa using h7,by simpa using h8⟩

"""
read = """
def Empty (s : Slice U8) (mint auth : PK) : Prop :=
  ∃ t, vault.parse_legacy_token_account_v1 s = .ok (.Ok t) ∧
    t.mint = mint ∧ t.authority = auth ∧ t.amount.val = 0 ∧
    t.has_delegate = false ∧ t.is_native = false ∧ t.delegated_amount.val = 0 ∧
    t.has_close_authority = false

"""
for fresh in (True,False):
    what = "require_initialized_empty_vault" + ("_copy_v1" if fresh else "")
    read += f"""theorem {what}_sound {{p pool mint ai auth}} {"{copy}" if fresh else ""} (eq : PoolPubkeyEqRow)
    (h : processor.{what} p pool mint ai {"copy " if fresh else ""}auth = .ok (.Ok ())) :
"""
    if fresh:
        read += "    Empty (alloc.vec.Vec.deref copy.copied_data) mint auth := by\n"
    else:
        read += """    ∃ ref back s, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data ai = .ok (.Ok ref,back) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧ Empty s mint auth := by
"""
    read += f"""  unfold processor.{what} at h
  pin7takeCall h pair hp
  obtain ⟨_,_⟩ := pair
  pin7takeCall h b hb
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · creditReject h
  pin7takeCall h token ht
  pin7takeCall h b1 hb1
  iterate 3
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · creditReject h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => creditReject h
"""
    if not fresh:
        read += """  pin7takeCall h data hd
  obtain ⟨r,back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  pin7takeCall h s hs
  refine ⟨ref,back,s,hd,hs,?_⟩
"""
    read += "  creditTry h parsed hparsed" + guards
tail = """#print axioms initialize_vault_account_create
#print axioms create_initialize_accounts_24_vault
#print axioms require_initialized_empty_vault_copy_v1_sound
#print axioms require_initialized_empty_vault_sound
end V2.Pin7.Init
"""
create = create.replace("private theorem", "theorem")
Path(sys.argv[1]).write_text(head + call + create + inv + read + tail)
