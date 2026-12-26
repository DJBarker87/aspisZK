"""Join the exact ASQ2 CPI and settlement calls with both master decoders."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
master = Path(sys.argv[1]).read_text()
prep = (p.parent / "funds5p/PrepVault.lean").read_text()
head = master[:master.index("private theorem fail_eq_ok_false")]
head += master[master.index("private theorem if_bool_direct_err_inv'"):master.index("theorem encode_bump")]
head += master[master.index("theorem decode_bump"):master.index("#print axioms encode_bump")]
head = head.replace("V2.Pin7.Master", "V2.Pin7.JointCalls")
head = head.replace("import AspisV2Pool.Funs", "import Payment7\nimport AspisV2.Funs")
head = head.replace("AspisV2Pool AspisV2Pool.pair_forest_w24", "AspisV2")
head = head.replace("AspisV2Pool.aspis_statement", "AspisV2.aspis_statement")
head = head.replace("stepMasterTry", "stepJointTry")
head += """
theorem shared_bump {s pool verifier}
    (hp : AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok pool))
    (hv : decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok verifier)) :
    pool.vault_authority_bump = verifier.vault_authority_bump :=
  Result.ok_injective ((Master.decode_bump hp).symm.trans (decode_bump hv))

#print axioms decode_bump
#print axioms shared_bump
end V2.Pin7.JointCalls

namespace V2.Pin7.Cpi
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Pin7.Writes V2.Pin7.Custody V2.Pin7.Legs V2.Pin7.Terminal V2.Pin7.Payout
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

"""
i = prep.index("def TerminalVerifierCpiReturn24 ")
calls = prep[i:prep.index("/-- Exact deterministic unfolding", i)]
i = prep.index("theorem terminal_calls_exact ", i)
body = prep[i:prep.index("/-- Preparation-free terminal root", i)]
body = body.replace("    (h : process_pair_forest_terminal", "    (eq : PoolPubkeyEqRow)\n    (h : process_pair_forest_terminal")
body = body.replace("layout.marker_index len = .ok (.Ok ()) := by", """layout.marker_index len = .ok (.Ok ()) ∧
      ∃ s reg verifier expiry,
        Registry.Read masterAI s ∧
        AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
          .ok (.Ok master) ∧
        (∀ vm, AspisV2.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
          .ok (.Ok vm) → master.vault_authority_bump = vm.vault_authority_bump) ∧
        Slice.index_usize a layout.verifier_index = .ok verifier ∧
        Authenticated masterAI master reg verifier req slot ∧
        PaymentPublic24.expiry_slot req.payment = .ok expiry ∧ ¬ slot > UScalar.cast .U64 expiry ∧
        Payment.Checked p masterAI s ⟨b2,b3⟩ wd ∧ Payment.Checked p masterAI s ⟨b2,b3⟩ fee := by""")
body = body.replace("  takeCall h withdrawal hw", """  takeCall h expiry hexp
  takeCall h wide hwide
  split at h
  · rejectPair h
  rename_i live
  takeCall h withdrawal hw""")
body = body.replace("  exact ⟨n, bytes, hints,", """  obtain ⟨s,hrd,hdm⟩ := master_read hm hi
  obtain ⟨cw,cf⟩ := sent hpaid
  obtain ⟨aw,af⟩ := authorities eq hplan
  have check : ∀ leg, Sent m leg → Authority p m.key ⟨b2,b3⟩ master.vault_authority_bump leg →
      Payment.Checked p m s ⟨b2,b3⟩ leg := by
    intro leg call auth
    refine ⟨call,?_⟩
    intro canonical b search invariant sdk
    rw [Result.ok_injective ((Master.decode_bump hdm).symm.trans invariant)] at auth
    exact settled sdk search auth call
  rw [(Result.ok_injective hwide).symm] at live
  exact ⟨n, bytes, hints,""")
body = body.replace("hVerCpi, hafter, hpaid, hwrite⟩", """hVerCpi, hafter, hpaid, hwrite,
    s,registrySlice,verifier,expiry,hrd,hdm,(fun _ vm => JointCalls.shared_bump hdm vm),
    hver,selection eq hvalid,hexp,live,check wd cw aw,check fee cf af⟩""")
for macro in ("takeCall", "takeTryPair", "takeTry", "rejectPair"):
    body = body.replace(macro + " ", "pin7" + macro + " ")
Path(sys.argv[2]).write_text(head + calls + body + """#print axioms terminalVerifierCpiReturn24_unique
#print axioms terminal_calls_exact
end V2.Pin7.Cpi
""")
