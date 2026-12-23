"""Stage the payment-independent universal terminal-evaluator chain on V2-PIN-5."""
import os
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
v2 = here.parent
out = Path(sys.argv[1])
funs = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)

# 1. Evaluation7 & Terminal8
for rel in ("prover7/Evaluation7.lean", "prover8/Terminal8.lean"):
    src = v2 / rel
    (out / src.name).write_text(src.read_text())

# 2. Horner8 & Suffix8 (generated from docs/v2-128/refine and pinned Funs.lean)
sys.path.insert(0, str(v2 / "prover8"))
import terminal as term8
import suffix as suf8

(out / "Horner8.lean").write_text(term8.source())
(out / "Suffix8.lean").write_text(suf8.source(funs))

# 3. Arithmetic9..Total9 (payment-independent verifier-to-prover lane ports)
import types
rec_stub = types.ModuleType("recording")
rec_stub.emit = lambda *a, **kw: None
rec_stub.prior = lambda *a, **kw: None
sys.modules["recording"] = rec_stub
sys.path.insert(0, str(v2 / "prover9"))
import lanes as lanes9
import front as front9

for name, body in lanes9.sources():
    (out / f"{name}.lean").write_text(body)

# 4. ArithTerminal (UniversalTerminal lifted from Front9 for BOTH variants)
f9 = front9.source()
header = f9[:f9.index("open V2.Prover7 V2.Prover7.Withdrawal")]
body = f9[f9.index("  let a := extend"):f9.index("    simp only [show stmt.payment")]
body = body.replace("  have hvar : VariantMatches Variant24.Withdrawal statement := rfl\n", "")
univ = header.replace("import Match9", "import Selectors9\nimport PublicBytesRefine") + """
open V2.Prover7

def variantFor (p : PaymentPublic24) : Variant24 :=
  match p with
  | .PrivateTransfer _ => .PrivateTransfer
  | .Withdrawal _ => .Withdrawal

theorem variantFor_eq {stmt : PairForestTerminalStatement24} {statement : Payment.Statement}
    (h : StatementMatch stmt statement) :
    VariantMatches (variantFor stmt.payment) statement := by
  have m := h.payment_variant
  cases hp : stmt.payment <;> rw [hp] at m <;> exact m.1

def TransitionOK (stmt : PairForestTerminalStatement24) : Prop :=
  ∃ pool domain, stmt.payment.pool = .ok pool ∧ stmt.payment.deployment_domain = .ok domain ∧
    validate_transition_24 pool domain stmt.transition = .ok (.Ok ())

theorem payment_front (stmt : PairForestTerminalStatement24) (statement : Payment.Statement)
    (hStmt : StatementMatch stmt statement) (valid : PaymentPublic24Valid stmt.payment)
    (tr : TransitionOK stmt) : Front stmt statement := by
  intro claims alpha wide data x w hc halpha hw
  have hv_pay := payment_public24_validate_ok _ valid
  obtain ⟨pool,domain,eap,ead,hv_tr⟩ := tr
  have hvar := variantFor_eq hStmt
""" + body.replace("Variant24.Withdrawal statement", "(variantFor stmt.payment) statement") + """
    cases hp : stmt.payment <;> simp only [hp, variantFor] at ecopy <;>
      simp only [bind_ok,ecopy]

theorem payment_terminal (stmt : PairForestTerminalStatement24) (statement : Payment.Statement)
    (h : StatementMatch stmt statement) (valid : PaymentPublic24Valid stmt.payment)
    (tr : TransitionOK stmt) : TerminalF5W24Spec stmt (terminal statement) :=
  terminal_of_front (payment_front _ _ h valid tr)

#print axioms variantFor_eq
#print axioms payment_front
#print axioms payment_terminal
end
end V2.Prover8.Term
"""
(out / "ArithTerminal.lean").write_text(univ)
print("STAGED:", " ".join([
    "Evaluation7", "Horner8", "Suffix8", "Terminal8",
    "Arithmetic9", "Dense9", "Selectors9", "Inversion9",
    "Copy9", "Semantic9", "Layers9", "Quad9", "Total9", "ArithTerminal"
]))
