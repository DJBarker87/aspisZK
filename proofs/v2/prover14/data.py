"""Constants for opening arithmetic. Lean checks the bytes in the PIN-5 buffer."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import audit
from recording import emit

HEAD = """
namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
"""
END = """
end
end V2.Prover14.Opening
"""


def array(items):
    return f"Array.make {len(items)}#usize [" + ",".join(items) + "]"


def decic(g):
    return "⟨" + ",".join(array([f"{x}#u32" for x in q]) for q in g) + "⟩"


def generate():
    f = audit.fixture()
    gamma = [audit.rd.g_of_f((1, 0, 0, 0, 0)), *f["coins"]["affineBatch"]]
    assert len(gamma) == 30
    data = ["""import Joint14
import Padded12""" + HEAD, "def batch : Array Decic 30#usize := " + array(list(map(decic, gamma))),
            "def row (i : Fin 21) : Bytes := ([" +
            ",".join(f"opensPart{i}" for i in range(21)) + "][i.val]?).getD []",
            "def hint (i : Fin 21) (k : Fin 5) : ℕ := (([\n  " +
            ",\n  ".join(str(list(d["hints"])) for d in f["geom_data"]) +
            "][i.val]?).getD [])[k.val]?.getD 0",
            """theorem batch_ok : ∀ j < 30, ∃ gj, batch.val[j]? = some gj ∧ CanonG gj := by
  have h : ∀ j : Fin 30, CanonG (batch.val[j.val]?.getD Decic.ZERO) := by
    unfold CanonG CanonF CanonM31
    decide +kernel
  intro j hj
  have lt : j < batch.val.length := by rw [batch.property]; exact hj
  exact ⟨_, by rw [List.getElem?_eq_getElem lt]; rfl, h ⟨j,hj⟩⟩

def FitsRow (x : Bytes) :=
  x.length = 928 ∧ (∀ j : Fin 168, Payload.word x (4*j.val) < p) ∧
    (∀ j : Fin 40, Payload.word x (736+4*j.val) < p)

theorem divisor_fast (i : Line₁) : divisor i = quickDiv i := by
  funext k
  unfold divisor V2.ZK.Honest.Trial.Domain.node
  simp only [V2.Prover8.Witness.point_eq]
  rfl
"""]
    yield "Constants14", "\n\n".join(data) + "\n#print axioms batch_ok\n#print axioms divisor_fast" + END
    modules = []
    for i in range(21):
        if i % 3 == 0:
            data = ["import Constants14\nimport Words14" + HEAD]
        data.append(f"""theorem row{i} : FitsRow (row {i}) := by
  refine ⟨opensPart{i}_len,valid_words 168 _ (by decide +kernel),?_⟩
  intro j
  rw [← shift_word]
  exact valid_words 40 ((row {i}).drop 736) (by decide +kernel) j
theorem inv{i} : ∀ k : Fin 5,
    ((quickDiv (atLine {i}) k)⁻¹).val = hint {i} k := by decide +kernel""")
        if i % 3 == 2:
            name = f"RowData14_{i-2}"
            modules.append(name)
            data.extend(f"#print axioms row{j}\n#print axioms inv{j}" for j in range(i-2,i+1))
            yield name, "\n\n".join(data) + END
    data = ["\n".join("import " + m for m in modules) + HEAD]
    for name, prop in [("row", "FitsRow (row i)"),
                       ("inv", "∀ k : Fin 5, ((quickDiv (atLine i) k)⁻¹).val = hint i k")]:
        data.append(f"theorem {name}_ok (i : Fin 21) : {prop} := by\n  fin_cases i\n" +
                    "\n".join(f"  · exact {name}{i}" for i in range(21)))
    data.append("""theorem row_table : (List.ofFn row).flatten = opens := by
  unfold opens
  apply congrArg List.flatten
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

#print axioms row_ok
#print axioms inv_ok
#print axioms batch_ok
#print axioms row_table""")
    yield "Data14", "\n\n".join(data) + END


if __name__ == "__main__":
    emit(generate())
