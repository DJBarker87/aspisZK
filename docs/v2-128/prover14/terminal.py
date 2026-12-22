"""Recheck PIN-5 terminal arithmetic with the bytes and coins of the translated reader."""
from hashlib import sha256
from pathlib import Path
from data import audit, emit

HEAD = """
namespace V2.Prover14.Eval
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Prover11.Arith V2.Prover14.Opening V2.Prover8.Witness
open V2.Prover7.Withdrawal (statement)
open V2.ProverRefine2 (eval5)
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
END = """
end
end V2.Prover14.Eval
"""


def source():
    root = Path(__file__).resolve().parents[1] / "refine/iff"

    def checked(suffix, h):
        raw = (root / f"Pin5Algebra{suffix}.lean").read_bytes()
        assert sha256(raw).hexdigest() == h
        lines = raw.decode().splitlines(keepends=True)
        return lambda a, b: "".join(lines[a-1:b]) + "\n"

    main = checked("", "675ec1245109bf1cc7096717bd9815a12366ca05902bd6bf15d16e920db268ea")
    core = checked("Core", "e984a948cc882d70bfbfbc3989dbeef188b6197940aef07728e69b1af3d981d4")
    data = checked("Data", "1def64d685ad1497e4892435b8844b93ae3eaf37e5737a92f37f8e0e66f3f33c")
    f = audit.fixture()
    def module(imports, body, names):
        return ("".join("import "+n+"\n" for n in imports.split()) + HEAD + body +
                "".join("\n#print axioms "+n for n in names.split()) + END)

    def port(s):
        return (s.replace("private theorem ", "theorem ")
                .replace("fixturePay.toStatement", "statement")
                .replace("simp [fixturePay]", "simp [statement]")
                .replace("fixtureAttempt.w .masked", "pointF")
                .replace("(fun i => fixtureClaim.messages.answers (Fin.castLE (by decide) i))",
                         "(V2.Prover7.extend claimF)")
                .replace("fixtureClaim.messages.answers", "claimF"))

    ans = f["answers"]
    literals = f"""
def table : List FNat := {sum(ans[:4], [])}
def answerNat (i c : ℕ) := table.getD (30*i+c) fZero
def finalRunning : FNat := {f["sem_steps"][-1]}
def evalPolyFNat (coeffs : List FNat) (x : FNat) : FNat :=
  coeffs.foldr (fun c acc => fAdd (fMul acc x) c) fZero
"""
    defs = data(116,126)+literals+data(168,175)+data(262,267)+data(274,462)+data(468,518)
    yield "SemData14", module("AtEnd14", defs, "s012_match_answers payActiveRows_eq pin3ActiveRows_eq")
    calc = (core(63,71)+core(80,83)+core(99,106)+core(154,157)+core(162,170)+core(212,217))
    calc += """
theorem w_masked_eq (i : Fin 10) : pointF i = evalF (wMaskedNat i.val) := by fin_cases i <;> rfl
theorem w_eq_eq (i : Fin 10) : V2.Prover7.equalityPoint (wideF wide27) i = evalF (wEqNat i.val) := by
  fin_cases i <;> rfl
theorem w_mu_eq : wideF wide27 10 = evalF wMuNat := by rfl
theorem w_eta_eq : wideF wide27 11 = evalF wEtaNat := by rfl
theorem w_theta_eq : wideF wide27 12 = evalF wThetaNat := by rfl
theorem w_copy_eq : V2.Prover7.copyCoins (wideF wide27) =
    ((evalF wCopy00,evalF wCopy01),evalF wCopy10,evalF wCopy11) := by rfl
"""
    yield "SemField14", module("SemData14", calc, "evalF_evalPolyFNat w_masked_eq w_eq_eq w_copy_eq")
    yield "Select14", module("SemField14", port(main(35,257)+main(338,346)),
                              "evalF_packFNat evalF_blk evalF_actAt")
    for k in range(4):
        yield f"PayValues14_{k}", module("SemData14", data(463+k,463+k), f"pay24_c{k}")
    yield "EndValue14", module("SemData14", """
theorem semantic_sumcheck_ok : finalRunning = terminalAtNat := by decide
""", "semantic_sumcheck_ok")
    reads = """
def matches5 : ℕ → Bytes → List FNat → Bool
  | 0,_,_ => true
  | n+1,x,ys => decide (read5 x 0 = ys.getD 0 fZero) && matches5 n (x.drop 20) (ys.drop 1)

theorem field_table {n : ℕ} {x : Bytes} {ys : List FNat} (h : matches5 n x ys = true) :
    ∀ i, i < n → read5 x (20*i) = ys.getD i fZero := by
  induction n generalizing x ys with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [matches5,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro (_|i) hi
    · exact h.1
    have e := ih h.2 i (by omega)
    simp only [read5,shift_word,List.getD_eq_getElem?_getD,List.getElem?_drop,
      ← Nat.add_assoc] at e
    rw [show 1+i = i+1 by omega] at e
    rw [show 20*(i+1) = 20+20*i by omega]
    exact e

theorem fixture_answers_eq (i : Fin 3) (j : Fin 30) :
    claimF i j = evalF (answerNat i.val j.val) := by
  have h := field_table (show matches5 120 answers27 table = true by decide +kernel)
  unfold claimF
  rw [← five_words, h (30*i.val+j.val) (by omega)]
  rfl

theorem answer119 : evalF (answerNat 3 29) = readF answers27 119 := by
  have h : read5 answers27 (20*119) = answerNat 3 29 := by decide +kernel
  rw [← five_words,h]
"""
    reads += port(main(347,357)).replace("(Fin.castLE (by decide) b.castSucc)", "b")
    yield "SemReads14", module("SemField14", reads, "fixture_answers_eq answer119 s012_eq")
    yield "PoseEval14", module("Select14 SemReads14", port(main(358,620)), "evalF_poseidonQuadNat")
    yield "Payment14", module("Select14 SemReads14", port(main(621,916)), "evalF_payValNat")
    yield "PayEval14", module("Payment14 "+" ".join(f"PayValues14_{k}" for k in range(4)),
                               port(main(917,1019)), "evalF_pay24Val")
    yield "CopyEval14", module("Select14 SemReads14", port(main(1020,1153)), "evalF_helperAtNat")
    result = """theorem evalF_terminalAtNat : evalF terminalAtNat = terminalValue wide27 := by
  unfold terminalAtNat terminalValue V2.Prover7.terminal
""" + main(1159,1224) + """
  have ha329 := answer119
  have ha027 : evalF (answerNat 0 27) = claimF 0 27 := (fixture_answers_eq 0 27).symm
  have ha028 : evalF (answerNat 0 28) = claimF 0 28 := (fixture_answers_eq 0 28).symm
""" + main(1228,1231)
    result = (port(result).replace("fixtureAttempt.w .theta", "wideF wide27 12")
              .replace("fixtureAttempt.w .copy", "V2.Prover7.copyCoins (wideF wide27)")
              .replace("fixtureAttempt.w .equality", "V2.Prover7.equalityPoint (wideF wide27)"))
    yield "Eval14", module("PoseEval14 PayEval14 CopyEval14", result, "evalF_terminalAtNat")

    generic = main(261,318)
    generic = (generic[:generic.index("  have hr ")] + """  have hr (k : ℕ) (hk : k < 27) : readF message k = evalF (values k) :=
    (five_words message k).symm.trans (congrArg evalF (field_table h k hk))
""" + generic[generic.index("  let raw :"):])
    generic = (generic.replace("private theorem", "theorem")
               .replace("(w : ℕ → ℕ)", "(message : Bytes) (ls : List FNat) (h : matches5 27 message ls = true)")
               .replace("(encoded 540 w)", "message")
               .replace("readFNat w", "(fun i => ls.getD i fZero)")
               .replace("values k", "ls.getD k fZero")
               .replace("sem ", "RO.Exchange.Strict.Sequential.sem "))
    yield "RunEval14", module("Select14 SemReads14", generic, "evalF_restoreSemEvalNat")
    steps = f"""
def initial16 : FNat := {f['sem_steps'][0]}
theorem after16 : sum17 = evalF initial16 := by
  have h : read5 (sumcheckPart16.drop 5) (20*0) = initial16 := by decide +kernel
  rw [sum17,carry,ite_eq_right (by decide),ite_eq_left rfl,← five_words,h]
"""
    for k, cs in enumerate(f["sem_polys_raw"]):
        r = 17+k
        assert len(cs) == 27
        old = "initial16" if k == 0 else f"afterVal{r-1}"
        new = "finalRunning" if k == 9 else f"afterVal{r}"
        if k < 9:
            steps += f"def {new} : FNat := {f['sem_steps'][k+1]}\n"
        steps += f"""def coefficients{r} : List FNat := {cs}
theorem after{r} : sum{r+1} = evalF {new} := by
  have hv : matches5 27 (sumcheckPart{r}.drop 5) coefficients{r} = true := by decide +kernel
  have vc : absF sample{r} = evalF (wMaskedNat {k}) := by rfl
  have hv' : restoreSemEvalNat ((List.range 27).map (fun i => coefficients{r}.getD i fZero))
      {old} (wMaskedNat {k}) = {new} := by decide +kernel
  rw [sum{r+1},carry,ite_eq_right (by decide),ite_eq_right (by decide),after{r-1},vc,
    evalF_restoreSemEvalNat _ _ hv,hv']
"""
        if k in [0,3,6,9]:
            imports = "RunEval14" if k == 0 else f"After14_{r-3}"
            yield f"After14_{r}", module(imports, "open V2.ProverRefine2 (absF)\n"+steps, f"after{r}")
            steps = ""


if __name__ == "__main__":
    emit(source())
