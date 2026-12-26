"""Certify each record, scalar, cursor update and translated loop transition."""
from transcript import audit, emit

HEAD = """
namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential hiding sem
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12 V2.Prover14.Frames
open aspis_core.field.quintic f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
"""
END = """
end
end V2.Prover14.Opening
"""


def array(xs):
    return f"Array.make {len(xs)}#usize [" + ",".join(xs) + "]"


def source():
    q = audit.fixture()["trans_qs"]
    entries = ["import Steps14" + HEAD, "attribute [local irreducible] padded body startBytes V2.Prover8.Witness.folds"]
    cert = []
    i = 48
    actions = ["import RecordBytes14\nimport Digest14_1\nimport Digest14_52\nimport Digest14_67" + HEAD,
               "attribute [local irreducible] padded body sha256Real sem",
               """theorem put {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < n.val)
    (b : Array α n) (eq : a.val.set i.val x = b.val) : Array.update a i x = Result.ok b := by
  have h : Array.update a i x = Result.ok (Aeneas.Std.Array.set a i x) := by
    simp [Array.update,Aeneas.Std.Array.set,List.getElem?_eq_getElem (by rw [a.property]; exact hi)]
  rw [h]
  congr 1
  apply Aeneas.Std.Array.ext
  simpa [Aeneas.Std.Array.set] using eq""",
               "def sum0 : F := 0"]
    w, x = ["Quintic.ZERO"]*17, ["Quintic.ZERO"]*10
    actions.extend(["def wide0 : WideArray := " + array(w), "def points0 : PointArray := " + array(x)])
    reads = []
    for r in range(27):
        j = r+1
        k = 3*r
        n = len(q[k+1]["key"])-34
        part = f"sumcheckPart{r}"
        cert.append(f"rowRecord padded {r}#u8 = {part}")
        reads.append(f"  obtain ⟨v{r},tail{j}⟩ := peel tail{r} {part}_len")
        val = int.from_bytes(q[k+2]["digest"], "little")
        limbs = [str(val // (2147483647**m) % 2147483647)+"#u32" for m in range(5)]
        t = f"sample{r}"
        if r < 17:
            w[r+13 if r < 4 else 12 if r == 4 else r-5] = t
        else:
            x[r-17] = t
        target = "wide" if r < 17 else "points"
        slot = r+13 if r < 4 else 12 if r == 4 else r-5 if r < 17 else r-17
        if r < 4:
            index = f"""  have idx : Usize.wrapping_add 13#usize (UScalar.cast .Usize {r}#u8) = {13+r}#usize :=
    usize_wrapping_add_eq _ _ _ (by rw [U8.cast_Usize_val_eq]; rfl)
  simp only [show 0#u8 ≤ {r}#u8 by decide,show {r}#u8 ≤ 3#u8 by decide,↓reduceIte,idx]"""
        elif r == 4:
            index = ""
        else:
            m = 5 if r < 17 else 17
            index = f"""  have idx : UScalar.cast .Usize (U8.wrapping_sub {r}#u8 {m}#u8) = {r-m}#usize := by
    apply UScalar.val_eq_imp
    rw [U8.cast_Usize_val_eq,U8.wrapping_sub_val_eq,UScalar.size_def]
    rfl
  simp only [show 0#u8 ≤ {r}#u8 by decide,show ¬ {r}#u8 ≤ 3#u8 by decide,
    show 5#u8 ≤ {r}#u8 by decide,show {"" if r < 17 else "¬ "}{r}#u8 ≤ 16#u8 by decide,↓reduceIte,idx]"""
        actions.append(f"""def {t} : Quintic := {array(limbs)}
def wide{j} : WideArray := {array(w)}
def points{j} : PointArray := {array(x)}
def sum{j} := carry {r}#u8 {part} {t} sum{r}
theorem valid{r} : Valid {r}#u8 {part} := by
  refine ⟨⟨{part}_len,by unfold tagHeader tagged {part}; decide +kernel⟩,?_⟩
  intro h
  {"exact False.elim (h (by decide))" if r < 16 else "decide +kernel"}
theorem stored{r} : Stored {r}#u8 {j}#u8 wide{r} wide{j} points{r} points{j} {t} := by
  intro s n i j z y run
  simp only [read_rows_loop.body,next_row {r}#u8 {j}#u8 (by decide) rfl,bind_ok,
    Aeneas.Std.uncurry,run,bind_lift]
{index}
  simp only [put {target}{r} {slot}#usize {t} (by decide) {target}{j} rfl,bind_ok]
  all_goals rfl
theorem move{r} :
    Step {r}#u8 {j}#u8 d{k} d{k+3} {i-16}#usize {i+n-16}#usize wide{r} wide{j} points{r} points{j} sum{r} sum{j} := by
  have hv : asF d{k+2} = raw {t} := by decide +kernel
  have ct : CanonF {t} := by unfold CanonF CanonM31; decide +kernel
  exact progress (record_run (r := {r}#u8) (i := {i-16}#usize) (j := {i+n-16}#usize)
    (a := d{k}) (u := d{k+1}) (v := d{k+2}) (n := d{k+3}) (t := {t}) (by decide)
    rfl (UScalar.val_eq_imp _ _ ((cursor_end _ (by decide) _ rfl).trans rfl)) record{r} valid{r} hash{k+1} hash{k+2} hash{k+3} ct hv) stored{r}
#print axioms move{r}""")
        i += n
        if r in [0, 4, 15, 16, 17, 20, 23, 26]:
            yield f"Move14_{r}", "\n".join(actions) + END
            actions = [f"import Move14_{r}" + HEAD, "attribute [local irreducible] padded body sha256Real sem"]
    assert i == 5635
    entries.extend(["theorem record_bytes :", "    " + " ∧\n    ".join(cert) + " := by",
                    "  have tail0 : padded.drop 48 = V2.Prover8.Witness.sumcheck ++ (V2.Prover8.Witness.folds ++ (opens ++ (area0 ++ (area1 ++ (area2 ++ List.replicate 900 0))))) := by",
                    "    rw [padded,body]; simp only [List.append_assoc,List.drop_left' startBytes_len]",
                    "  simp only [V2.Prover8.Witness.sumcheck,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] at tail0",
                    *reads, "  exact ⟨"+",".join(f"v{r}" for r in range(27))+"⟩",
                    "#print axioms record_bytes"])
    for r, ty in enumerate(cert):
        entries.append(f"theorem record{r} : {ty} := record_bytes" + ".2"*r + (".1" if r < 26 else ""))
    yield "RecordBytes14", "\n".join(entries) + END
    steps = ["import Move14_26" + HEAD, """theorem at_end :
    ∃ z, read_rows realHash sem () d0 (Array.repeat 17#usize Quintic.ZERO)
        (Array.repeat 10#usize Quintic.ZERO) =
      Result.ok (.Ok (5619#usize,d81,z),wide27,recorded.alpha) ∧
      WideOK wide27 ∧ CanonF z ∧ absF z = sum27 := by
  have w : WideOK wide27 := by
    intro j
    fin_cases j <;> unfold CanonF CanonM31 <;> decide +kernel
  have x : points27 = recorded.alpha := by rfl
  have c0 := quintic_zero_canon
  have v0 : absF Quintic.ZERO = sum0 := quintic_zero_abs"""]
    for r in range(27):
        steps.append(f"  obtain ⟨z{r+1},c{r+1},v{r+1},e{r}⟩ := move{r} _ c{r} v{r}")
    steps.extend(["  refine ⟨z27,?_,w,c27,v27⟩",
                  "  have run := " + "".join(f"e{r}.trans (" for r in range(27)) +
                  "last_step d81 wide27 points27 z27 5619#usize"+")"*27,
                  "  rw [x] at run", "  unfold reading at run",
                  "  unfold read_rows", "  rw [show Array.repeat 17#usize Quintic.ZERO = wide0 from rfl,",
                  "    show Array.repeat 10#usize Quintic.ZERO = points0 from rfl]",
                  "  unfold cursor at run", "  simp only [run,Aeneas.Std.uncurry,bind_ok]",
                  "", """theorem rows (value : sum27 = terminalValue wide27) : Rows := by
  obtain ⟨z,run,w,c,v⟩ := at_end
  exact ⟨z,wide27,run,w,c,v.trans value⟩

#print axioms at_end
#print axioms rows"""])
    yield "AtEnd14", "\n".join(steps) + END


if __name__ == "__main__":
    emit(source())
