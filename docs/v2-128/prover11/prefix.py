"""Extract the two symbolic prefixes before the first use of SumAt."""
import argparse
from hashlib import sha256
from pathlib import Path


def pinned(root, name, digest):
    data = (root / (name + ".lean")).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(name)
    return data.decode()


def padding(root):
    ch = pinned(root, "Checkpoint7",
                "69e7858833a4bc42e59f90aa1d0aa8ece127b029ddff7064cbacce86d85a9c6c")
    run = pinned(root, "Derivation9",
                 "1685b17890084360531c94d967453298d56eaeec10ef01a88d680cae33d7e06f")
    result = "PadSum u.pad1 ∧ PadSum u.pad2 := by"
    ch = ch.replace("namespace V2.Prover7", "namespace V2.Prover11.Pads\nopen V2.Prover7")
    ch = ch.replace("end V2.Prover7", "end V2.Prover11.Pads")
    ch = ch.replace("TraceStateRefines u.noised.state (Payment.base (masked (clean a) ms)) := by", result)
    for i in (1, 2):
        ch = ch.replace(f"hh{i}_z, _⟩", f"hh{i}_z, hp{i}⟩")
    ch = ch.replace("exact state", "exact ⟨hp1,hp2⟩").replace("checkpoint_state", "checkpoint_pad")
    run = run[run.index("namespace V2.Prover9"):run.index("def pub")] + run[run.index("theorem at_helpers"):run.index("#print axioms derive")]
    run = run.replace("TraceStateRefines u.noised.state (Payment.base (masked (clean recovered) ms)) := by", result)
    run = run.replace("checkpoint_state", "Pads.checkpoint_pad").replace("at_helpers", "at_pad")
    return ("import Inactive11\n" + ch + "\nopen V2.Prover11\n" + run
            + "#print axioms at_pad\nend\nend V2.Prover9\n")


def helpers(root):
    text = pinned(root, "CommitHelpersRefine",
                  "7feb7d1bfe8dbb7488208187d1f4248bea825bc6f428fd802c9f92bfb479c8c2")
    lines = text.splitlines(keepends=True)

    def span(first, last):
        return "".join(lines[first-1:last])

    head = span(323, 360).replace("commit_helpers_refines_to_prove_opening", "toSum")
    head = head.replace("SingleOracle", "V2.Prover9.Joint")
    head = head.replace("(hopt : OptionTrySpec) ", "").replace("(hclr : VecClearSpec) ", "")
    head = "".join(line for line in head.splitlines(True) if "termFn" not in line)
    proof = text[text.index("  let c1_root :=" , text.index("ood.z2 := by")):
                 text.index("  obtain ⟨hsum0, hdeg27⟩")]
    proof = proof.replace(":= commit_c2_f5_refines", ":= V2.Prover9.Checked.commit_c2_f5_refines")
    proof = proof.replace("hw6_c, _, _", "hw6_c, _, hw6_v")
    return ("import Pad11\nimport Trees9\nimport CommitHelpersRefine\nimport Evaluation7\n"
            "namespace V2.Prover11\nopen V2.ProverRefine4 V2.Prover7\n"
            + span(13, 126) + span(139, 149) + """
def Helpers (s : IOP.Payment.Statement) (t : IOP.Witness M) (x : V2.ZK3.V M 8246)
    (a : SumIn) : Prop := ∀ k : Fin 426,
  let z := copyCoins (wideOf a)
  if h : k.val < 213 then
    let r := IOP.Payment.Pin3.readRow (rustActiveRow ⟨k.val,h⟩)
    absF (a.cols.h1.val[r]'(by rw [array1024_len]; exact (IOP.Payment.number _).isLt)) =
      rustActOf s t x z k
  else
    let r := IOP.Payment.Pin3.readRow (rustActiveRow ⟨k.val - 213,by omega⟩)
    absF (a.cols.h2.val[r]'(by rw [array1024_len]; exact (IOP.Payment.number _).isLt)) =
      rustActOf s t x z k

""" + head.rstrip() + """\n    (pads : PadSum h1_pad_rows ∧ PadSum h2_pad_rows) :
    ∃ a, beforeSum inst pub hash true shared1024 shared256
      c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
      public_bytes noised base_rows d_rows h1_pad_rows h2_pad_rows =
      Result.ok (core.result.Result.Ok a) ∧ ColumnsRefCanon a.cols ∧
      (∀ j : Fin 17, CanonF (a.wide.val[j.val]'(by rw [array17_len]; exact j.isLt))) ∧
      Helpers s t x a ∧ Cancels a.cols.h1 ∧ Cancels a.cols.h2 := by
""" + proof + """
  have inactive1 : Cancels h1_rows := by
    obtain ⟨h,eq,info⟩ := build_copy_helper_f5w24_refines s _ _ htr_ref _ happ _ _ clam1 cchi1
    have e : h1_act = h := hok_inj (eh1_act.symm.trans eq)
    subst h
    rw [hh1_req]
    exact padded pads.1 (fun j => (info j.val j.isLt).2) (fun j => (hh1_rs j.val j.isLt).2)
  have inactive2 : Cancels h2_rows := by
    obtain ⟨h,eq,info⟩ := build_copy_helper_f5w24_refines s _ _ htr_ref _ happ _ _ clam2 cchi2
    have e : h2_act = h := hok_inj (eh2_act.symm.trans eq)
    subst h
    rw [hh2_req]
    exact padded pads.2 (fun j => (info j.val j.isLt).2) (fun j => (hh2_rs j.val j.isLt).2)
  refine ⟨_, hsum_call, hcols_c, hw7_c, ?_,inactive1,inactive2⟩
  have keep (j : Fin 17) (hj : 13 ≤ j.val) :
      wide7.val[j.val]'(by rw [array17_len]; exact j.isLt) =
      wide4.val[j.val]'(by rw [array17_len]; exact j.isLt) := by
    simp only [hw7_v]
    rw [List.getElem_set_ne (by change 11 ≠ j.val; omega) _, hw6_v j (by omega)]
    simp only [hw5_v]
    rw [List.getElem_set_ne (by change 12 ≠ j.val; omega) _]
  have coins : copyCoins (wideOf ⟨cols,d_coeffs,wide7⟩) =
      ((absF q_lam1,absF q_chi1),(absF q_lam2,absF q_chi2)) := by
    unfold copyCoins wideOf
    dsimp only
    rw [keep 13 (by decide), keep 14 (by decide), keep 15 (by decide), keep 16 (by decide)]
    rw [hw4_val _ (by decide), hw4_val _ (by decide), hw4_val _ (by decide), hw4_val _ (by decide)]
    rfl
  unfold Helpers
  rw [coins]
  exact hrust_act

#print axioms toSum
end
end V2.Prover11
""")


def prefix(root):
    src = pinned(root, "Prefix9",
                 "0a6a1ad7f8149d101c30c51bae63ded2167d2381751cd18adcc01832257b288c")
    prelude = src[src.index("open Aeneas"):src.index("variable [t : Tape]")]
    prelude = prelude.replace(" V2.Prover7.Withdrawal", "\nopen V2.Prover7.Withdrawal (tables stmt recovered encoded input_wf variant statement master)\nopen")
    first = src[src.index("  obtain ⟨mat,run⟩"):src.index("  refine ⟨_,ms,reached")]
    first = first.replace("Fill.geometry_of_counts counts", "Fill.geometry_of_counts (counts libs)")
    first = first.replace("d_coeffs, _, _,", "d_coeffs, pad1, pad2,")
    first = first.replace("hnoised_wf, _, _,", "hnoised_wf, _, balance,")
    first = first.replace("hnoised_wf, _, balance,", "hnoised_wf, changes, balance,")
    first = first.replace("hcan, _, hattempt", "hcan, hpad_z, hattempt")
    return """import Base11
import Helpers11
import Rows11
import Reads11

namespace V2.Prover11
open V2.Prover9
""" + prelude + """
def Balanced (b : Array (Array aspis_core.field.M31 1024#usize) 27#usize) : Prop := ∀ c : Fin 27,
  (∑ r : Fin 1024, if V2.ZK3.Concrete.inactive (Payment.swapDigits r).val then
    absM31 ((b.val[c.val]'(by rw [b.property]; exact c.isLt)).val[r.val]'(by
      rw [(b.val[c.val]'(by rw [b.property]; exact c.isLt)).property]
      exact r.isLt)) else 0) = 0

def AtSum (a : SumIn) (ms : List M) : Prop :=
  ColumnsRefCanon a.cols ∧ (∀ j : Fin 17, CanonF (a.wide.val[j.val]'(by
    rw [a.wide.property]; exact j.isLt))) ∧
  Helpers statement (witness (clean recovered))
    (fun j => ms[(rustToModelOrder.symm j).val]?.getD 0) a ∧
  permuted a.dc a.cols.d ∧ Balanced a.cols.base ∧\n  Payment.base (fromCols a.cols) = Payment.base (masked (clean recovered) ms) ∧\n  Cancels a.cols.h1 ∧ Cancels a.cols.h2

attribute [local irreducible] PadSum Cancels Helpers beforeHelpers\n\ntheorem through_helpers [t : Tape] (libs : PinnedAt11 Tape.O) :
    ∃ a ms, Prover9.sumCall (old libs) = .ok (.Ok a) ∧
      rustRunningSeq Tape.O (salt 126#u8) 8246 0 = some (ms,8246) ∧ AtSum a ms := by
  let lib := old libs
""" + first + """
  have hbase_r : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_rows1.val[c.val]'(by rw [base_rows1.property]; exact c.isLt)).property]; exact j.isLt)) :=
    fun c j => by
      rw [(hb_eq c.val c.isLt j).1]
      exact hnoised_wf.2.2 c.val _ c.isLt j.isLt
  have pads := at_pad lib nonce_ne leaf_ne mat (Fill.reserve true) run ms 8246 seq d p1 p2 (lo lib) (hi lib)\n  have padOK := pads _ reached\n  change PadSum pad1 ∧ PadSum pad2 at padOK\n  obtain ⟨a,call,cc,cw,h,ip⟩ :=
    toSum alg () Tape.O (joint lib) lib.reserve_eq lib.truncate_eq lib.rev32_eq lib.rev8_eq drop_ok
      stmt statement (witness (clean recovered))
      (fun j => ms[(rustToModelOrder.symm j).val]?.getD 0) variant.1 variant.2
      (lo lib) (hi lib) tbl.2.2.1 _ (tree aspis_core.r0.merkle.C2_TAG) (tree 114#u8)
      c1 _ comm base_coeffs1 d_coeffs hbase_c hd_c encoded.choose
      (by rw [encoded.choose_spec.2]; decide)
      noised (tr _ reached) base_rows1 d_rows pad1 pad2 hbase_r (fun j => (hcan j.val j.isLt).1)
      (fun r hr => (hcan r hr).2.1) (fun r hr => (hcan r hr).2.2)
      (fun r hr ha => (hpad_z r hr ha).1) (fun r hr ha => (hpad_z r hr ha).2) padOK
  have success : Prover9.sumCall lib = .ok (.Ok a) := by
    rw [Prover9.sumCall, helperCall, reached, continueAt_ok]
    exact call
  refine ⟨a,ms,success,seq,cc,cw,h,?_⟩
  rw [Prover9.sumCall, helperCall, reached, continueAt_ok] at success
  obtain ⟨ed,ec,eb⟩ := preserved _ _ _ _ _ _ success
  constructor
  · rw [ed,ec]
    exact hd_eq
  have bal : Balanced a.cols.base := by
    rw [eb]
    intro c
    refine Eq.trans (Finset.sum_congr rfl ?_) (balance c.val c.isLt)
    intro r _
    exact congrArg (fun v => if V2.ZK3.Concrete.inactive (Payment.swapDigits r).val then
      absM31 v else 0) (hb_eq c.val c.isLt r).1

  have early : Early a.cols.base ms := by
    rw [eb]
    intro c r hr
    change rowVal base_rows1 c r = _
    unfold rowVal
    rw [(hb_eq c.val c.isLt r).1]
    have e := changes c.val r.val c.isLt hr
    split at e <;> rename_i h
    · rw [ite_eq_left h,e]
    · rw [ite_eq_right h,e,absTrace recovered c r]
  exact ⟨bal,identify seq a.cols early bal,ip⟩

theorem corrected_sum (lib : PinnedAt11 corrected) :
    ∃ a ms, @Prover9.sumCall tape (old lib) = .ok (.Ok a) ∧
      rustRunningSeq corrected (@salt tape 126#u8) 8246 0 = some (ms,8246) ∧ AtSum a ms :=
  @through_helpers tape lib

#print axioms through_helpers
#print axioms corrected_sum
end
end V2.Prover11
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, generate in [("Pad11", padding), ("Helpers11", helpers), ("Prefix11", prefix)]:
        data = generate(args.root)
        path = args.root / (name + ".lean")
        if args.check:
            if path.read_text() != data:
                raise ValueError(name)
        else:
            path.write_text(data)


if __name__ == "__main__":
    main()
