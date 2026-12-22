"""Strengthen PublicBytesRefine's array and vector invariants for withdrawals."""
import argparse
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1] / "prover-refine5"
src = (base / "PublicBytesRefine.lean").read_text().splitlines()


def part(a, b):
    return "\n".join(src[a-1:b]) + "\n"


def digest():
    s = part(243,304)
    s = s.replace("encode_digest24_canonical_ok", "digest_exact")
    s = s.replace("= Result.ok out := by", "= Result.ok out ∧ out.val = digestList d := by")
    s = s.replace("= Result.ok out' := by", "= Result.ok out' ∧\n        out'.val = digestLoop d rem i.val out.val := by")
    s = s.replace("⟨out, ?_⟩", "⟨out, ?_, rfl⟩")
    for i in range(1,5):
        s = s.replace(f"ho{i}, _⟩", f"ho{i}, hv{i}⟩")
    s = s.replace("⟨out', hout'⟩", "⟨out', hout', hv⟩").replace("⟨out', ?_⟩", "⟨out', ?_, ?_⟩")
    s = s.replace("      dsimp only\n      rw [hbd, bind_ok]; exact hout'", """      · dsimp only
        rw [hbd, bind_ok]; exact hout'
      · have hi' : i.val < d.val.length := by rw [d.property]; exact hilt
        simp only [hv, hi12, hv4, hv3, hv2, hv1, digestLoop, List.getElem?_eq_getElem hi',
          Usize.wrapping_add_val_eq, h4i, UScalar.size_def,
          show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
          show (3#usize).val = 3 from rfl, Option.getD_some]
        simp only [Nat.mod_eq_of_lt (usize_lt_pow_big (4*i.val+1) (by omega)),
            Nat.mod_eq_of_lt (usize_lt_pow_big (4*i.val+2) (by omega)),
            Nat.mod_eq_of_lt (usize_lt_pow_big (4*i.val+3) (by omega))]
        rfl""")
    return """
def digestLoop (d : Array M31 10#usize) : ℕ → ℕ → List U8 → List U8
  | 0, _, xs => xs
  | n+1, i, xs =>
    let b := core.num.U32.to_le_bytes (d.val[i]?.getD 0#u32)
    have h : b.val.length = 4 := b.property
    let x0 := xs.set (4*i) (b.val[0]'(by omega))
    let x1 := x0.set (4*i+1) (b.val[1]'(by omega))
    let x2 := x1.set (4*i+2) (b.val[2]'(by omega))
    digestLoop d n (i+1) (x2.set (4*i+3) (b.val[3]'(by omega)))

def digestList (d : Array M31 10#usize) := digestLoop d 10 0 (List.replicate 40 0#u8)
""" + s.replace("  exact hloop 10 0#usize (by decide) (Array.repeat 40#usize 0#u8)", """  obtain ⟨out,ho,hv⟩ := hloop 10 0#usize (by decide) (Array.repeat 40#usize 0#u8)
  exact ⟨out,ho,by rw [hv,Array.repeat_val]; rfl⟩""")


def array_write():
    other = (base / "CommitFoldedAndOpenRefine.lean").read_text().splitlines()
    return "\n".join(other[60:88]) + "\n" + part(111,116) + """      sub.val.length = b.val - a.val ∧
      ∀ {k : Usize} (x : Array U8 k), k.val = b.val - a.val →
        (back x.to_slice).val = out.val.take a.val ++ x.val ++ out.val.drop b.val := by
  have hb : b.val ≤ out.val.length := by rw [out.property]; exact hbl
  obtain ⟨s,f,hm,hv,hf⟩ := array_index_mut_range_u8_ok out a b hab hb
  refine ⟨s,f,hm,by rw [hv]; exact list_length_slice _ _ _ hab hb,?_⟩
  intro k x hk
  rw [hf _ (by rw [Array.val_to_slice,x.property,hk]), Array.val_to_slice]

""" + part(129,166)


def writes(s):
    s = re.sub(r'h(s\d+)⟩ := arr_range', r'h\1, v\1⟩ := arr_range', s)
    return s.replace("encode_digest24_canonical_ok", "digest_exact")


def tree():
    s = part(307,370)
    s = s.replace('incremental_merkle_tree24_encode_ok', 'tree_exact')
    s = s.replace("= Result.ok out := by", "= Result.ok out ∧ out.val = treeList tree := by")
    s = s.replace("= Result.ok out' := by", "= Result.ok out' ∧\n        out'.val = treeLoop tree rem l.val out.val := by")
    s = s.replace("⟨out, ?_⟩", "⟨out, ?_, rfl⟩")
    s = s.replace('hsub_l⟩', 'hsub_l,hback⟩').replace('enc, henc⟩', 'enc, henc, venc⟩')
    s = s.replace("⟨out', hout'⟩", "⟨out', hout', hv⟩").replace("⟨out', ?_⟩", "⟨out', ?_, ?_⟩")
    s = s.replace("      dsimp only\n      rw [hbd, bind_ok]; exact hout'", """      · dsimp only
        rw [hbd, bind_ok]; exact hout'
      · have hi' : l.val < tree.frontier.val.length := by rw [tree.frontier.property]; exact hllt
        have hk : (40#usize).val = i1.val - s.val := by change 40 = _; omega
        rw [hv, hl1, hback enc hk, venc, hs, hi1, treeLoop, dite_eq_left hi']""")
    s = s.replace('root_enc, hroot_enc⟩', 'root_enc, hroot_enc, rootv⟩')
    return """
def treeLoop (t : IncrementalMerkleTree24) : ℕ → ℕ → List U8 → List U8
  | 0, _, xs => xs
  | n+1, i, xs =>
    let data := if h : i < t.frontier.val.length then digestList t.frontier.val[i] else []
    treeLoop t n (i+1) (xs.take (48+40*i) ++ data ++ xs.drop (88+40*i))

def treeList (t : IncrementalMerkleTree24) :=
  let z := List.replicate 848 0#u8
  let x := z.take 0 ++ (core.num.U64.to_le_bytes t.next_leaf_index).val ++ z.drop 8
  treeLoop t 20 0 (x.take 8 ++ digestList t.root ++ x.drop 48)

""" + writes(s) + """  obtain ⟨o,ho,v⟩ := hloop 20 0#usize (by decide) (b1 root_enc.to_slice)
  refine ⟨o,ho,?_⟩
  rw [v, vs1 root_enc (by decide), rootv]
  unfold out1
  rw [vs0 _ (by decide), Array.repeat_val]
  rfl
"""


def payment():
    s = writes(part(472,515))
    s = re.sub(r'⟨a(\d), ha\1⟩',r'⟨a\1, ha\1, va\1⟩',s)
    args = []
    init = "  let x0 := List.replicate 316 0#u8\n"
    for i in range(13):
        a,b = re.search(rf'vs{i}⟩ := arr_range_index_mut_ok .*? (\d+)#usize (\d+)#usize',s).groups()
        arg = re.search(rf'hc{i} := .*?\(Array.to_slice (.*?)\) \(by', s)[1]
        args.append(arg)
        val = {'a2':'digestList p.anchor_root', 'a3':'digestList p.nullifier',
               'a5':'digestList p.change_commitment'}.get(arg,arg+'.val')
        init += f'  let x{i+1} := x{i}.take {a} ++ {val} ++ x{i}.drop {b}\n'
    s = s.replace('p.delivery_digest), ?_⟩','p.delivery_digest), ?_, ?_⟩')
    s = s.replace('    dsimp only\n    rw [hm0', '    · rw [hm0')
    s += "    · simp only [" + ",\n          ".join(f"vs{i} {args[i]} (by decide)" for i in reversed(range(13))) + ",\n          va2,va3,va5,Array.repeat_val]\n      rfl\n"
    return """
def payList (p : WithdrawalPublic24) :=
""" + init + """  x13

theorem pay_exact (p : WithdrawalPublic24) (hv : PaymentPublic24Valid (.Withdrawal p)) :
    ∃ out : Array U8 316#usize, PaymentPublic24.encode (.Withdrawal p) =
        Result.ok (core.result.Result.Ok out) ∧ out.val = payList p := by
    have hval := payment_public24_validate_ok (.Withdrawal p) hv
    unfold PaymentPublic24.encode
    rw [hval, bind_ok]
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue ()) from rfl, bind_ok]
    dsimp only
""" + s


def statement():
    s = part(526,574)
    s = s.replace('⟨pay_enc, hpay⟩ := payment_public24_encode_ok pub.payment hv',
                  '⟨pay_enc, hpay, vp⟩ := pay_exact p hv\n  rw [← hp] at hpay')
    s = s.replace('hlive⟩','hlive, vl⟩').replace('hafter⟩','hafter, va⟩')
    s = s.replace("incremental_merkle_tree24_encode_ok", "tree_exact").replace("⟨o7, ?_, h7l'⟩",
        """⟨o7, ?_, ?_⟩
  case refine_2 =>
    rw [h7l,h6l,h5l,h4l,h3l,h2l,h1l]
    simp only [Array.val_to_slice,vp,vl,va,alloc.vec.Vec.with_capacity,Array.make_val]
    rfl""")
    return """
def statementList (pub : PairForestTerminalStatement24) (p : WithdrawalPublic24) :=
  let t := pub.transition
  [65#u8,83#u8,70#u8,50#u8,52#u8,86#u8,48#u8,49#u8] ++ payList p ++ [t.output_lane] ++
  (core.num.U64.to_le_bytes t.checkpoint_sequence).val ++
  (core.num.U64.to_le_bytes t.live_snapshot.sequence).val ++
  treeList ⟨t.live_snapshot.next_pair_index, t.live_snapshot.current_root, t.live_snapshot.frontier⟩ ++
  treeList ⟨t.candidate_afterstate.next_pair_index, t.candidate_afterstate.next_root,
            t.candidate_afterstate.next_frontier⟩

theorem statement_exact (pub : PairForestTerminalStatement24) (p : WithdrawalPublic24)
    (hp : pub.payment = .Withdrawal p) (hv : PaymentPublic24Valid (.Withdrawal p)) :
    ∃ out : alloc.vec.Vec U8, pub.encode_public_bytes = Result.ok (.Ok out) ∧
      out.val = statementList pub p := by
""" + s


def source():
    header = "import PublicBytesRefine\nimport BlockDomainRefine\nnamespace V2.Prover8.Encoding\nopen V2.ProverRefine4\n" + part(4,13)
    return header + part(56,110) + digest() + array_write() + tree() + payment() + statement() + """
#print axioms pay_exact
#print axioms statement_exact
#print axioms tree_exact
#print axioms digest_exact
end
end V2.Prover8.Encoding
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("encoding source differs")
    else:
        args.output.write_text(data)
