"""Reuse the version 5 master inversions in the focused and historical modules."""
from pathlib import Path
import sys

def decode_asset(s):
    start = s.index("theorem decode_pool_v1_pair_forest_master_v1_asset_can")
    end = s.index("theorem load_deposit_inputs_24_asset_can", start)
    step = "    obtain ⟨_, _, h⟩ := bind_ok_inv' h\n"
    anchor = step * 8 + "    stepTry' h _v2"
    assert s[start:end].count(anchor) == 2
    return s[:start] + s[start:end].replace(anchor, step + anchor) + s[end:]


def encode_magic(s):
    start = s.index("private theorem encode_master_bytes_0_2")
    end = s.index("private theorem encode_checkpoint_24_byte0_byte6", start)
    t = s[start:end]
    for anchor, before in [
        ("  obtain ⟨⟨s3, back1", "  obtain ⟨bumped, hbump, hEnc⟩ := bind_ok_inv hEnc"),
        ("    rw [hUpd ho5 k", "    rw [hUpd hbump k (by change k ≠ 50; omega)]")]:
        assert t.count(anchor) == 1
        t = t.replace(anchor, before + "\n" + anchor)
    return s[:start] + t + s[end:]


if __name__ == "__main__":
    d = Path(__file__).resolve().parent.parent / "funds11"
    oh = encode_magic((d / "OrderedHistory.lean").read_text())
    ops = decode_asset((d / "PoolOpsRef.lean").read_text())

    def part(s, begin, end="\n\n"):
        i = s.index(begin)
        return s[i:s.index(end, i)] + "\n\n"

    master = Path(sys.argv[1]).read_text()
    head = part(master, "import ", "private theorem if_bool_direct_err_inv'")
    head = head.replace("V2.Pin7.Master", "V2.Pin7.Header").replace("stepMasterTry", "stepHeaderTry")
    head = head.replace("(k < st.val ∨ en.val ≤ k) →", "k < st.val →")
    head += part(oh, "private theorem slice_index_mut_rangeTo_copy_props")
    head += part(oh, "private theorem array_index_mut_rangeTo_copy_props")
    enc = part(oh, "private theorem encode_master_bytes_0_2").replace("stepTry ", "stepHeaderTry ")
    dec = """abbrev Bytes := Slice U8
def P24 : Nat := 2147483647
""" + part(ops, "private theorem bind_ok_inv'", "private theorem digest_elems_val")
    dec += part(ops, "theorem decode_pool_identity_v1_asset_can")
    dec += part(ops, "theorem decode_pool_v1_pair_forest_master_v1_asset_can")
    dec = dec.replace("stepTry'", "headerTryAsset")
    Path(sys.argv[2]).write_text(head + enc.replace("private theorem encode_master", "theorem encode_master") + dec + """
#print axioms encode_master_bytes_0_2
#print axioms decode_pool_v1_pair_forest_master_v1_asset_can
end V2.Pin7.Header
""")
