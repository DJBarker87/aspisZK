"""Specialise the OrderedHistory and PoolOpsRef byte proofs to offset 50."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
src = here.parent / "funds11"
oh = (src / "OrderedHistory.lean").read_text()
ops = (src / "PoolOpsRef.lean").read_text()


def block(text, start, stop):
    a = text.index(start)
    return text[a:text.index(stop, a)].rstrip() + "\n\n"


def lemma(name, text=oh):
    return block(text, "private theorem " + name + " ", "\n\n")


head = block((here / "proofs/Vault7.lean").read_text(), "import AspisV2Pool.Funs", 'macro "vaultLane"')
head = head.replace("V2.Pin7", "V2.Pin7.Master").replace("stepVaultTry", "stepMasterTry")
head += "open Aeneas.Std.Result\n\n"
head += lemma("fail_eq_ok_false") + lemma("list_setSlice_getElem?_local")
for name in ("slice_index_mut_range_copy_lt_props", "array_index_mut_range_copy_lt_props"):
    head += lemma(name).replace("k < st.val →", "(k < st.val ∨ en.val ≤ k) →")
for name in ("oh_usize_size_ge_32", "oh_usize_wadd", "oh_usize_wmul", "oh_usize_add_val",
             "oh_array_splice_range_spec"):
    head += lemma(name)
head += block((src / "Poseidon24Ref.lean").read_text(), "theorem aeneas_loop_spec ", "\n\n")
head += lemma("if_bool_direct_err_inv'", ops).replace("ok_err_ne_ok'", "ok_err_ne_ok")

enc = block(oh, "private theorem encode_master_bytes_0_2", "  have hLowEq :")
enc = enc.replace("private theorem encode_master_bytes_0_2", "theorem encode_bump")
enc = enc.replace("bs.val[0]? = some 65#u8 ∧ bs.val[2]? = some 77#u8",
                  "bs.val[50]? = some m.vault_authority_bump")
enc = enc[:enc.index("  have hs1Eq")] + enc[enc.index("  obtain ⟨o2,"):]
enc = enc.replace("  obtain ⟨⟨s3, back1", "  obtain ⟨bumped, hbump, hEnc⟩ := bind_ok_inv hEnc\n  obtain ⟨⟨s3, back1")
enc = enc.replace("stepTry ", "stepMasterTry ").replace("∀ k < 4,", "∀ k < 64,").replace("4 ≤ i2.val", "64 ≤ i2.val")
enc += """  rw [hOutLow 50 (by decide)]
  rw [array_index_mut_range_copy_lt_props h4 hc4 50 (.inl (by omega))]
  rw [array_index_mut_range_copy_lt_props h3 hc3 50 (.inl (by unfold MASTER_IDENTITY_OFFSET; decide))]
  rw [hUpd ho9 50 (by unfold MASTER_HAS_CHECKPOINT_OFFSET; decide),
      hUpd ho8 50 (by unfold MASTER_INITIALIZED_MASK_OFFSET; decide)]
  rw [array_index_mut_range_copy_lt_props h2 hc2 50 (.inr (by unfold MASTER_INITIALIZED_MASK_OFFSET; decide))]
  rw [array_index_mut_range_copy_lt_props h1 hc1 50 (.inr (by decide))]
  unfold Array.update at hbump
  split at hbump
  · exact False.elim (fail_eq_ok_false hbump)
  · rw [← Result.ok_injective hbump, Array.from_val]
    have len : o5.val.length = 384 := o5.property
    change (o5.val.set 50 m.vault_authority_bump)[50]? = _
    simp [len]

"""

dec = """theorem decode_bump {bytes : Slice U8} {m : PoolV1PairForestMasterV1}
    (h : decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m)) :
    Slice.index_usize bytes 50#usize = .ok m.vault_authority_bump := by
"""
dec += block(ops, "  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h", "\n\n")
for label in ("bind_ok_inv", "ok_err_ne_ok"):
    dec = dec.replace(label + "'", label)
dec = dec.replace("stepTry'", "stepMasterTry")
for _ in range(2):
    dec = dec.replace(block(dec, "    have hIdDec :", "    obtain ⟨_, _, h⟩").rstrip() + "\n", "", 1)
skip = "    obtain ⟨_, _, h⟩ := bind_ok_inv h\n"
dec = dec.replace(skip * 8 + "    stepMasterTry h _v2",
                  skip * 2 + "    obtain ⟨_, hb, h⟩ := bind_ok_inv h\n" + skip * 6 + "    stepMasterTry h _v2")
dec = dec.replace("exact decode_pool_identity_v1_asset_can hIdDec", "exact hb")
assert dec.count("_, hb, h") == 2
out = Path(sys.argv[1])
out.write_text(head + enc + dec + """#print axioms encode_bump
#print axioms decode_bump
end V2.Pin7.Master
""")
