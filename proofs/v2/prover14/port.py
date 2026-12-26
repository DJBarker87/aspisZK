"""Recheck the verifier arithmetic against the prover translation."""
import argparse
from pathlib import Path


HEAD = """
namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option autoImplicit false
"""
END = """
end
end V2.Prover14.Opening
"""


def port(root):
    def part(module, start, stop):
        src = (root / (module + ".lean")).read_text()
        i = src.index(start)
        return src[i:src.index(stop, i)] + "\n"

    def module(deps, body, axioms):
        imports = "".join("import " + n + "\n" for n in deps.split())
        audit = "".join("#print axioms " + n + "\n" for n in axioms.split())
        return imports + HEAD + body + audit + END

    aliases = part("Dense9", "open Lean in", "theorem dense_finish").replace(
        "V2.Prover8.Term", "V2.Prover14.Opening")
    field = (part("Basis", "theorem basis_value", "#print axioms") +
             part("Decode", "def atByte", "theorem limbs_check") +
             part("Decode", "def unpack", "theorem f_parse") +
             part("Decode", "theorem unpack_value", "theorem f_decode") +
             part("LeafBytes", "theorem usize_add_result", "theorem first_len") +
             part("LeafBytes", "theorem leaf_slice", "theorem key_three") +
             part("FieldRead", "theorem slice_word", "#print axioms") +
             part("WideGuard", "theorem groups_ok", "def twice") +
             part("LaneValsRefine", "theorem c1_leaf_bytes_ok", "def hadamardM") +
             part("KeyRows", "def at21 ", "def readyKeys"))
    yield "Read14", module("Prover4Base P9.Packet", field, "field_read groups_ok opening_bytes_ok")
    tools = (aliases + part("Arithmetic9", "theorem reduce_twice", "def add3raw") +
             part("Dense9", "theorem dense_finish", "#print axioms") +
             part("Projection12", "abbrev inc", "theorem quarter_base") +
             part("Projection12", "theorem range_next_lt", "def CircleProjOK"))
    yield "Dots14", module("Read14", tools, "dense_done array_update_ok")
    for name, dep, old, begin, audit in [
        ("Lane14", "Dots14", "LaneValsRefine", "def hadamardM", "lane_vals_f_refines"),
        ("Ext14", "Lane14", "ExtColRefine", "abbrev Row9", "ext_col_vals_f_refines"),
        ("Joint14", "Ext14", "JointBaseRefine", "def openingWord", "joint_base_g_refines"),
    ]:
        body = part(old, begin, "#print axioms").replace("Refine.cap", "cap")
        if name == "Lane14":
            body = part("DomainPoint", "theorem usize_div_ok", "theorem usize_mod_ok") + body
        yield name, module(dep, aliases + body, audit)
    inject = part("CoinDeterminism", "theorem limb_eq_of_abs", "theorem onCircle_unique")
    yield "Inject14", module("Read14", inject, "absF_injective")
    cols = ("open V2.Prover8.Term (Multiplier built build_multiplier prepared_mul_add)\n" +
            part("DecodeData", "def Decoded", "theorem decode_data").replace("(v : Vec", "(v : alloc.vec.Vec") +
            part("TaggedShape", "theorem wrapping_product", "theorem emitted_shape") +
            part("HornerReads", "theorem vector_read", "#print axioms") +
            part("ColumnsRun", "variable {data", "#print axioms"))
    yield "Columns14", module("Dots14 Horner8", cols, "columns_run")
    claim = ("open V2.Prover8.Term (build_multiplier)\n" +
             "abbrev BatchValues := Array Decic 30#usize\n" + aliases +
             part("FirstClaim", "theorem batch_loop1_run", "theorem columnValue_eq_sum"))
    claim = (claim.replace("Refine.cap", "cap").replace("DenseValue", "DenseVal")
             .replace("dense_push", "dense_step").replace("dense_initial", "dense_init")
             .replace("{k : Quintic} {z : Decic}", "{k : Quintic}")
             .replace("(run : batch_parts_and_horner_g_commuted", ":\n    ∃ z, batch_parts_and_horner_g_commuted")
             .replace("Result.ok z) :\n    absG z", "Result.ok z ∧ CanonG z ∧\n    absG z")
             .replace("⟨u, eu, _, ru⟩ := g_scale_add ⟨lo, hi⟩ inactive k ⟨clo, chi⟩ ci ck",
                      "⟨u, eu, cu, ru⟩ := g_mul_f_add ⟨lo, hi⟩ k inactive ⟨clo, chi⟩ ck ci\n  refine ⟨u,?_,cu,?_⟩")
             .replace("eu, bind_ok] at run\n  rw [Result.ok.injEq] at run\n  subst z", "eu, bind_ok]"))
    assert "subst z" not in claim and "∃ z, batch_parts" in claim
    yield "First14", module("Columns14", claim, "batch_parts_value")
    decode = ("open alloc.vec\n" + part("BadWord", "def clear31", "#print axioms") +
              part("ExactChunks", "theorem exact_chunks", "#print axioms") +
              part("DecodeBody", "def enumChunks", "#print axioms") +
              part("DecodeLoop", "theorem vec_step", "#print axioms") +
              part("DecodeData", "theorem decode_data", "#print axioms") +
              part("Reserve", "def reserveF", "#print axioms") +
              part("DecodeSlice", "def noWrapCount", "#print axioms"))
    yield "Decode14", module("Columns14", decode, "decode_data decode_reserved")
    header = part("TranscriptAndOodRefine", "    obtain ⟨slot, back, ea, ca, ra⟩ := prefix_copy buf (by decide) d", "    let blk1 := O")
    assert len(header) < 2500
    step = """theorem query_step {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (a : QueryKeys) (n iter : Usize) (buf : Array U8 33#usize) (old d b t : Block)
    (hb : O (octets (value d) ++ [1]) = b) (ht : O (octets (value d) ++ [2]) = t)
    (m : Usize) (k : ℕ) (hlive : iter.val < 8) (ok : QueriesGood a n)
    (count : n.val + k = m.val)
    (endAt : (k = 8 ∧ m.val < 21) ∨ (k < 8 ∧ m.val = 21))
    (nd : (seenQueries a n ++ queryWords b 0#usize k).Nodup) :
    ∃ u z, TranscriptF5.queries_loop0.body inst hash a n n buf old d iter =
        Result.ok (if decide (m.val = 21) then ControlFlow.done (u,m,t)
                   else ControlFlow.cont (u,m,m,z,b,t,Usize.wrapping_add iter 1#usize)) ∧
      QueriesGood u m ∧ seenQueries u m = seenQueries a n ++ queryWords b 0#usize k := by
""" + header + """
    obtain ⟨u,run,good,seen⟩ := take_words b a n 0#usize m k ok count
      (by simp only [UScalar.ofNatCore_val_eq,Nat.zero_add]; exact endAt) nd
    refine ⟨u,z,?_,good,seen⟩
    unfold TranscriptF5.queries_loop0.body
    dsimp only [x] at ey
    simp only [show iter < 8#usize from hlive, ↓reduceIte, ea, ca, ey, ez,
      Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2, key_one, Array.val_to_slice,
      hy_bytes, hz_bytes, hb, ht, run]
    split <;> rfl
"""
    yield "QueryBlock14", module("QueryWords14", step, "query_step")
    window = (part("ScanOffsets", "theorem semantic_size", "theorem nodes_start") +
              part("SemanticWindow", "theorem semantic_start", "theorem tail_record") +
              part("PaddingWord", "theorem padding_tail", "def zeroPad") +
              part("WireAssemblyPart1", "private theorem slice_index_range_u8_ok", "theorem usize_range_next_lt_w")
                .replace("private theorem", "theorem"))
    yield "Window14", module("Columns14 HidingElimRefine", window.replace("INACTIVE_BYTES,OOD", "INACTIVE_BYTES,G_BYTES,OOD"), "semantic_size row27_start openings_start")
    parse = (part("Decode", "theorem limbs_check", "def unpack") +
             part("Decode", "theorem f_parse", "theorem unpack_value"))
    yield "Parse14", module("Read14", parse, "f_parse")
    tags = (part("LibraryLaws", "theorem equal_bytes", "theorem slice_eq") +
            part("TaggedShape", "def tagged", "theorem shape_tagged") +
            part("TaggedShape", "theorem tagged_limits", "theorem wrapping_product") +
            part("TaggedShape", "theorem emitted_shape", "#print axioms") +
            part("TaggedParse", "def tagHeader", "#print axioms")
            .replace("  expandBranches\n  simp only [erase_tuple,erase_uncurry,size]",
                     "  simp only [Aeneas.Std.uncurry,size]") +
            part("StdSemantics", "theorem chunk_rows", "variable {T F U"))
    yield "Tags14", module("Columns14", tags, "emitted_shape parse_tagged chunk_rows")
    pub = ("open alloc.vec\n" + part("PublicKey", "def publicParts", "theorem root_prefix")
           .replace(": Parts", ": Slice (Slice U8)")
           .replace("Pin3Wire.pin3Header", "V2.Prover14.Frames.domain")
           .replace("  have eq :", """  have domain_header :
      bytes r1_wire.DOMAIN.val ++ bytes DOMAIN_TAG.val ++ [0] ++ le32 2037 = V2.Prover14.Frames.domain := by
    rw [r1_wire.DOMAIN, DOMAIN_TAG]
    rfl
  have eq :"""))
    yield "Public14", module("Early14 Statement9", pub, "public_key")
    inner = aliases + part("LineSumsRefine", "theorem eval5_scale", "/-! ### 2.")
    yield "Inner14", module("Dots14", inner, "line_limb_step line_sums_inner_refines")

    outer = part("LineSumsRefine", "def foldedHalfF", "/-! ### 4.")
    outer = (outer.replace("(xfull : Bytes) (lines : Fin 21 → Line₁)", "")
             .replace("GeoValues xfull lines geo", "V2.Prover12.Geo.Valid geo")
             .replace("half_idx xfull lines", "half_idx")
             .replace("lines", "V2.Prover8.Witness.atLine")
             .replace("LineProjOK", "V2.Prover12.Geo.LineProjOK")
             .replace("hrowGeo⟩ := hgeo.2.2 idx", "hrowGeo, _, _⟩ := hgeo.2.2 idx hlt")
             .replace("hrowGeo.1 ", "hrowGeo ")
             .replace("⟨_, _, lx,", "⟨lx,").replace("⟨_, _, ly,", "⟨ly,"))
    outer = outer.replace("def LineTermOK (x : Bytes) (V2.Prover8.Witness.atLine : Fin 21 → Line₁)",
                          "def LineTermOK (x : Bytes) (lines : Fin 21 → Line₁)")
    a, b = outer.index("def LineTermOK"), outer.index("theorem line_sums_loop0_refines")
    outer = outer[:a] + outer[a:b].replace("V2.Prover8.Witness.atLine", "lines") + outer[b:]
    # Preserve the original import scope for the checked line-sum lemma.
    line = module("Inner14 Projection12", aliases + outer, "line_sums_half_g_refines")
    yield "Line14", line.replace("\nopen V2.Sound.RO.Exchange hiding bytes", " V2.Sound.RO.Exchange")

    wider = ("open V2.Prover8.Term (Multiplier built build_multiplier prepared_mul_add)\n" +
             part("WideScan", "abbrev Coeffs27", "theorem wide_body") +
             part("Order", "abbrev predIx", "def Increasing") +
             part("PrepHorner", "def wideCoeff", "#print axioms") +
             part("WideGuard", "def twice", "theorem wide_invalid") +
             part("SemanticRunningRefine", "theorem wide_round_loop0_values", "theorem restore_sem_eval_eq"))
    yield "WideLoops14", module("Decode14", wider, "horner_wide wide_round_loop0_values wide_round_loop1_refines")
    spec = part("SemanticRunningRefine", "theorem restore_sem_eval_eq", "/-! ### 3.")
    spec = (spec[:spec.index("    (running alpha out")] + """    (running alpha : Quintic) (cr : CanonF running) (ca : CanonF alpha)
    (hok_words : wordsOK (bytes b.val) 540) :
    ∃ out, wide_round_f5 b running alpha = Result.ok (.Ok out) ∧ CanonF out ∧
    absF out = (IOP.Sequential.restore (sem (bytes b.val)) (absF running)).val.eval (absF alpha) := by
""" + spec[spec.index("  have hok :"):])
    spec = (spec[:spec.index("  rw [hrun_eq,")] + "  refine ⟨acc3, hrun_eq, cacc3, ?_⟩\n" +
            spec[spec.index("  rw [vacc3,"):])
    spec = "open V2.Prover8.Term (build_multiplier prepared_mul_add)\n" + spec
    yield "WideValue14", module("WideLoops14", spec, "restore_sem_eval_eq wide_round_f5_refines")

    from textwrap import dedent, indent
    body = part("AspisV2Prover/Funs", "def f5w24_verify.read_row\n", "          if row < 16#u8")
    body = indent(dedent(body[body.index("          let hdr :="):]), "  ")
    body = body.replace("aspis_coredigestDigest32Inst.digest_into hash", "realHash.digest_into ()")
    tags = (part("Header", "theorem row_byte", "theorem header_bytes") +
            part("Header", "theorem advance_bytes", "#print axioms") +
            "def suffix (d : Block) (i : UInt8) := octets (value d) ++ [i]\n" +
            "def rowFrame (r : U8) (b : Bytes) := [0,(160+r.val).toUInt8] ++ b\n" +
            part("TaggedHash", "abbrev Hdr", "#print axioms") +
            part("TagCalls", "def taggedKey", "def tagKeys"))
    tags += """def tagRun {α : Type} (row : U8) (size : Usize) (v1 : Slice U8)
    (state : Block) (finish : Block → Quintic → Result α) : Result α := do
""" + body + """  finish state1 sample

theorem tag_calls {α : Type} (r : U8) (state : Block) (v : Slice U8)
    (size : Usize) (len : v.val.length = 5 + size.val)
    (finish : Block → Quintic → Result α) :
    let d := sha256Real (taggedKey r state v)
    ∃ t, CanonF t ∧ absF t = RO.reduce sampleBasis (value (sha256Real (suffix d 1))) ∧
      tagRun r size v state finish = finish (sha256Real (suffix d 2)) t := by
""" + (part("TagCalls", "  intro d\n", "#print axioms")
       .replace("ordinary_reduce (H ", "ordinary_sample_f_refines (sha256Real ")
       .replace("  intro n", "  have digest := (pureDigest32_spec sha256Real).2")
       .replace("tagHash,", "tagRun,").replace("local_ok,ask_view,Dialogue.read,", "bind_ok,Aeneas.Std.uncurry,digest,")
       .replace("ez1,hz1,Option.map_map,Function.comp_def,tagKeys,List.cons_append,List.nil_append]", "ez1,hz1]"))
    yield "TagRun14", module("QueryRun14", tags, "tag_calls")

    row = (part("RowRead", "def rowEnd", "theorem row_rejected")
           .replace("(s : SolanaDigest)", "").replace(" (n : ℕ) :", " :")
           .replace("(Observed.read_row r b i s state old).view n", "read_row realHash r b i () state old")
           .replace("(tagHash r (tagged r).2 v state s (rowTail r (rowEnd r i) data old)).view n",
                    "tagRun r (tagged r).2 v state (rowTail r (rowEnd r i) data old)")
           .replace("unfold Observed.read_row", "unfold read_row")
           .replace("local_ok,Aeneas.Std.lift", "bind_ok,Aeneas.Std.lift"))
    row = (part("RowTail", "abbrev RowResult", "def tailValue")
           .replace("Plan RowResult", "Result RowResult").replace("pure (", "Result.ok (") +
           row + part("RowOffset", "theorem offset_step", "#print axioms"))
    row = (part("TaggedFrame", "def rowRecord", "def rowFrame") +
           row.replace("bind_ok,Aeneas.Std.lift", "bind_ok,Aeneas.Std.lift,Aeneas.Std.uncurry"))
    row = row.replace("bind_ok,Aeneas.Std.lift,Aeneas.Std.uncurry", "tagRun,rowTail,bind_ok,Aeneas.Std.lift,Aeneas.Std.uncurry").replace("    rfl\n", "    all_goals rfl\n")
    yield "RowView14", module("Tags14 TagRun14", row, "row_view fetch_record")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("src", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, source in port(args.src):
        path = args.src / (name + ".lean")
        if args.check:
            if path.read_text() != source:
                raise ValueError(name)
        else:
            path.write_text(source)
