"""Reuse the query word calculation and avoid duplicate definitions from Loop8."""
from pathlib import Path
from hashlib import sha256

v2 = Path(__file__).resolve().parents[1]
out = Path("src")
path = v2 / "prover-refine5" / "TranscriptAndOodRefine.lean"
expected = {f: h for h, f in (s.split() for s in
    (path.parent / "compiled.sha256").read_text().splitlines())}
if sha256(path.read_bytes()).hexdigest() != expected[path.name]:
    raise ValueError(path.name)
text = path.read_text()
# The local hmap_out proof is independent of success. Export exactly this
# calculation so we can reason about the failed scan as well.
header = text[text.index("namespace V2.ProverRefine4"):text.index("/-! ## Module 4a")]
src = text[text.index("theorem queries_eq_wire_indices"):]
hyp = src[src.index("    (f : Fin 64"):src.index("    (s : V2.Sound.RO.Picked")]
hyp = hyp.replace("queryAfterBlocks O b.val\n              (O (transcriptAbsorbKey st.state row payload))",
                  "queryAfterBlocks O b.val d")
body = src[src.index("  have hmap_out"):src.index("  have hcol :")]
(out / "Words9.lean").write_text("import TranscriptAndOodRefine\n" + header +
    "theorem outputs9 (O : Bytes → Block) (d : Block)\n" + hyp +
    "    : queryOutputs O 8 d = (List.ofFn f).map lineIndex := by\n" + body.replace("affineInc st_i", "Usize.wrapping_add st_i 1#usize").replace("rw [hrec]", "erw [hrec]") +
    "  exact hmap_out\n\n#print axioms outputs9\nend\nend V2.ProverRefine4\n")

for name in ("Encode8", "Calls8", "Schedule8", "Events8"):
    src = (v2 / "coupling8" / (name + ".lean")).read_text()
    (out / (name + ".lean")).write_text(src.replace("import Loop8", "import WireAssemblyPart1"))

# Preserve the two loops, strengthening the postcondition of each induction.
# A completion on word eight is first visible at the next block, if any.
loops = text[text.index("private theorem queries_words_loop"):text.index("/-- **Headline `TranscriptF5.queries`")]
def change(before, after):
    global loops
    if loops.count(before) != 1:
        raise ValueError(before)
    loops = loops.replace(before, after)

change("k) (seenQueries a n) := by", """k) (seenQueries a n) ∧
      (stop = true ↔ 0 < k ∧ (scanList (k-1) (queryWords b i k) (seenQueries a n)).length = 21) := by""")
change("false, ?_, ok, rfl, rfl⟩", "false, ?_, ok, rfl, rfl, by simp⟩")
change("(scanList_full _ _ _ hlen21).symm⟩", """(scanList_full _ _ _ hlen21).symm,?_⟩
      swap
      · rw [scanList_full _ _ _ hlen21,hlen21]; simp""")
change("hpost, hscan⟩ :=\n        ih", "hpost, hscan, test⟩ :=\n        ih")
change("stop, ?_, hg, ?_, ?_⟩", "stop, ?_, hg, ?_, ?_, ?_⟩")
change("rw [hscan]; congr 1; rw [hseen']; split_ifs <;> rfl", """rw [hscan]; congr 1; rw [hseen']; split_ifs <;> rfl
      · have short : (seenQueries a n).length ≠ 21 := by
          rw [seenQueries,List.length_take,a.property,UScalar.ofNatCore_val_eq,Nat.min_eq_left ok.1]
          exact hfull
        rw [test]
        cases k with
        | zero => simp [scanList,short]
        | succ k =>
          simp only [Nat.add_sub_cancel,Nat.succ_pos,true_and,queryWords,scanList,ite_eq_right short]
          rw [hseen']; split_ifs <;> rfl""")
change("p d) (seenQueries a n) := by", """p d) (seenQueries a n) ∧
      ∀ j, j+1 ≤ p → j+1 < k →
        ((scanList (8*j+7) (queryOutputs O k d) (seenQueries a n)).length = 21 ↔ p = j+1) := by""")
change("le_rfl, by simp, by simp, rfl⟩", "le_rfl, by simp, by simp, rfl, by intros; omega⟩")
change("hpost, hscan⟩ :=", "hpost, hscan, test⟩ :=")
change("    unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only; rw [hstep]", """    have zeroTest : (scanList (8*0+7) (queryOutputs O (k+1) d) (seenQueries a n)).length = 21 ↔
        stop = true := by
      rw [test, and_iff_right (by decide : 0 < 8),queryOutputs]
      exact congrArg (fun xs : List U32 => xs.length = 21)
        (scanPrefix9 7 _ _ _ (le_trans (by decide : 7 ≤ 8) hqw_len.ge)) |>.to_iff
    unfold TranscriptF5.queries_loop0; rw [loop]; dsimp only; rw [hstep]""")
change("fun _ => hv21, ?_⟩", """fun _ => hv21, ?_,?_⟩
      rotate_left 2
      · intro j hj _
        rw [show j = 0 by omega,zeroTest]; simp""")
change("hle', _, hfull', hres'⟩", "hle', pos', hfull', hres', tests⟩")
change("hfull' (by omega), ?_⟩", """hfull' (by omega), ?_,?_⟩
      rotate_left 2
      · intro j hj hk
        cases j with
        | zero =>
          have pos := pos' (by omega)
          rw [zeroTest]; simp; omega
        | succ j =>
          rw [show 8*(j+1)+7 = 8+(8*j+7) by omega,queryOutputs,
            scanList_append _ _ _ _ _ hqw_len,← hscan,Nat.succ.injEq]
          exact tests j (by omega) (by omega)""")
loops = loops.replace("queries_words_loop", "wordsCut9").replace("queries_blocks_loop", "blocksCut9")
final = text[text.index("theorem transcript_queries_refines"):text.index("/-- Exact bridge from `scanList`")]
final = final[:final.index("      QueriesGood u v")] + """      ∀ j, j+1 ≤ p → j+1 < 8 →
        ((scanList (8*j+7) (queryOutputs O 8 d) []).length = 21 ↔ p = j+1) := by
""" + final[final.index("  dsimp only"):final.index("    have hscan8")] + """    refine ⟨u,v,⟨p,hle⟩,?_,tests⟩
""" + final[final.index("    unfold TranscriptF5.queries"):]
final = final.replace("transcript_queries_refines", "cut9").replace("queries_blocks_loop", "blocksCut9")
final = final.replace("hfull, hscan⟩", "hfull, hscan, tests⟩").replace("at hscan", "at tests")
helpers = ("private def affineInc (j : Usize) : Usize := Usize.wrapping_add j 1#usize\n" +
           text[text.index("private theorem scanList_full"):text.index("theorem queryWord_val")] +
           text[text.index("private theorem queries_dup_refines"):text.index("private theorem queries_words_loop")])
(out / "Cut9.lean").write_text("import TranscriptAndOodRefine\n" + header + helpers + """
private theorem scanPrefix9 (n : ℕ) (xs ys acc : List U32) (h : n ≤ xs.length) :
    scanList n (xs ++ ys) acc = scanList n xs acc := by
  induction n generalizing xs acc with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.cons_append,scanList]
      split
      · rfl
      · exact ih _ _ (by simpa using h)

""" + loops + final + "#print axioms cut9\nend\nend V2.ProverRefine4\n")
