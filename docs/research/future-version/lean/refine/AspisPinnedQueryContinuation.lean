import AspisPinnedQueryCertificates
import AspisPinnedRecordedAnswers
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open AspisV8R19.SamplerWords AspisV8R19.Q22WordScan
def queryNumbers : List Nat := [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591,121402,165038,71479,187875]
def pinnedQueries : Fin 22 → Fin 262144 := fun j =>
  ⟨queryNumbers[j.val]!, by fin_cases j <;> simp [queryNumbers]⟩
theorem query_words0 : words 18 reply0096 = [44215,143612,18985,39570,208154,79656,190760,202807] := by rfl
theorem query_words1 : words 18 reply0098 = [236470,252643,3649,126201,219971,216710,214913,175893] := by rfl
theorem query_words2 : words 18 reply0100 = [252307,58591,121402,165038,71479,187875,94582,12310] := by rfl
theorem query_scan0 : scan ⟨[],0⟩ (words 18 reply0096) = (⟨[44215,143612,18985,39570,208154,79656,190760,202807],8⟩,false) := by
  rw [query_words0]
  rw [scan_fresh [] 0 44215 [143612,18985,39570,208154,79656,190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215] 1 143612 [18985,39570,208154,79656,190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612] 2 18985 [39570,208154,79656,190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985] 3 39570 [208154,79656,190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570] 4 208154 [79656,190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154] 5 79656 [190760,202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656] 6 190760 [202807] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760] 7 202807 [] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rfl
theorem query_scan1 : scan ⟨[44215,143612,18985,39570,208154,79656,190760,202807],8⟩ (words 18 reply0098) = (⟨[44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893],16⟩,false) := by
  rw [query_words1]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807] 8 236470 [252643,3649,126201,219971,216710,214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470] 9 252643 [3649,126201,219971,216710,214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643] 10 3649 [126201,219971,216710,214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649] 11 126201 [219971,216710,214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201] 12 219971 [216710,214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971] 13 216710 [214913,175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710] 14 214913 [175893] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913] 15 175893 [] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rfl
theorem query_scan2 : scan ⟨[44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893],16⟩ (words 18 reply0100) = (⟨[44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591,121402,165038,71479,187875],22⟩,true) := by
  rw [query_words2]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893] 16 252307 [58591,121402,165038,71479,187875,94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307] 17 58591 [121402,165038,71479,187875,94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591] 18 121402 [165038,71479,187875,94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591,121402] 19 165038 [71479,187875,94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591,121402,165038] 20 71479 [187875,94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  rw [scan_fresh [44215,143612,18985,39570,208154,79656,190760,202807,236470,252643,3649,126201,219971,216710,214913,175893,252307,58591,121402,165038,71479] 21 187875 [94582,12310] (by simp) (by omega) (by simp)]
  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]
  exact scan_complete _ _ _ (by simp)
def queryBlocks : List State := [reply0096,reply0098,reply0100,reply0102,reply0104,reply0106,reply0108,reply0110]
def queryAdvances : List State := [reply0097,reply0099,reply0101,reply0103,reply0105,reply0107,reply0109,reply0111]
theorem query_selected :
    R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 queryBlocks queryAdvances reply0095 =
      (.ok queryNumbers,reply0101) := by
  unfold queryBlocks queryAdvances
  rw [R0C.V3.Q22.scanOut]
  simp only [R0C.V3.Q22.q0, show (0:Nat)<64 by omega, ite_true, query_scan0,
    Bool.false_eq_true, ite_false]
  rw [R0C.V3.Q22.scanOut]
  simp only [show (8:Nat)<64 by omega, ite_true, query_scan1,
    Bool.false_eq_true, ite_false]
  rw [R0C.V3.Q22.scanOut]
  simp only [show (16:Nat)<64 by omega, ite_true, query_scan2]
  rfl

/-- Actual eight-pair query continuation after the recorded absorb. The join
identifying this absorb from the preceding transcript is a separate obligation.
For real SHA-256, RecordedAgreement remains MEASURED, not proved. -/
def queryContinuation (s : State) :=
  (QuerySampler.chain SelectedTranscriptParams.params
    (fun bs xs => R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs s) 8 s [] []).toProgram

theorem query_continuation_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval (fun a => H a.toBytes) (queryContinuation reply0095)).2 =
      (.ok queryNumbers,reply0101) := by
  unfold queryContinuation
  rw [query_pair_step H _ 7 reply0095 reply0096 reply0097 _ _
    (by change H request0096 = reply0096; exact recorded_answer0096 H h)
    (by change H request0097 = reply0097; exact recorded_answer0097 H h)]
  rw [query_pair_step H _ 6 reply0097 reply0098 reply0099 _ _
    (by change H request0098 = reply0098; exact recorded_answer0098 H h)
    (by change H request0099 = reply0099; exact recorded_answer0099 H h)]
  rw [query_pair_step H _ 5 reply0099 reply0100 reply0101 _ _
    (by change H request0100 = reply0100; exact recorded_answer0100 H h)
    (by change H request0101 = reply0101; exact recorded_answer0101 H h)]
  rw [query_pair_step H _ 4 reply0101 reply0102 reply0103 _ _
    (by change H request0102 = reply0102; exact recorded_answer0102 H h)
    (by change H request0103 = reply0103; exact recorded_answer0103 H h)]
  rw [query_pair_step H _ 3 reply0103 reply0104 reply0105 _ _
    (by change H request0104 = reply0104; exact recorded_answer0104 H h)
    (by change H request0105 = reply0105; exact recorded_answer0105 H h)]
  rw [query_pair_step H _ 2 reply0105 reply0106 reply0107 _ _
    (by change H request0106 = reply0106; exact recorded_answer0106 H h)
    (by change H request0107 = reply0107; exact recorded_answer0107 H h)]
  rw [query_pair_step H _ 1 reply0107 reply0108 reply0109 _ _
    (by change H request0108 = reply0108; exact recorded_answer0108 H h)
    (by change H request0109 = reply0109; exact recorded_answer0109 H h)]
  rw [query_pair_step H _ 0 reply0109 reply0110 reply0111 _ _
    (by change H request0110 = reply0110; exact recorded_answer0110 H h)
    (by change H request0111 = reply0111; exact recorded_answer0111 H h)]
  exact query_selected
theorem query_following_absorb_prefix : request0112.take 32 = bytes reply0101 := by rfl
#print axioms query_selected
#print axioms query_continuation_of_recorded
#print axioms query_following_absorb_prefix
theorem query_trace_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval (fun a => H a.toBytes) (queryContinuation reply0095)).1.map (fun q => (q.1.toBytes,q.2)) =
      [pair0096,pair0097,pair0098,pair0099,pair0100,pair0101,pair0102,pair0103,pair0104,pair0105,pair0106,pair0107,pair0108,pair0109,pair0110,pair0111] := by
  unfold queryContinuation
  rw [query_pair_trace H _ 7 reply0095 reply0096 reply0097 _ _
    (by change H request0096 = reply0096; exact recorded_answer0096 H h)
    (by change H request0097 = reply0097; exact recorded_answer0097 H h)]
  rw [query_pair_trace H _ 6 reply0097 reply0098 reply0099 _ _
    (by change H request0098 = reply0098; exact recorded_answer0098 H h)
    (by change H request0099 = reply0099; exact recorded_answer0099 H h)]
  rw [query_pair_trace H _ 5 reply0099 reply0100 reply0101 _ _
    (by change H request0100 = reply0100; exact recorded_answer0100 H h)
    (by change H request0101 = reply0101; exact recorded_answer0101 H h)]
  rw [query_pair_trace H _ 4 reply0101 reply0102 reply0103 _ _
    (by change H request0102 = reply0102; exact recorded_answer0102 H h)
    (by change H request0103 = reply0103; exact recorded_answer0103 H h)]
  rw [query_pair_trace H _ 3 reply0103 reply0104 reply0105 _ _
    (by change H request0104 = reply0104; exact recorded_answer0104 H h)
    (by change H request0105 = reply0105; exact recorded_answer0105 H h)]
  rw [query_pair_trace H _ 2 reply0105 reply0106 reply0107 _ _
    (by change H request0106 = reply0106; exact recorded_answer0106 H h)
    (by change H request0107 = reply0107; exact recorded_answer0107 H h)]
  rw [query_pair_trace H _ 1 reply0107 reply0108 reply0109 _ _
    (by change H request0108 = reply0108; exact recorded_answer0108 H h)
    (by change H request0109 = reply0109; exact recorded_answer0109 H h)]
  rw [query_pair_trace H _ 0 reply0109 reply0110 reply0111 _ _
    (by change H request0110 = reply0110; exact recorded_answer0110 H h)
    (by change H request0111 = reply0111; exact recorded_answer0111 H h)]
  rfl
#print axioms query_trace_of_recorded
/-- Include the query absorb and every speculative pair read. This program
starts at the recorded request; its earlier transcript attachment is open. -/
def recordedQueryProgram : Program Bytes State AspisV8R19.Q22SamplerProgram.Result :=
  .ask request0095 (fun st => rename FS2.Duplex.Addr.toBytes (queryContinuation st))

theorem recorded_query_result (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H recordedQueryProgram).2 = (.ok queryNumbers,reply0101) := by
  rw [recordedQueryProgram, ask_result, recorded_answer0095 H h, eval_rename]
  exact query_continuation_of_recorded H h

theorem recorded_query_trace (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H recordedQueryProgram).1 =
      [pair0095,pair0096,pair0097,pair0098,pair0099,pair0100,pair0101,pair0102,
       pair0103,pair0104,pair0105,pair0106,pair0107,pair0108,pair0109,pair0110,pair0111] := by
  simp only [recordedQueryProgram, eval, recorded_answer0095 H h, eval_rename, mapView, Function.comp_def]
  rw [query_trace_of_recorded H h]
  rfl
#print axioms recorded_query_result
#print axioms recorded_query_trace
end AspisRefine.Pinned
