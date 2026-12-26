import Six11
namespace V2.Prover11.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover10.Frames V2.Prover9 V2.Prover8.Witness
open aspis_core.field.decic aspis_core.field.quintic f5w24_one_tx
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
attribute [local irreducible] paddedVec padded body round0 round1 foldsPart2 foldsPart3

theorem round_bytes (start stop : Usize) (hab hb) :
    bytes (region start stop hab hb).val = (padded.drop start.val).take (stop.val-start.val) := by
  rw [(read_region start stop hab hb).2,← padded_bytes]
  simp only [bytes,List.map_take,List.map_drop]

theorem r0 : bytes round0.val = foldsPart2 := by
  let pre := startBytes ++ sumcheck ++ foldsPart0 ++ foldsPart1
  have len : pre.length = 9880 := by
    simp only [pre,List.length_append,startBytes_len,sumcheck_len,foldsPart0_len,foldsPart1_len]
  have eq : padded = pre ++ foldsPart2 ++
      (foldsPart3 ++ foldsPart4 ++ opens ++ area0 ++ area1 ++ area2 ++ List.replicate 900 0) := by
    simp only [padded,body,pre,folds,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rw [round0,round_bytes]
  change (padded.drop 9880).take 240 = _
  rw [eq,List.append_assoc,← len,List.drop_left,List.take_append_of_le_length foldsPart2_len.ge,
      List.take_of_length_le foldsPart2_len.le]

theorem r1 : bytes round1.val = foldsPart3.drop 32 := by
  let pre := startBytes ++ sumcheck ++ foldsPart0 ++ foldsPart1 ++ foldsPart2
  have len : pre.length = 10120 := by
    simp only [pre,List.length_append,startBytes_len,sumcheck_len,foldsPart0_len,foldsPart1_len,foldsPart2_len]
  have eq : padded = pre ++ foldsPart3 ++
      (foldsPart4 ++ opens ++ area0 ++ area1 ++ area2 ++ List.replicate 900 0) := by
    simp only [padded,body,pre,folds,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have l : (foldsPart3.drop 32).length = 240 := by rw [List.length_drop,foldsPart3_len]
  rw [round1,round_bytes]
  change (padded.drop (10120+32)).take 240 = _
  rw [eq,List.append_assoc,← len,← List.drop_drop,List.drop_left,
    List.drop_append_of_le_length (by rw [foldsPart3_len]; decide),
    List.take_append_of_le_length l.ge,List.take_of_length_le l.le]

theorem pack_raw (x : Quintic) (h : CanonF x) : packF (raw x) = quinticBytes x := by
  have e (i : Fin 5) : coord (raw x) i % pNat = (limb x i.val).val := by
    unfold CanonF at h
    fin_cases i <;> apply Nat.mod_eq_of_lt
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  simp only [packF,e,quinticBytes,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.append_nil,Fin.val_zero,Fin.val_succ,List.append_assoc]

theorem pack_bytes (x : Decic) (h : CanonG x) :
    encodeG (absG x) = decicBytes x := by
  change encodeG (evalG (raw x.lo,raw x.hi)) = _
  rw [pack_ok]
  exact congrArg₂ List.append (pack_raw _ h.1) (pack_raw _ h.2)

def quarter : GNat := ((536870912,0,0,0,0),fZero)

theorem quarter_value :
    evalG quarter = algebraMap F G (algebraMap M F (absM31 weights.QUARTER)) := by
  simp [evalG,quarter,evalF,fZero,eval5,absM31,AspisV2Prover.weights.QUARTER]

def horner (a b : GNat) (c : Fin 6 → GNat) : GNat :=
  gAdd (c 0) (gMul a (gAdd (c 1) (gMul a (gAdd (c 2) (gMul a (gAdd (c 3) (gMul a
    (gAdd (gSub (gMul b quarter) (c 0)) (gMul a (gAdd (c 4) (gMul a (c 5))))))))))))

theorem finish (s : Slice U8) (cs : Fin 6 → Decic) (hc : ∀ i, CanonG (cs i))
    (len : s.val.length = 240)
    (parts : ∀ k : Fin 6, ((bytes s.val).drop (40*k.val)).take 40 = decicBytes (cs k))
    (x y : Decic) (hx : CanonG x) (hy : CanonG y)
    {a b : GNat} (xa : absG x = evalG a) (yb : absG y = evalG b) :
    ∃ w, finish_relation_round_g s x y = Result.ok (.Ok w) ∧ CanonG w ∧
      absG w = evalG (horner a b (fun i => (raw (cs i).lo,raw (cs i).hi))) := by
  obtain ⟨w,ok,can,eq⟩ := finish_relation_round_g_refines s len cs hc
    (fun k => by simpa only [bytes,List.map_take,List.map_drop] using parts k) x y hx hy
  refine ⟨w,ok,can,?_⟩
  rw [eq]
  simp only [horner,evalG_gAdd,evalG_gSub,evalG_gMul,quarter_value,xa,yb]
  rfl

#print axioms r0
#print axioms r1
#print axioms pack_bytes
#print axioms finish
end
end V2.Prover11.Arith
