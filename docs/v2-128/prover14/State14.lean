import Terminal14
import Public14
import Digest14_0

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover7.Withdrawal (stmt encoded)
open V2.Prover8.Witness V2.Prover9 V2.Prover12 V2.Prover14.Frames
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic f5w24_format f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
attribute [local irreducible] padded paddedVec body startBytes V2.Prover8.Witness.sumcheck folds sumcheckPart27
  V2.Prover12.recorded decoded last sha256Real stmt

theorem initial_state :
    ∃ root, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        sem { «end» := 32#usize } = Result.ok root ∧
      realHash.digest () (publicParts pub root) = Result.ok d0 := by
  obtain ⟨root,e,rv⟩ := slice_index_range_to_u8_ok sem 32#usize (by rw [sem_len]; decide)
  have br : bytes root.val = startBytes.drop 16 := by
    rw [rv,bytes,List.map_take]
    change (bytes sem.val).take 32 = _
    rw [sem,read_bytes,padded,body]
    simp only [List.append_assoc,List.take_take,UScalar.ofNatCore_val_eq]
    rw [List.drop_append_of_le_length (by rw [startBytes_len]; decide)]
    exact List.take_left' (by rw [List.length_drop,startBytes_len]; decide)
  have pk : bytes pub.val = publicKey := by
    have h := @payload_eq minimal
    rw [payload,vec_deref_val_w] at h
    exact h
  refine ⟨root,e,?_⟩
  rw [(pureDigest32_spec sha256Real).1,public_key pub root encoded.choose_spec.2,pk,br,hash0]

theorem parse27 {s : Slice U8} (h : bytes s.val = sumcheckPart27) :
    parse_record_f5 27#u8 s = Result.ok (.Ok last) := by
  have hv : validRecord 27#u8 (bytes s.val) := by
    rw [h]
    exact ⟨sumcheckPart27_len,by unfold tagHeader tagged sumcheckPart27; decide +kernel⟩
  have p := parse_tagged 27#u8 (by decide) s
  rw [ite_eq_left hv] at p
  obtain ⟨d,run,hd⟩ := p
  have eq : d = last := by
    apply unique_slice
    rw [answer_bytes,hd,bytes,List.map_drop]
    exact congrArg (List.drop 5) h
  rw [eq] at run
  exact run

def Rows :=
  ∃ sum wide, read_rows realHash sem () d0 (Array.repeat 17#usize Quintic.ZERO)
      (Array.repeat 10#usize Quintic.ZERO) =
    Result.ok (.Ok (5619#usize,d81,sum),wide,recorded.alpha) ∧
      WideOK wide ∧ CanonF sum ∧ absF sum = terminalValue wide

theorem semantic_of_rows (lib : Pinned11) (rows : Rows) : Semantic lib := by
  obtain ⟨sum,wide,run,hw,cs,endEq⟩ := rows
  obtain ⟨root,er,initialRun⟩ := initial_state
  obtain ⟨tail,et,bt⟩ := row27
  obtain ⟨s,r,rem,c,term,es,ech,ec,eterm,ct,vt⟩ := read_claims lib wide hw
  obtain ⟨mask,eta,prod,tot,em,ee,ep,ea,test⟩ := read_mask lib wide hw term ct vt sum cs endEq
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  have sl : Slice.len sem = 8024#usize := UScalar.val_eq_imp _ _ sem_len
  have enc : stmt.encode_public_bytes = Result.ok (.Ok pub) := encoded.choose_spec.1
  have count : Usize.wrapping_mul 4#usize COLS = 120#usize := by
    rw [COLS,wrapping_product _ _ 120#usize rfl]
  unfold Semantic read_state_f5_with_slices
  simp only [size,sl,bind_ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,er,enc,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.lift,Aeneas.Std.uncurry]
  change (realHash.digest () (publicParts pub root) >>= _) = _
  rw [initialRun,bind_tc_ok]
  simp only [run,et,parse27 bt,count,(initial lib).1,es,ech,ec,eterm,em,ee,ep,ea,test,
    Bool.false_eq_true,↓reduceIte,bind_ok,Aeneas.Std.uncurry]

#print axioms initial_state
#print axioms parse27
#print axioms semantic_of_rows
end
end V2.Prover14.Opening
