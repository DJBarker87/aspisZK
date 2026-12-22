import State14
import WideValue14
import RowView14
import Parse14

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

def carry (row : U8) (b : Bytes) (t : Quintic) (x : F) :=
  if row < 16#u8 then x
  else if row = 16#u8 then readF (b.drop 5) 0
  else (IOP.Sequential.restore (RO.Exchange.Strict.Sequential.sem (b.drop 5)) x).val.eval (absF t)

def Valid (r : U8) (b : Bytes) :=
  validRecord r b ∧ (¬ r < 16#u8 → clearWords ((tagged r).2.val/4) (b.drop 5) = true)

theorem tail_run {r : U8} {b : Bytes} {d : Slice U8} (hr : r.val < 27)
    (hv : Valid r b) (hd : bytes d.val = b.drop 5)
    (j : Usize) (n : Block) (t old : Quintic) (ct : CanonF t) (co : CanonF old) :
    ∃ sum, rowTail r j d old n t = Result.ok (.Ok (j,n,t,sum)) ∧ CanonF sum ∧
      absF sum = carry r b t (absF old) := by
  by_cases lt : r < 16#u8
  · exact ⟨old,by simp only [rowTail,lt,↓reduceIte],co,by rw [carry,ite_eq_left lt]⟩
  have hw := valid_words _ _ (hv.2 lt)
  have len : d.val.length = (tagged r).2.val := by
    have eq := congrArg List.length hd
    simpa only [bytes,List.length_map,List.length_drop,hv.1.1,Nat.add_sub_cancel_left] using eq
  by_cases eq : r = 16#u8
  · subst r
    have ok : CanonF (unpack d) := by
      rw [unpack_ok,hd]
      exact fun i hi => hw ⟨i,hi⟩
    refine ⟨unpack d,?_,ok,?_⟩
    · simp only [rowTail,lt,↓reduceIte,f_parse d len,ite_eq_left ok,bind_ok]
    rw [unpack_value,hd,carry,ite_eq_right lt,ite_eq_left rfl]
  have size : (tagged r).2.val = 540 := by
    have e : r.val ≠ 16 := fun h => eq (UScalar.val_eq_imp _ _ h)
    change ¬ r.val < 16 at lt
    rw [tagged,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right e,
      ite_eq_left (by omega)]
    rfl
  rw [size] at len hw
  have good : wordsOK (bytes d.val) 540 := by
    refine ⟨by simp [bytes,len],?_⟩
    rw [hd]
    exact fun i hi => hw ⟨i,hi⟩
  obtain ⟨u,run,cu,vu⟩ := wide_round_f5_refines d len old t co ct good
  refine ⟨u,?_,cu,?_⟩
  · simp only [rowTail,lt,eq,↓reduceIte,run,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [vu,hd,carry,ite_eq_right lt,ite_eq_right eq]

attribute [local irreducible] padded body sha256Real

theorem record_run {r : U8} {i j : Usize} {b : Bytes} {a u v n : Block} {t : Quintic}
    (hr : r.val < 27) (hi : 16 + i.val = recordOffset r.val) (hj : rowEnd r i = j)
    (row : rowRecord padded r = b) (valid : Valid r b)
    (absorb : sha256Real (octets (value a) ++ [0,(160+r.val).toUInt8] ++ b) = u)
    (draw : sha256Real (octets (value u) ++ [1]) = v)
    (advance : sha256Real (octets (value u) ++ [2]) = n)
    (ct : CanonF t) (vt : asF v = raw t)
    (old : Quintic) (co : CanonF old) :
    ∃ sum, read_row realHash r sem i () a old = Result.ok (.Ok (j,n,t,sum)) ∧
      CanonF sum ∧ absF sum = carry r b t (absF old) := by
  obtain ⟨s,es,bs⟩ := fetch_record padded r hr.le sem sem_len (read_bytes _ _ _ _) i hi
  rw [row] at bs
  have p := parse_tagged r hr.le s
  rw [ite_eq_left (by rw [bs]; exact valid.1)] at p
  obtain ⟨d,pd,hd⟩ := p
  have bd : bytes d.val = b.drop 5 := by
    rw [hd,bytes,List.map_drop]
    exact congrArg (List.drop 5) bs
  have len : s.val.length = 5 + (tagged r).2.val := by
    simpa only [bytes,List.length_map] using (congrArg List.length bs).trans valid.1.1
  have hk : sha256Real (taggedKey r a s) = u := by
    rw [taggedKey,rowFrame,bs,← List.append_assoc,absorb]
  obtain ⟨x,cx,vx,run⟩ := tag_calls r a s (tagged r).2 len (rowTail r (rowEnd r i) d old)
  rw [hk,suffix,draw,scalar_eq vt] at vx
  rw [row_view r hr sem i a old s d es pd,run,hk,suffix,advance,absF_injective cx ct vx,hj]
  exact tail_run hr valid bd j n t old ct co

#print axioms tail_run
#print axioms record_run
end
end V2.Prover14.Opening
