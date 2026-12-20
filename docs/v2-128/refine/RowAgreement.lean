import RowOffset
import TailWords

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem recover_row {α : Type} (H : Bytes → Block) (h : SHA H) (p : Plan α)
    (r : Result α) (live : p.erase ≠ .div) (ks : List Bytes)
    (eq : ∀ n, (p.view n).read H = some (ks,r)) :
    callsOf p H = ks ∧ p.erase = r := by
  obtain ⟨m,hm⟩ := stable_calls p H h live
  exact Prod.mk.inj (Option.some.inj ((hm m le_rfl).symm.trans (eq m)))

theorem tail_success (r : U8) (last : Usize) (data : Slice U8) (old : Quintic)
    (next : Block) (t : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (run : tailValue r last data old next t = Result.ok (.Ok (j,z,a,u))) :
    j = last ∧ z = next ∧ a = t := by
  unfold tailValue at run
  split at run
  · simp at run; exact ⟨run.1.symm,run.2.1.symm,run.2.2.1.symm⟩
  split at run
  · obtain ⟨v,e,_⟩ := f_decode data
    rw [e,bind_ok] at run
    cases v <;> simp at run
    exact ⟨run.1.symm,run.2.1.symm,run.2.2.1.symm⟩
  cases e : f5w24_verify.wide_round_f5 data old t with
  | ret v =>
    rw [e,bind_ok] at run
    cases v <;> simp at run
    exact ⟨run.1.symm,run.2.1.symm,run.2.2.1.symm⟩
  | vis => simp [e] at run
  | div => simp [e] at run

def rowKey (state : Block) (x : Bytes) (r : U8) :=
  octets (value state) ++ rowFrame r (rowRecord x r)

def rowLog (H : Bytes → Block) (state : Block) (x : Bytes) (r : U8) :=
  let k := rowKey state x r
  [k,suffix (H k) 1,suffix (H k) 2]

theorem read_row_success (H : Bytes → Block) (h : SHA H) (x : Bytes)
    (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (hi : 16 + i.val = recordOffset r.val)
    (run : f5w24_verify.read_row sha r b i s state old = Result.ok (.Ok (j,z,a,u))) :
    let d := H (rowKey state x r)
    validRecord r (rowRecord x r) ∧
    (r.val ≠ 4 → wordsOK ((rowRecord x r).drop 5) (tagged r).2.val) ∧ 16 + j.val = recordOffset (r.val+1) ∧
    z = H (suffix d 2) ∧ CanonF a ∧ absF a = RO.reduce sampleBasis (value (H (suffix d 1))) ∧
    callsOf (Observed.read_row r b i s state old) H = rowLog H state x r := by
  intro d
  let p := Observed.read_row r b i s state old
  have eq : p.erase = Result.ok (.Ok (j,z,a,u)) := (Observed.back_read_row _ _ _ _ _ _).trans run
  have live : p.erase ≠ .div := by rw [eq]; exact ok_not_div
  obtain ⟨v,get,hv⟩ := fetch_record x r hr.le b len wire i hi
  have parse := parse_tagged r hr.le v
  split at parse
  · rename_i valid
    obtain ⟨data,parse,drop⟩ := parse
    have size : v.val.length = 5 + (tagged r).2.val := by simpa [bytes] using valid.1
    obtain ⟨t,can,red,observed⟩ := row_calls H r hr b i s state old v data size get parse
    obtain ⟨keys,out⟩ := recover_row H h p _ live _ observed
    obtain ⟨hj,hz,ha⟩ := tail_success _ _ _ _ _ _ _ _ _ _ (out.symm.trans eq)
    have n : (bytes data.val).length = (tagged r).2.val := by simp [drop,bytes,size]
    have w := tail_words r hr _ data n old _ t _ _ _ _ (out.symm.trans eq)
    rw [drop,bytes,List.map_drop,← bytes,hv] at w
    rw [hv] at valid
    rw [ha,hz]
    have k : taggedKey r state v = rowKey state x r := by rw [taggedKey,hv,rowKey]
    rw [k] at red ⊢
    refine ⟨valid,w,?_,rfl,can,red,?_⟩
    · rw [hj,cursor_end r hr.le i hi,(offset_step r hr.le).2 hr]
      omega
    · unfold tagKeys at keys
      rw [k] at keys
      exact keys
  · have fail := recover_row H h p (.ok (.Err .Semantic)) live [] (by
      intro n
      unfold p
      rw [row_rejected r hr b i s state old v get parse,Dialogue.read])
    have bad := fail.2.symm.trans eq
    simp at bad

#print axioms recover_row
#print axioms tail_success
#print axioms read_row_success
end
end V2.Refine
