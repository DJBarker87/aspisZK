import RoundStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

open scoped Classical
structure FinalRead where
  result : Option G
  coins : List F
  state : State
  calls : List Bytes

def readFinal (H : Bytes → Block) (cert : Bytes) : ℕ → ℕ → State → G → FinalRead
  | 0,_,t,v => ⟨some v,[],t,[]⟩
  | n+1,i,t,v =>
    let x := slice cert (80*i) 80
    if WellFormed x then
      let key := roundKey t i x
      let d := H key
      let q := ordinaryCoin H d
      let tail := readFinal H cert n (i+1) {t with state := H (suffix d 2)} (evaluate x v q)
      {tail with coins := q :: tail.coins, calls := key :: suffix d 1 :: suffix d 2 :: tail.calls}
    else ⟨none,[],t,[]⟩

abbrev FinalResult := core.result.Result (Decic × DrawArray) aspis_r1_cost_probe.verifier.Error

def FinalMatch (out : FinalResult) (m : FinalRead) (r : DrawArray) (i : ℕ) :=
  match out with
  | .Err e => e = aspis_r1_cost_probe.verifier.Error.Parse ∧ m.result = none
  | .Ok (w,qs) => CanonG w ∧ m.result = some (absG w) ∧
      ∃ xs, qs.val = r.val.take i ++ xs ∧ xs.map absF = m.coins ∧ ∀ q ∈ xs, CanonF q

theorem round_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (n : ℕ) (i : Usize) (hi : i.val + n = 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let m := readFinal H (bytes cert.val) n i.val t (absG v)
    ∃ out, final_rounds_g_loop sha (finalRange i) t cert v r = Result.ok (out,m.state) ∧
      FinalMatch out m r i.val := by
  induction n generalizing i t v r with
  | zero =>
    have e : i = 6#usize := by apply UScalar.val_eq_imp; exact hi
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (finalRange 6#usize) =
        Result.ok (none,finalRange 6#usize) := by
      simp [core.iter.range.IteratorRange.next,finalRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    refine ⟨.Ok (v,r),?_,?_⟩
    · unfold final_rounds_g_loop
      rw [loop]
      simp only [final_rounds_g_loop.body,done,bind_ok,Aeneas.Std.uncurry,readFinal]
    · exact ⟨hv,rfl,[],by simp,rfl,by simp⟩
  | succ n ih =>
    have lt : i.val < 6 := by omega
    have next : (inc i).val = i.val+1 := next_val i 6#usize lt
    rcases round_step H h law cert len i lt t v hv r with ⟨bad,stop⟩|⟨ok,w,q,cw,cq,eq,ew,step⟩
    · refine ⟨.Err .Parse,?_,?_⟩
      · unfold final_rounds_g_loop
        rw [loop]
        simp only [stop,bind_ok,readFinal,bad,↓reduceIte]
      · simp [FinalMatch,readFinal,bad]
    let d := H (roundKey t i.val (slice (bytes cert.val) (80*i.val) 80))
    let r' := Aeneas.Std.Array.set r i q
    obtain ⟨out,run,post⟩ := ih (inc i) (by omega) {t with state := H (suffix d 2)} w cw r'
    rw [next,ew,eq] at run post
    refine ⟨out,?_,?_⟩
    · unfold final_rounds_g_loop at run ⊢
      rw [loop]
      simp only [step,bind_ok,readFinal,ok,↓reduceIte]
      exact run
    simp only [readFinal,ok,↓reduceIte]
    cases out with
    | Err e => exact post
    | Ok p =>
      obtain ⟨z,a⟩ := p
      obtain ⟨cz,res,xs,ea,coins,can⟩ := post
      refine ⟨cz,res,q::xs,?_,?_,?_⟩
      · have bound : i.val < r.val.length := by rw [r.property]; exact lt
        rw [ea,show r'.val = r.val.set i.val q by simp [r'],List.take_add_one]
        simp [List.getElem?_set,lt,List.take_set_of_le]
      · rw [List.map_cons,coins,eq]
      · simp only [List.mem_cons]
        rintro u (rfl|hu)
        · exact cq
        · exact can u hu

#print axioms round_loop
end
end V2.Refine
