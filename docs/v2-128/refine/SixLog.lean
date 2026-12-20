import RoundLog
import LibraryLaws
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open scoped Classical

theorem logged_six (H : Bytes → Block) (h : SHA H) (cert : Slice U8)
    (len : cert.val.length = 480) (n : ℕ) (i : Usize) (hi : i.val + n = 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let m := readFinal H (bytes cert.val) n i.val t (absG v)
    ∃ out, Returns H (Observed.final_rounds_g_loop (finalRange i) t cert v r)
      (out,m.state) m.calls := by
  induction n generalizing i t v r with
  | zero =>
    have e : i = 6#usize := by apply UScalar.val_eq_imp; exact hi
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (finalRange 6#usize) =
        Result.ok (none,finalRange 6#usize) := by
      simp [core.iter.range.IteratorRange.next,finalRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    refine ⟨.Ok (v,r),?_⟩
    unfold Observed.final_rounds_g_loop
    apply returns_done h
    simp only [Observed.final_rounds_g_loop_body,done,returns_ok,returns_pure,readFinal,and_self]
  | succ n ih =>
    have lt : i.val < 6 := by omega
    have next : (inc i).val = i.val+1 := next_val i 6#usize lt
    rcases logged_round H h option_laws cert len i lt t v hv r with
      ⟨bad,stop⟩|⟨ok,w,q,cw,cq,eq,ew,step⟩
    · refine ⟨.Err .Parse,?_⟩
      simp only [Observed.final_rounds_g_loop,readFinal,bad,↓reduceIte]
      exact returns_done h _ _ stop
    let d := H (roundKey t i.val (slice (bytes cert.val) (80*i.val) 80))
    let r' := Aeneas.Std.Array.set r i q
    obtain ⟨out,run⟩ := ih (inc i) (by omega) {t with state := H (suffix d 2)} w cw r'
    rw [next,ew,eq] at run
    refine ⟨out,?_⟩
    simp only [readFinal,ok,↓reduceIte,Observed.final_rounds_g_loop]
    let tail := readFinal H (bytes cert.val) n (i.val+1) {t with state := H (suffix d 2)}
      (evaluate (slice (bytes cert.val) (80*i.val) 80) (absG v) (ordinaryCoin H d))
    apply returns_cont h _ _ (ks := [roundKey t i.val (slice (bytes cert.val) (80*i.val) 80),
      suffix d 1,suffix d 2]) (ls := tail.calls) (a' := (finalRange (inc i),{t with state := H (suffix d 2)},w,r'))
    · exact step
    · exact run

theorem certificate_log (H : Bytes → Block) (h : SHA H) (cert : Slice U8)
    (len : cert.val.length = 480) (t : State) (v : Decic) (hv : CanonG v) :
    callsOf (Observed.final_rounds_g t cert v) H = (readFinal H (bytes cert.val) 6 0 t (absG v)).calls :=
  (logged_six H h cert len 6 0#usize rfl t v hv (Array.repeat 6#usize Quintic.ZERO)).choose_spec.2

#print axioms logged_six
#print axioms certificate_log
end
end V2.Refine
