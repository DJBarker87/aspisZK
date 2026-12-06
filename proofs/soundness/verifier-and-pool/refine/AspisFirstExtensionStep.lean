import AspisFirstQueryView
import AspisFirstExtensionRead
import AspisFirstSigned
import AspisFirstK4

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- One actual extension query. Same-byte decoder acceptance derives raw
operand canonicality; the coefficient and dot domains are caller invariants. -/
theorem first_extension_step (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize)) (which i e : Usize)
    (dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (hw : which.val < 3) (hi : i.val < e.val) (he : e.val ≤ 22)
    (hlen : i.val*832+608 ≤ openings.val.length) (hcircle : i.val < circle.val.length)
    (scan : FirstExtensionScan (firstQuery608 openings ⟨i.val,by omega⟩ hlen) which.val)
    (cc : ∀ k : Fin 4, CanonQM31 ((circle.val[i.val]'hcircle).val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val < 4096)
    (hb : ∀ k : Fin 4, FirstKBound (dots.val[k.val]'(by simp))) :
    let q := firstQuery608 openings ⟨i.val,by omega⟩ hlen
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body
        openings circle which ⟨i,e⟩ dots = Result.ok (.cont (⟨next,e⟩,out)) ∧
      ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = (dots.val[k.val]'(by simp)).count.val+1 ∧
        FirstKBound (out.val[k.val]'(by simp)) ∧
        firstKValue (out.val[k.val]'(by simp)) = firstKValue (dots.val[k.val]'(by simp))+
          absQM31 ((circle.val[i.val]'hcircle).val[k.val]'(by simp))*
            firstSigned (absQM31 (firstExtensionK q which.val 0))
              (absQM31 (firstExtensionK q which.val 1)) (absQM31 (firstExtensionK q which.val 2))
              (absQM31 (firstExtensionK q which.val 3)) k := by
  dsimp only
  let q := firstQuery608 openings ⟨i.val,by omega⟩ hlen
  let row := circle.val[i.val]'hcircle
  let v0 := firstExtensionK q which.val 0
  let v1 := firstExtensionK q which.val 1
  let v2 := firstExtensionK q which.val 2
  let v3 := firstExtensionK q which.val 3
  have cq := first_extension_scan_canonical q which.val scan
  obtain ⟨u,w,x,y,s0,s1,s2,s3,hu,hw0,hx,hy,h0,h1,h2,h3,spec⟩ :=
    first_signed_qm31 v0 v1 v2 v3 (cq 0) (cq 1) (cq 2) (cq 3)
  let signed := Array.make 4#usize [s0,s1,s2,s3]
  obtain ⟨out,hpush,values⟩ := first_k4_refines dots row signed cc (by intro k; exact (spec k).1) hn hb
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  refine ⟨next,out,en,?_,?_⟩
  · have hrow : Slice.index_usize circle i = Result.ok row := by simp [Slice.index_usize,hcircle,row]
    have r0 : (do let addr ← aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which 0#usize; aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q addr) = Result.ok v0 := by
      simpa [v0,firstExtensionK] using first_extension_read q which 0#usize hw (by decide)
    have r1 : (do let addr ← aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which 1#usize; aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q addr) = Result.ok v1 := by
      simpa [v1,firstExtensionK] using first_extension_read q which 1#usize hw (by decide)
    have r2 : (do let addr ← aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which 2#usize; aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q addr) = Result.ok v2 := by
      simpa [v2,firstExtensionK] using first_extension_read q which 2#usize hw (by decide)
    have r3 : (do let addr ← aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane.closure_1.Insts.CoreOpsFunctionFnTupleUsizeUsize.call which 3#usize; aspis_r1_cost_probe.verifier.candidate.one_tx.scanned_k q addr) = Result.ok v3 := by
      simpa [v3,firstExtensionK] using first_extension_read q which 3#usize hw (by decide)
    dsimp only [signed] at hpush
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body
    simp! only [ht,bind_ok,Parser.opening_bytes,bind_lift]
    rw [first_query608_range openings i (by omega) hlen]
    simp! only [bind_ok,first_query608_array openings ⟨i.val,by omega⟩ hlen,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← Aeneas.Std.bind_assoc,r0,bind_ok]
    rw [← Aeneas.Std.bind_assoc,r1,bind_ok]
    rw [← Aeneas.Std.bind_assoc,r2,bind_ok]
    rw [← Aeneas.Std.bind_assoc,r3,bind_ok]
    simp! only [hu,hw0,hx,hy,h0,h1,h2,h3,bind_ok,hrow,hpush,
      core.result.Result.Insts.CoreOpsTry.branch]
  · intro k
    obtain ⟨n,b,v⟩ := values k
    refine ⟨n,b,?_⟩
    rw [v,(spec k).2]

#print axioms first_extension_step
end AspisRefine
