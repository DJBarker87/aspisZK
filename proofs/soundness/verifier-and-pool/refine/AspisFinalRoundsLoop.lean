import AspisFinalRoundSchedule

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisFuture.StageD
open aspis_r1_cost_probe.verifier.candidate.one_tx

abbrev RoundArray := Array aspis_core.field.QM31 6#usize

def finalRoundCanon (r : RoundArray) : Prop :=
  ∀ k : Fin 6, CanonQM31 (r.val[k.val]'(by simp))

/-- The success relation includes raw preservation of earlier array slots
and the model challenges in every newly filled slot. It is a conclusion of
the loop theorem, never a premise supplied by a caller. -/
def finalRoundAgreement (H : Oracle) (certificate : Slice U8)
    (it : core.ops.range.Range Usize) (s : State)
    (current : aspis_core.field.wide_exact.WideExact) (r : RoundArray)
    (outcome : FinalRoundOutcome) : Prop :=
  match outcome with
  | .abort => final_rounds_loop (dig H) it ⟨bytesOf s,()⟩ certificate current r = Result.fail .panic
  | .parse s' => final_rounds_loop (dig H) it ⟨bytesOf s,()⟩ certificate current r =
      Result.ok (.Err aspis_r1_cost_probe.verifier.Error.Parse,⟨bytesOf s',()⟩)
  | .done rs s' =>
    ∃ z r', final_rounds_loop (dig H) it ⟨bytesOf s,()⟩ certificate current r =
        Result.ok (.Ok (z,r'),⟨bytesOf s',()⟩) ∧
      CanonE z ∧ finalRoundCanon r' ∧
      absE z = finalClaim (algebraMap QM31Exact AspisWideTower.WideExact) rs (absE current) ∧
      (∀ k : Fin 6, k.val < it.start.val → (r'.val[k.val]'(by simp)) = (r.val[k.val]'(by simp))) ∧
      (∀ k : Fin 6, it.start.val ≤ k.val → absQM31 (r'.val[k.val]'(by simp)) =
        (rs.map Prod.fst).getD (k.val-it.start.val) 0)

/-- Complete remaining-loop refinement, including short-input abort and
canonical parse rejection. Only current/array canonicality and source loop
range invariants occur as premises; the constructor below discharges the
array and range invariants. -/
theorem final_rounds_loop_refines (H : Oracle) (certificate : Slice U8) (fuel : Nat)
    (it : core.ops.range.Range Usize) (s : State)
    (current : aspis_core.field.wide_exact.WideExact) (r : RoundArray)
    (he : it.end = 6#usize) (hf : it.start.val+fuel = 6)
    (hc : CanonE current) (cr : finalRoundCanon r) :
    finalRoundAgreement H certificate it s current r
      (finalRoundSchedule H certificate fuel it.start.val s) := by
  induction fuel generalizing it s current r with
  | zero =>
    have hx := Final.range_next_none it (by simp [he]; omega)
    simp only [finalRoundSchedule,finalRoundAgreement]
    refine ⟨current,r,?_,hc,cr,rfl,fun _ _ => rfl,?_⟩
    · unfold final_rounds_loop
      rw [loop]
      simp [final_rounds_loop.body,hx]
    · intro k hk; have := k.isLt; omega
  | succ fuel ih =>
    have hb : it.start.val < 6 := by omega
    by_cases hlen : 64*it.start.val+64 ≤ certificate.val.length
    · have hlenb : (finalRoundBytes certificate it.start.val).val.length = 64 := by
        simp [finalRoundBytes,List.slice_length]; omega
      obtain ⟨o0,o2,h0,h2,hp⟩ := final_round_pair_reads (finalRoundBytes certificate it.start.val) hlenb
      cases o0 with
      | none =>
        simp only [Option.map_none,Option.bind_none] at hp
        simp only [finalRoundSchedule,if_pos hlen,hp,finalRoundAgreement]
        unfold final_rounds_loop
        rw [loop]
        simp [final_round_bad_c0 (dig H) certificate it ⟨bytesOf s,()⟩ current r hb he hlen h0]
      | some c0 =>
        cases o2 with
        | none =>
          simp only [Option.map_some,Option.bind_some,Option.map_none,Option.bind_none] at hp
          simp only [finalRoundSchedule,if_pos hlen,hp,finalRoundAgreement]
          unfold final_rounds_loop
          rw [loop]
          simp [final_round_bad_c2 (dig H) certificate it ⟨bytesOf s,()⟩ current r hb he hlen c0 h0 h2]
        | some c2 =>
          simp only [Option.map_some,Option.bind_some] at hp
          let st := finalRoundDuplex H s (finalRoundRow it.start.val) (finalRoundBytes certificate it.start.val)
          obtain ⟨q,z,it',hh,hs,he',cq,cz,eq,ez⟩ := final_round_success H s certificate it current c0 c2 r hb he hlen hc h0 h2
          simp only [final_round_row it.start hb] at hh eq ez
          change absQM31 q = R0P.SemSource.qm31Sample st.1 at eq
          change absE z = nextClaim (algebraMap QM31Exact AspisWideTower.WideExact)
            (absE current) (R0P.SemSource.qm31Sample st.1,absE c0,absE c2) at ez
          let r1 := r.set it.start q
          have cr1 : finalRoundCanon r1 := by
            intro k
            by_cases hk : k.val = it.start.val
            · simpa [r1,Array.set_val_eq,hk,hb] using cq
            · simpa [r1,Array.set_val_eq,Ne.symm hk] using cr k
          have hn : it'.start.val+fuel = 6 := by omega
          have hi := ih it' st.2 z r1 he' hn cz cr1
          simp only [hs] at hi
          have hcontinue : final_rounds_loop (dig H) it ⟨bytesOf s,()⟩ certificate current r =
              final_rounds_loop (dig H) it' ⟨bytesOf st.2,()⟩ certificate z r1 := by
            unfold final_rounds_loop
            rw [loop]
            simpa only [hh,bind_ok,st,r1]
          simp only [finalRoundSchedule,if_pos hlen,hp]
          change finalRoundAgreement H certificate it s current r
            (match finalRoundSchedule H certificate fuel (it.start.val+1) st.2 with
             | .abort => .abort
             | .parse s' => .parse s'
             | .done rs s' => .done ((R0P.SemSource.qm31Sample st.1,absE c0,absE c2)::rs) s')
          cases ht : finalRoundSchedule H certificate fuel (it.start.val+1) st.2 with
          | abort =>
            simp only [ht,finalRoundAgreement] at hi ⊢
            exact hcontinue.trans hi
          | parse s' =>
            simp only [ht,finalRoundAgreement] at hi ⊢
            exact hcontinue.trans hi
          | done rs s' =>
            simp only [ht,finalRoundAgreement] at hi ⊢
            obtain ⟨out,r',ho,co,cr',eo,ep,es⟩ := hi
            simp only [hs] at ep es
            refine ⟨out,r',hcontinue.trans ho,co,cr',?_,?_,?_⟩
            · rw [ez] at eo
              simpa only [finalClaim] using eo
            · intro k hk
              rw [ep k (by omega)]
              simp [r1,Array.set_val_eq,show it.start.val ≠ k.val by omega]
            · intro k hk
              by_cases hk0 : k.val = it.start.val
              · rw [ep k (by omega)]
                simp [r1,Array.set_val_eq,hk0,hb,eq]
              · have hk1 : it.start.val+1 ≤ k.val := by omega
                rw [es k hk1]
                have hd : k.val-it.start.val = (k.val-(it.start.val+1))+1 := by omega
                simp only [List.map_cons,hd,List.getD_cons_succ]
    · simp only [finalRoundSchedule,if_neg hlen,finalRoundAgreement]
      unfold final_rounds_loop
      rw [loop]
      simp [final_round_short (dig H) certificate it ⟨bytesOf s,()⟩ current r hb he (by omega)]

#print axioms final_rounds_loop_refines
end AspisRefine
